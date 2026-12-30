use crate::env::{
    ConstructorData, Declar, DeclarInfo, InductiveData, Notation, RecursorData, ReducibilityHint,
};
use crate::expr::{BinderStyle, Expr};
use crate::hash64;
use crate::level::Level;
use crate::name::Name;
use crate::prerequisites::{Prerequisites, Requirement};
use crate::util::{
    new_fx_hash_map, new_fx_index_map, new_fx_hash_set, BigUintPtr, Config, DagMarker, ExprPtr, FxHashMap, FxHashSet, FxIndexMap,
    LeanDag, LevelPtr, LevelsPtr, NamePtr, StringPtr,
};
use num_bigint::BigUint;
use serde::{ Deserialize, Deserializer };
use serde::de::{Error as DeError, IgnoredAny, MapAccess, Visitor};
use std::error::Error;
use std::io::BufRead;
use std::sync::Arc;
use std::borrow::Cow;
use std::fmt;

fn check_semver<'a>(meta: &FileMeta<'a>) -> Result<(), Box<dyn Error>> {
    const MIN_SEMVER : semver::Version = semver::Version::new(3, 1, 0);
    const MAX_SEMVER : semver::Version = semver::Version::new(3, 2, 0);
    let export_file_semver = semver::Version::parse(&meta.format.version)?;
    if export_file_semver < MIN_SEMVER {
        return Err(Box::from(format!(
            "export format version is less than the minimum supported version. Found {}, but min supported is {}",
            export_file_semver, MIN_SEMVER
        )))
    } else if export_file_semver >= MAX_SEMVER {
        return Err(Box::from(format!(
            "export format version is greater than the maximum supported version. Found {}, but max (exclusive) supported is {}",
            export_file_semver, MAX_SEMVER
        )))
    } else {
        Ok(())
    }
}

pub struct Parser<'a, R: BufRead> {
    buf_reader: R,
    line_num: usize,
    dag: LeanDag<'a>,
    declars: FxIndexMap<NamePtr<'a>, Declar<'a>>,
    notations: FxHashMap<NamePtr<'a>, Notation<'a>>,
    config: Config,
    /// Tracks axiom names that were found in the export file, but not white-listed,
    /// for use when `unpermitted_axiom_hard_error: false`
    skipped: Vec<String>,
    mutual_block_sizes: FxHashMap<NamePtr<'a>, (usize, usize)>,
    derived_metadata_mismatches: FxHashMap<NamePtr<'a>, &'static str>,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Deserialize)]
struct LeanMeta<'a> {
    version: Cow<'a, str>,
    githash: Cow<'a, str>
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Deserialize)]
struct ExporterMeta<'a> {
    name: Cow<'a, str>,
    version: Cow<'a, str>
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Deserialize)]
struct FormatMeta<'a> {
    version: Cow<'a, str>
}

#[derive(Debug, Clone, PartialEq, Eq, Deserialize)]
struct FileMeta<'a> {
    lean: LeanMeta<'a>,
    exporter: ExporterMeta<'a>,
    format: FormatMeta<'a>
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct ReportingHeader<'a> {
    meta: FileMeta<'a>,
}

#[derive(Debug, Clone, PartialEq, Eq, Deserialize)]
enum BackRef {
    #[serde(alias = "in")]
    In(u32),
    #[serde(alias = "il")]
    Il(u32),
    #[serde(alias = "ie")]
    Ie(u32),
}

impl BackRef {
    fn check(
        observed: Option<Self>,
        (idx, inserted): (usize, bool),
        kind: fn(u32) -> Self,
    ) -> Result<(), String> {
        let expected = kind(u32::try_from(idx).map_err(|_| "too many indexed export records")?);
        if !inserted {
            return Err(format!("duplicate indexed value at {observed:?}"));
        }
        if observed.as_ref() != Some(&expected) {
            return Err(format!("expected index {expected:?}, found {observed:?}"));
        }
        Ok(())
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Deserialize)]
struct ExportJsonObject<'a> {
    #[serde(flatten)]
    val: ExportJsonVal<'a>,
    #[serde(flatten)]
    i: Option<BackRef>
}

struct ReportingBody;

impl<'de> Deserialize<'de> for ReportingBody {
    fn deserialize<D: Deserializer<'de>>(de: D) -> Result<Self, D::Error> {
        struct BodyVisitor;
        impl<'de> Visitor<'de> for BodyVisitor {
            type Value = ReportingBody;

            fn expecting(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
                f.write_str("one declaration or one indexed body record")
            }

            fn visit_map<M: MapAccess<'de>>(self, mut map: M) -> Result<ReportingBody, M::Error> {
                let mut index = false;
                let mut declaration = None;
                while let Some(key) = map.next_key::<Cow<'de, str>>()? {
                    match key.as_ref() {
                        "in" | "il" | "ie" if !index => index = true,
                        "in" | "il" | "ie" => return Err(M::Error::custom("More than one export index")),
                        "meta" => return Err(M::Error::custom("Duplicate export metadata header")),
                        kind if declaration.is_none() => {
                            declaration = Some(matches!(kind, "axiom" | "thm" | "def" | "opaque" | "quot" | "inductive"));
                        }
                        _ => return Err(M::Error::custom("More than one export record on a line")),
                    }
                    map.next_value::<IgnoredAny>()?;
                }
                if declaration != Some(!index) {
                    return Err(M::Error::custom("Expected a declaration without an index, or one indexed value"));
                }
                Ok(ReportingBody)
            }
        }
        de.deserialize_map(BodyVisitor)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Deserialize)]
enum DefinitionSafety {
    #[serde(rename = "unsafe")]
    Unsafe,
    #[serde(rename = "safe")]
    Safe,
    #[serde(rename = "partial")]
    Partial,
}

#[derive(Debug, Clone, PartialEq, Eq, Deserialize)]
enum QuotKind {
    #[serde(rename = "type")]
    Ty,
    #[serde(rename = "ctor")]
    Ctor,
    #[serde(rename = "lift")]
    Lift,
    #[serde(rename = "ind")]
    Ind,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Deserialize)]
struct RecursorRule {
    ctor: u32,
    nfields: u16,
    rhs: u32,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Deserialize)]
struct IndInfo {
    name: u32,
    #[serde(rename = "levelParams")]
    uparams: Vec<u32>,
    #[serde(rename = "type")]
    ty: u32,
    all: Vec<u32>,
    ctors: Vec<u32>,
    #[serde(rename = "isRec")]
    is_rec: bool,
    #[serde(rename = "isReflexive")]
    is_reflexive: bool,
    #[serde(rename = "numIndices")]
    num_indices: u16,
    #[serde(rename = "numNested")]
    num_nested: u16,
    #[serde(rename = "numParams")]
    num_params: u16,
    #[serde(rename = "isUnsafe")]
    is_unsafe: bool
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Deserialize)]
struct Constructor {
    name: u32,
    #[serde(rename = "levelParams")]
    uparams: Vec<u32>,
    #[serde(rename = "type")]
    ty: u32,
    #[serde(rename = "isUnsafe")]
    is_unsafe: bool,
    cidx: u16,
    #[serde(rename = "numParams")]
    num_params: u16,
    #[serde(rename = "numFields")]
    num_fields: u16,
    induct: u32
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Deserialize)]
struct Recursor {
    name: u32,
    #[serde(rename = "levelParams")]
    uparams: Vec<u32>,
    #[serde(rename = "type")]
    ty: u32,
    #[serde(rename = "isUnsafe")]
    is_unsafe: bool,
    #[serde(rename = "numParams")]
    num_params: u16,
    #[serde(rename = "numIndices")]
    num_indices: u16,
    #[serde(rename = "numMotives")]
    num_motives: u16,
    #[serde(rename = "numMinors")]
    num_minors: u16,
    rules: Vec<RecursorRule>,
    all: Vec<u32>,
    k: bool,
}

#[derive(Debug, Clone, PartialEq, Eq, Deserialize)]
enum ExportJsonVal<'a> {
    // The exporter metadata, incl. info about the lean, exporter, and format versions used
    // to create the export file.
    #[serde(rename = "meta")]
    Metadata(FileMeta<'a>),
    #[serde(rename = "str")]
    NameStr {
        pre: u32,
        str: Cow<'a, str>
    },
    #[serde(rename = "num")]
    NameNum {
        pre: u32,
        i: u32
    },
    #[serde(rename = "succ")]
    LevelSucc(u32),
    #[serde(rename = "max")]
    LevelMax([u32; 2]),
    #[serde(rename = "imax")]
    LevelIMax([u32; 2]),
    #[serde(rename = "param")]
    LevelParam(u32),
    #[serde(rename = "natVal", deserialize_with = "deserialize_biguint_from_string")]
    NatLit(BigUint),
    #[serde(rename = "strVal")]
    StrLit(Cow<'a, str>),
    #[serde(rename = "mdata")]
    ExprMData {
        expr: u32,
        data: serde_json::Value
    },
    #[serde(rename = "letE")]
    ExprLet {
        name: u32,
        #[serde(rename = "type")]
        ty: u32,
        value: u32,
        body: u32,
        nondep: bool
    },
    #[serde(rename = "const")]
    ExprConst {
        name: u32,
        #[serde(rename = "us")]
        levels: Vec<u32>
    },
    #[serde(rename = "app")]
    ExprApp {
        #[serde(rename = "fn")]
        fun: u32,
        arg: u32 
    },
    #[serde(rename = "forallE")]
    ExprPi {
        #[serde(rename = "name")]
        binder_name: u32,
        #[serde(rename = "type")]
        binder_type: u32,
        body: u32,
        #[serde(rename = "binderInfo")]
        binder_info: BinderStyle

    },
    #[serde(rename = "lam")]
    ExprLambda {
        #[serde(rename = "name")]
        binder_name: u32,
        #[serde(rename = "type")]
        binder_type: u32,
        body: u32,
        #[serde(rename = "binderInfo")]
        binder_info: BinderStyle
    },
    #[serde(rename = "proj")]
    ExprProj {
        #[serde(rename = "typeName")]
        type_name: u32,
        idx: usize,
        #[serde(rename = "struct")]
        structure: u32,
    },
    #[serde(rename = "sort")]
    ExprSort(u32),
    #[serde(rename = "bvar")]
    ExprBVar(u16),
    #[serde(rename = "axiom")]
    Axiom {
        name: u32,
        #[serde(rename = "levelParams")]
        uparams: Vec<u32>,
        #[serde(rename = "type")]
        ty: u32,
        #[serde(rename = "isUnsafe")]
        is_unsafe: bool
    },
    #[serde(rename = "thm")]
    Thm {
        name: u32,
        #[serde(rename = "levelParams")]
        uparams: Vec<u32>,
        #[serde(rename = "type")]
        ty: u32,
        value: u32,
        #[serde(default)]
        all: Vec<u32>,
    },
    #[serde(rename = "def")]
    Defn {
        name: u32,
        #[serde(rename = "levelParams")]
        uparams: Vec<u32>,
        #[serde(rename = "type")]
        ty: u32,
        value: u32,
        #[serde(rename = "hints")]
        hint: ReducibilityHint,
        #[serde(default)]
        all: Vec<u32>,
        safety: DefinitionSafety
    },
    #[serde(rename = "opaque")]
    Opaque {
        name: u32,
        #[serde(rename = "levelParams")]
        uparams: Vec<u32>,
        #[serde(rename = "type")]
        ty: u32,
        value: u32,
        #[serde(rename = "isUnsafe")]
        is_unsafe: bool,
        #[serde(default)]
        all: Vec<u32>,
    },
    #[serde(rename = "quot")]
    Quot {
        name: u32,
        #[serde(rename = "levelParams")]
        uparams: Vec<u32>,
        #[serde(rename = "type")]
        ty: u32,
        #[serde(rename = "kind")]
        kind: QuotKind
    },
    #[serde(rename = "inductive")]
    Inductive {
        #[serde(rename = "types")]
        ind_vals: Vec<IndInfo>,
        #[serde(rename = "ctors")]
        ctor_vals: Vec<Constructor>,
        #[serde(rename = "recs")]
        rec_vals: Vec<Recursor>
    },
}

pub fn parse_export_file<'p, R: BufRead>(
    buf_reader: R,
    config: Config,

) -> Result<(crate::util::ExportFile<'p>, Vec<String>), Box<dyn Error>> {
    parse_export(buf_reader, config, false)
}

pub(crate) fn parse_export<'p, R: BufRead>(
    buf_reader: R,
    config: Config,
    strict_header: bool,
) -> Result<(crate::util::ExportFile<'p>, Vec<String>), Box<dyn Error>> {
    let mut parser = Parser::new(buf_reader, config);
    let mut line_buffer = String::new();

    if strict_header {
        let amt = parser.buf_reader.read_line(&mut line_buffer)?;
        if amt == 0 {
            return Err("Missing export metadata header".into());
        }
        let ReportingHeader { meta } = serde_json::from_str(&line_buffer)?;
        check_semver(&meta)?;
        let version = semver::Version::parse(&meta.format.version)?;
        if !version.pre.is_empty() || !version.build.is_empty() {
            return Err("Expected a numbered 3.1 export format".into());
        }
        parser.line_num += 1;
        line_buffer.clear();
    }
    loop {
        let amt = parser.buf_reader.read_line(&mut line_buffer)?;
        if amt == 0 {
            break
        }
        parser.go1(line_buffer.as_str(), strict_header)?;
        parser.line_num += 1;
        line_buffer.clear();
    }
    if strict_header && parser.declars.is_empty() && parser.skipped.is_empty() {
        return Err("Export contains no declarations".into());
    }
    let prerequisites = Prerequisites::new(&parser.dag);
    let plan = parser.installation_plan(&prerequisites)?;
    
    // If the execution config has `unknown_pp_declar_hard_error: true`, and a `pp_declars` 
    // that includes `foo`, then we return early with an error if no `foo` declaration is present 
    // in the export file.
    if parser.config.unknown_pp_declar_hard_error {
        if let Some(pp_declars) = parser.config.pp_declars.as_ref() {
            let mut pp_declar_names = pp_declars.iter().map(|s| s.as_str()).collect::<crate::util::FxHashSet<&str>>();
            for declar_name in parser.declars.keys() {
                let n = parser.name_to_string(*declar_name);
                pp_declar_names.remove(n.as_str());
            }
            if pp_declar_names.len() > 0 {
                let list = pp_declar_names.into_iter().collect::<Vec<&str>>();
                return Err(Box::from(format!("these pp_declars were not found in the exported environment: {:#?}", list)))
            }
        }
    }
    
    let name_cache = parser.dag.mk_name_cache();
    if strict_header {
        let quotients = parser.declars.values().filter(|d| matches!(d, Declar::Quot { .. })).count();
        if quotients != 0 && quotients != 4 {
            return Err("Incomplete quotient block".into());
        }
    }
    // Maps inductive names to exported recursor names. This is later reused in the inductive
    // module to require that the set of derived recursors matches the set of exported recursors,
    // so that additional "unassociated" recursors cannot be added to the environment.
    let mut ind_name_to_recursor_names = new_fx_hash_map();
    for declar in parser.declars.values() {
        match declar {
            Declar::Constructor(ConstructorData {inductive_name, info, ..}) => {
                if !matches!(parser.declars.get(inductive_name),
                    Some(Declar::Inductive(ind)) if ind.all_ctor_names.contains(&info.name))
                {
                    return Err(format!("Invalid owner of constructor {}", parser.name_to_string(info.name)).into());
                }
            }
            Declar::Recursor(RecursorData {all_inductives, info, ..}) => {
                for ind_name in all_inductives.iter().copied() {
                    ind_name_to_recursor_names.entry(ind_name).or_insert(new_fx_hash_set()).insert(info.name);
                }
            },
            _ => continue
        }
    }
    
    let export_file = crate::util::ExportFile {
        dag: parser.dag,
        declars: parser.declars,
        notations: parser.notations,
        name_cache,
        config: parser.config,
        mutual_block_sizes: parser.mutual_block_sizes,
        ind_name_to_recursor_names,
        prerequisites,
        plan,
        derived_metadata_mismatches: parser.derived_metadata_mismatches,
    };
    Ok((export_file, parser.skipped))
}

pub(crate) struct InstallationPlan {
    pub(crate) members: Vec<Vec<usize>>,
    pub(crate) owners: Vec<usize>,
    pub(crate) dependencies: Vec<Vec<usize>>,
    pub(crate) dependents: Vec<Vec<usize>>,
    pub(crate) order: Vec<usize>,
}

struct DependencyWalk<'a, 'table> {
    prerequisites: &'table Prerequisites<'a>,
    seen_in: Vec<usize>,
    pending: Vec<ExprPtr<'a>>,
    dependencies: Vec<usize>,
    stamp: usize,
}

impl<'a, R: BufRead> Parser<'a, R> {
    pub fn new(buf_reader: R, config: Config) -> Self {
        Self {
            buf_reader,
            line_num: 0usize,
            dag: LeanDag::new(&config),
            declars: new_fx_index_map(),
            notations: new_fx_hash_map(),
            config,
            skipped: Vec::new(),
            mutual_block_sizes: new_fx_hash_map(),
            derived_metadata_mismatches: new_fx_hash_map(),
        }
    }
    
    fn axiom_permitted(&self, n: NamePtr<'a>) -> bool {
        self.config.unsafe_permit_all_axioms ||
            self.config.permitted_axioms.as_ref().map(|v| v.contains(&self.name_to_string(n))).unwrap_or(false)
    }

    fn installation_plan(&self, prerequisites: &Prerequisites<'a>) -> Result<InstallationPlan, String> {
        let quotient = self.declars.iter().enumerate().filter_map(|(index, (_, declaration))|
            matches!(declaration, Declar::Quot { .. }).then_some(index)).collect::<Vec<_>>();
        if !quotient.is_empty() {
            let expected = ["Quot", "Quot.mk", "Quot.lift", "Quot.ind"];
            if quotient.len() != expected.len() || !quotient.iter().zip(expected).all(|(&index, name)|
                self.name_to_string(*self.declars.get_index(index).unwrap().0) == name)
            {
                return Err("invalid export dependency: incomplete or misordered quotient installation unit".into());
            }
        }
        let mut members = Vec::new();
        let mut owners = vec![usize::MAX; self.declars.len()];
        for (index, (_, declaration)) in self.declars.iter().enumerate() {
            if owners[index] != usize::MAX {
                continue;
            }
            let unit: Vec<usize> = match declaration {
                Declar::Quot { .. } => quotient.clone(),
                Declar::Inductive(ind) => {
                    let &(start, size) = self.mutual_block_sizes.get(&ind.info.name)
                        .ok_or("missing inductive block")?;
                    (start..start + size).collect()
                }
                Declar::Constructor(_) | Declar::Recursor(_) => return Err("orphaned inductive member".into()),
                _ => vec![index],
            };
            for &member in &unit {
                owners[member] = members.len();
            }
            members.push(unit);
        }
        let mut graph = vec![Vec::new(); members.len()];
        let mut walk = DependencyWalk {
            prerequisites,
            seen_in: vec![0; self.dag.exprs.len()],
            pending: Vec::new(),
            dependencies: Vec::new(),
            stamp: 0,
        };
        for (index, (_, declaration)) in self.declars.iter().enumerate() {
            walk.stamp = index + 1;
            match declaration {
                Declar::Inductive(ind) => {
                    let &(start, size) = self.mutual_block_sizes.get(&ind.info.name)
                        .ok_or("missing inductive block")?;
                    if index != start {
                        continue;
                    }
                    let end = start + size;
                    let ctor_start = start + ind.all_ind_names.len();
                    let rec_start = end - ind.all_ind_names.len() - ind.num_nested;
                    let owner = owners[index];
                    let members = self.declars.values().skip(start).take(size);
                    for member in members.clone() {
                        let (limit, kernel_input) = match member {
                            Declar::Inductive(_) => (start, true),
                            Declar::Constructor(_) => (ctor_start, true),
                            Declar::Recursor(_) => (rec_start, false),
                            _ => return Err("unexpected declaration in an inductive block".into()),
                        };
                        self.collect_dependency_terms(member.info().name, limit, [member.info().ty], &mut walk)?;
                        if kernel_input {
                            graph[owner].extend(walk.dependencies.iter().copied().map(|dep| owners[dep]).filter(|&dep| dep != owner));
                        }
                        walk.dependencies.clear();
                    }
                    for member in members {
                        if let Declar::Recursor(rec) = member {
                            for rule in rec.rec_rules.iter() {
                                self.record_dependency(rec.info.name, end, rule.ctor_name, &mut walk)?;
                            }
                            self.collect_dependency_terms(rec.info.name, end, rec.rec_rules.iter().map(|rule| rule.val), &mut walk)?;
                        }
                    }
                    // Recursor signatures and rules are outputs, not installation inputs.
                    walk.dependencies.clear();
                }
                Declar::Constructor(_) | Declar::Recursor(_) => continue,
                Declar::Quot { info } => {
                    self.collect_dependency_terms(info.name, index, [info.ty], &mut walk)?;
                    // The quotient family is installed from the fixed prerequisites.
                    walk.dependencies.clear();
                    for requirement in prerequisites.for_quot(info.name) {
                        self.record_prerequisite(info.name, index, *requirement, &mut walk)?;
                    }
                }
                _ => {
                    let info = declaration.info();
                    let value = match declaration {
                        Declar::Definition { val, .. } | Declar::Theorem { val, .. } | Declar::Opaque { val, .. } => Some(*val),
                        _ => None,
                    };
                    self.collect_dependency_terms(info.name, index, std::iter::once(info.ty).chain(value), &mut walk)?;
                }
            }
            let owner = owners[index];
            graph[owner].extend(walk.dependencies.drain(..).map(|dep| owners[dep]).filter(|&dep| dep != owner));
        }

        let mut dependents = vec![Vec::new(); graph.len()];
        let mut remaining = Vec::with_capacity(graph.len());
        let mut order = Vec::new();
        for (unit, edges) in graph.iter_mut().enumerate() {
            edges.sort_unstable();
            edges.dedup();
            remaining.push(edges.len());
            if edges.is_empty() {
                order.push(unit);
            }
            for &dependency in edges.iter() {
                dependents[dependency].push(unit);
            }
        }
        let mut next = 0;
        while let Some(&unit) = order.get(next) {
            for &dependent in &dependents[unit] {
                remaining[dependent] -= 1;
                if remaining[dependent] == 0 {
                    order.push(dependent);
                }
            }
            next += 1;
        }
        if order.len() != graph.len() {
            return Err("invalid export dependency: cycle between installation units".into());
        }
        Ok(InstallationPlan { members, owners, dependencies: graph, dependents, order })
    }

    fn collect_dependency_terms(
        &self, declaration: NamePtr<'a>, limit: usize, roots: impl IntoIterator<Item = ExprPtr<'a>>,
        walk: &mut DependencyWalk<'a, '_>,
    ) -> Result<(), String> {
        let prerequisites = walk.prerequisites;
        walk.pending.extend(roots);
        while let Some(ptr) = walk.pending.pop() {
            // Within one block the permitted prefix grows from types to computation rules.
            if std::mem::replace(&mut walk.seen_in[ptr.idx()], walk.stamp) == walk.stamp {
                continue;
            }
            let expr = self.dag.exprs[ptr.idx()];
            if let Expr::Const { name, .. } | Expr::Proj { ty_name: name, .. } = expr {
                self.record_dependency(declaration, limit, name, walk)?;
            }
            for requirement in prerequisites.for_expr(expr) {
                self.record_prerequisite(declaration, limit, requirement, walk)?;
            }
            push_expr_children(expr, &mut walk.pending);
        }
        Ok(())
    }

    fn record_dependency(
        &self, declaration: NamePtr<'a>, limit: usize, name: NamePtr<'a>, walk: &mut DependencyWalk<'a, '_>,
    ) -> Result<(), String> {
        let Some(index) = self.declars.get_index_of(&name).filter(|&index| index < limit) else {
            return Err(format!("invalid export dependency: '{}' references '{}', which is not declared before it, or is \
                                an axiom that permitted_axioms does not admit",
                               self.name_to_string(declaration), self.name_to_string(name)));
        };
        walk.dependencies.push(index);
        Ok(())
    }

    fn record_prerequisite(
        &self, declaration: NamePtr<'a>, limit: usize, requirement: Requirement<'a>,
        walk: &mut DependencyWalk<'a, '_>,
    ) -> Result<(), String> {
        let error = || format!("invalid export dependency: '{}' requires earlier kernel prerequisite '{}'",
                              self.name_to_string(declaration), requirement.label);
        let (index, _, entry) = requirement.name.and_then(|name| self.declars.get_full(&name))
            .filter(|(index, _, _)| *index < limit).ok_or_else(error)?;
        walk.dependencies.push(index);
        if requirement.constructors {
            if let Declar::Inductive(ind) = entry {
                for &name in &*ind.all_ctor_names {
                    self.record_dependency(declaration, limit, name, walk)?;
                }
            }
        }
        Ok(())
    }

    fn num_loose_bvars(&self, e: ExprPtr<'a>) -> u16 {
        self.dag.exprs.get_index(e.idx()).unwrap().num_loose_bvars()
    }

    fn has_fvars(&self, e: ExprPtr<'a>) -> bool { self.dag.exprs.get_index(e.idx()).unwrap().has_fvars() }

    fn get_name_ptr(&self, idx: u32) -> Result<NamePtr<'a>, String> {
        if idx as usize >= self.dag.names.len() {
            return Err(format!("name index {idx} must refer to an earlier name"));
        }
        Ok(NamePtr::from(DagMarker::ExportFile, idx as usize))
    }

    fn get_level_ptr(&self, idx: u32) -> Result<LevelPtr<'a>, String> {
        if idx as usize >= self.dag.levels.len() {
            return Err(format!("level index {idx} must refer to an earlier level"));
        }
        Ok(LevelPtr::from(DagMarker::ExportFile, idx as usize))
    }

    fn get_names(&self, idxs: &[u32]) -> Result<Vec<NamePtr<'a>>, String> {
        idxs.iter().map(|&idx| self.get_name_ptr(idx)).collect()
    }

    fn get_uparams_ptr(&mut self, name_idxs: &[u32]) -> Result<LevelsPtr<'a>, String> {
        let mut levels = Vec::with_capacity(name_idxs.len());
        for &name_idx in name_idxs {
            let name = self.get_name_ptr(name_idx)?;
            let hash = hash64!(crate::level::PARAM_HASH, name);
            let idx = self.dag.levels.get_index_of(&Level::Param(name, hash))
                .ok_or_else(|| format!("missing universe parameter {}", self.name_to_string(name)))?;
            levels.push(LevelPtr::from(DagMarker::ExportFile, idx));
        }
        Ok(LevelsPtr::from(DagMarker::ExportFile, self.dag.uparams.insert_full(Arc::from(levels)).0))
    }

    fn get_levels_ptr(&mut self, idxs: &[u32]) -> Result<LevelsPtr<'a>, String> {
        let levels: Vec<_> = idxs.iter().map(|&idx| self.get_level_ptr(idx)).collect::<Result<_, _>>()?;
        Ok(LevelsPtr::from(DagMarker::ExportFile, self.dag.uparams.insert_full(Arc::from(levels)).0))
    }

    /// Check ownership before flattening a block into the declaration map. The
    /// reconstruction checks follow the exported `all` and `ctors` lists, so
    /// those lists must cover exactly the declarations actually in this block.
    fn check_inductive_block(
        &self,
        types: &[IndInfo],
        ctors: &[Constructor],
        recs: &[Recursor],
    ) -> Result<(), Box<dyn Error>> {
        let type_order: Vec<_> = types.iter().map(|ty| ty.name).collect();

        let error = |message: String| -> Box<dyn Error> {
            format!("invalid inductive block at line {}: {}", self.line_num + 1, message).into()
        };
        let Some(root) = types.first() else {
            return Err(error("expected at least one inductive type".to_owned()));
        };
        if recs.len() != types.len() + usize::from(root.num_nested) {
            return Err(error("missing or extra recursors".to_owned()));
        }
        let base_recursors = types.iter().map(|ty| Ok((self.get_name_ptr(ty.name)?, ty)))
            .collect::<Result<FxHashMap<_, _>, String>>()?;
        let root_name = self.get_name_ptr(root.name)?;

        let mut member_names = new_fx_hash_set();
        for name in types.iter().map(|t| t.name)
            .chain(ctors.iter().map(|c| c.name))
            .chain(recs.iter().map(|r| r.name))
        {
            if !member_names.insert(name) {
                return Err(error(format!("duplicate declaration name index {}", name)))
            }
        }

        let mut ctors_by_type = new_fx_hash_map();
        for ctor in ctors {
            if !type_order.contains(&ctor.induct) {
                return Err(error(format!("constructor {} must belong to an inductive in the same block", ctor.name)))
            }
            ctors_by_type.entry(ctor.induct).or_insert_with(new_fx_hash_set).insert(ctor.name);
        }

        let empty = new_fx_hash_set();
        for ty in types {
            if ty.all != type_order {
                return Err(error(format!("invalid metadata for inductive type {}", ty.name)));
            }
            let expected_ctors = ctors_by_type.get(&ty.name).unwrap_or(&empty);
            if ty.ctors.len() != expected_ctors.len()
                || ty.ctors.iter().copied().collect::<FxHashSet<_>>() != *expected_ctors
            {
                return Err(error(format!("inductive {} must list exactly its constructors in this block without duplicates", ty.name)))
            }
        }

        let mut auxiliary_owners = new_fx_hash_set();
        for rec in recs {
            if rec.all != type_order {
                return Err(error(format!("invalid metadata for recursor {}", rec.name)))
            }
            let name = self.get_name_ptr(rec.name)?;
            let Name::Str(prefix, suffix, _) = self.dag.names[name.idx()] else {
                return Err(error("invalid recursor name".to_owned()));
            };
            let suffix = self.dag.strings[suffix.idx()].as_ref();
            let base = if suffix == "rec" { base_recursors.get(&prefix) } else { None };
            let nested = prefix == root_name && suffix.strip_prefix("rec_")
                .and_then(|index| index.parse::<u16>().ok().filter(|i| i.to_string() == index))
                .is_some_and(|i| i != 0 && i <= root.num_nested);
            let owner = self.recursor_major_type(rec)?
                .ok_or_else(|| error(format!("invalid major premise for {}", self.name_to_string(name))))?;
            let mut expected = if let Some(ty) = base {
                if owner != prefix {
                    return Err(error(format!("invalid base recursor owner {} for {}", self.name_to_string(owner),
                                             self.name_to_string(name))));
                }
                ty.ctors.iter().map(|&idx| self.get_name_ptr(idx)).collect::<Result<FxHashSet<_>, _>>()?
            } else if nested {
                if base_recursors.contains_key(&owner) {
                    return Err(error("auxiliary recursor must name an earlier container".into()));
                }
                let Some(Declar::Inductive(ind)) = self.declars.get(&owner) else {
                    return Err(error(format!("missing recursor container {}", self.name_to_string(owner))));
                };
                auxiliary_owners.insert(owner);
                for name in &*ind.all_ctor_names {
                    if !matches!(self.declars.get(name), Some(Declar::Constructor(ctor)) if ctor.inductive_name == owner) {
                        return Err(error(format!("invalid container constructor {}", self.name_to_string(*name))));
                    }
                }
                ind.all_ctor_names.iter().copied().collect()
            } else {
                return Err(error(format!("unexpected recursor {}", self.name_to_string(name))));
            };
            for rule in &rec.rules {
                let ctor = self.get_name_ptr(rule.ctor)?;
                if !expected.remove(&ctor) {
                    return Err(error(format!("invalid rule constructor {} for {}", self.name_to_string(ctor),
                                             self.name_to_string(name))));
                }
            }
            if !expected.is_empty() {
                return Err(error(format!("missing recursor rules for {}", self.name_to_string(name))));
            }
        }
        self.check_auxiliary_owners(ctors, root.num_params, auxiliary_owners).map_err(error)
    }

    fn check_auxiliary_owners(
        &self,
        ctors: &[Constructor],
        num_params: u16,
        mut needed: FxHashSet<NamePtr<'a>>,
    ) -> Result<(), String> {
        if needed.is_empty() {
            return Ok(());
        }
        let mut pending = Vec::new();
        for ctor in ctors {
            self.push_constructor_fields(self.get_expr_ptr(ctor.ty)?, num_params, &mut pending);
        }
        let mut checked_exprs = new_fx_hash_set();
        let mut reached = new_fx_hash_set();
        while let Some(ptr) = pending.pop() {
            if !checked_exprs.insert(ptr) {
                continue;
            }
            let expr = self.dag.exprs[ptr.idx()];
            if let Expr::Const { name, .. } = expr {
                if let Some(Declar::Inductive(ind)) = self.declars.get(&name) {
                    for &member in &*ind.all_ind_names {
                        if !reached.insert(member) {
                            continue;
                        }
                        needed.remove(&member);
                        if needed.is_empty() {
                            return Ok(());
                        }
                        let Some(Declar::Inductive(member)) = self.declars.get(&member) else {
                            return Err("missing mutual member of an earlier container".into());
                        };
                        // Specialization substitutes terms from field expressions already visited
                        // here. Only names in these earlier constructor fields can add new owners.
                        for name in &*member.all_ctor_names {
                            let Some(Declar::Constructor(ctor)) = self.declars.get(name) else {
                                return Err("missing constructor of an earlier container".into());
                            };
                            self.push_constructor_fields(ctor.info.ty, member.num_params, &mut pending);
                        }
                    }
                }
            }
            push_expr_children(expr, &mut pending);
        }
        let name = needed.into_iter().min_by_key(|name| name.idx())
            .ok_or("missing unchecked auxiliary recursor owner")?;
        Err(format!("auxiliary recursor owner {} does not occur in the constructor field closure",
                    self.name_to_string(name)))
    }

    fn push_constructor_fields(&self, mut ty: ExprPtr<'a>, mut num_params: u16, fields: &mut Vec<ExprPtr<'a>>) {
        while let Expr::Pi { binder_type, body, .. } = self.dag.exprs[ty.idx()] {
            if num_params == 0 {
                fields.push(binder_type);
            } else {
                num_params -= 1;
            }
            ty = body;
        }
    }

    fn recursor_major_type(&self, rec: &Recursor) -> Result<Option<NamePtr<'a>>, String> {
        let index = usize::from(rec.num_params) + usize::from(rec.num_motives)
            + usize::from(rec.num_minors) + usize::from(rec.num_indices);
        let mut ty = self.get_expr_ptr(rec.ty)?;
        for _ in 0..index {
            let Expr::Pi { body, .. } = self.dag.exprs[ty.idx()] else { return Ok(None) };
            ty = body;
        }
        let Expr::Pi { binder_type, .. } = self.dag.exprs[ty.idx()] else { return Ok(None) };
        let mut head = binder_type;
        while let Expr::App { fun, .. } = self.dag.exprs[head.idx()] {
            head = fun;
        }
        match self.dag.exprs[head.idx()] {
            Expr::Const { name, .. } => Ok(Some(name)),
            _ => Ok(None),
        }
    }

    fn get_expr_ptr(&self, idx: u32) -> Result<ExprPtr<'a>, String> {
        if idx as usize >= self.dag.exprs.len() {
            return Err(format!("expression index {idx} must refer to an earlier expression"));
        }
        Ok(ExprPtr::from(DagMarker::ExportFile, idx as usize))
    }

    // Used for the axiom whitelist feature.
    fn name_to_string(&self, mut name: NamePtr<'a>) -> String {
        let mut parts = Vec::new();
        loop {
            match self.dag.names[name.idx()] {
                Name::Anon => break,
                Name::Str(prefix, suffix, _) => {
                    parts.push(self.dag.strings[suffix.idx()].to_string());
                    name = prefix;
                }
                Name::Num(prefix, suffix, _) => {
                    parts.push(suffix.to_string());
                    name = prefix;
                }
            }
        }
        parts.reverse();
        parts.join(".")
    }

    fn go1(&mut self, line: &str, strict_header: bool) -> Result<(), Box<dyn Error>> {
        use ExportJsonVal::*;
        if strict_header {
            serde_json::from_str::<ReportingBody>(line)?;
        }
        let ExportJsonObject {val, i: assigned_idx} = serde_json::from_str::<ExportJsonObject>(line)?;
        match val {
            Metadata(json_val) => {
                if strict_header {
                    return Err("Duplicate export metadata header".into());
                }
                let _ = check_semver(&json_val)?;
            }
            NameStr {pre, str} => {
                let pfx = self.get_name_ptr(pre)?;
                let sfx = StringPtr::from(
                    DagMarker::ExportFile, 
                    self.dag.strings.insert_full(std::borrow::Cow::Owned(str.to_string())).0
                );

                let insert_result = {
                    let hash = hash64!(crate::name::STR_HASH, pfx, sfx);
                    self.dag.names.insert_full(Name::Str(pfx, sfx, hash))
                };
                BackRef::check(assigned_idx, insert_result, BackRef::In)?;
            }
            NameNum {pre, i} => {
                let pfx = self.get_name_ptr(pre)?;
                let sfx = i as u64;
                let insert_result = {
                    let hash = hash64!(crate::name::NUM_HASH, pfx, sfx);
                    self.dag.names.insert_full(Name::Num(pfx, sfx, hash))
                };
                BackRef::check(assigned_idx, insert_result, BackRef::In)?;
            }
            NatLit(big_uint) => {
                if !self.config.nat_extension {
                    return Err(Box::<dyn Error>::from(
                        format!("Nat lit extension disallowed by checker execution config, but export file contains a nat literal {:?}", line)
                    ))
                }
                let num_ptr = BigUintPtr::from(DagMarker::ExportFile, self.dag.bignums.as_mut().ok_or("natural literals are disabled")?.insert_full(big_uint).0);
                let insert_result = {
                    let hash = hash64!(crate::expr::NAT_LIT_HASH, num_ptr);
                    self.dag.exprs.insert_full(Expr::NatLit { ptr: num_ptr, hash })
                };
                if !self.config.nat_extension {
                    return Err(Box::<dyn Error>::from(
                        format!("Nat lit extension disallowed by checker execution config, found {:?}", line)
                    ))
                }
                BackRef::check(assigned_idx, insert_result, BackRef::Ie)?;
            }
            StrLit(cow_str) => {
                if !self.config.string_extension {
                    return Err(Box::<dyn Error>::from(
                        format!("String lit extension disallowed by checker execution config, but export file contains a string literal {:?}", line)
                    ))
                }
                let s = cow_str.to_string();
                let string_ptr = StringPtr::from(
                    DagMarker::ExportFile,
                    self.dag.strings.insert_full(crate::util::CowStr::Owned(s)).0
                );
                let insert_result = {
                    let hash = hash64!(crate::expr::STRING_LIT_HASH, string_ptr);
                    self.dag.exprs.insert_full(Expr::StringLit { ptr: string_ptr, hash })
                };
                BackRef::check(assigned_idx, insert_result, BackRef::Ie)?;
            }
            LevelSucc(l) => {
                let l = self.get_level_ptr(l)?;
                let insert_result = {
                    let hash = hash64!(crate::level::SUCC_HASH, l);
                    self.dag.levels.insert_full(Level::Succ(l, hash))
                };
                BackRef::check(assigned_idx, insert_result, BackRef::Il)?;
            }
            LevelMax([l, r]) => {
                let l = self.get_level_ptr(l)?;
                let r = self.get_level_ptr(r)?;
                let insert_result = {
                    let hash = hash64!(crate::level::MAX_HASH, l, r);
                    self.dag.levels.insert_full(Level::Max(l, r, hash))
                };
                BackRef::check(assigned_idx, insert_result, BackRef::Il)?;
            }
            LevelIMax([l, r]) => {
                let l = self.get_level_ptr(l)?;
                let r = self.get_level_ptr(r)?;
                let insert_result = {
                    let hash = hash64!(crate::level::IMAX_HASH, l, r);
                    self.dag.levels.insert_full(Level::IMax(l, r, hash))
                };
                BackRef::check(assigned_idx, insert_result, BackRef::Il)?;
            }
            LevelParam(var_idx) => {
                 let n = self.get_name_ptr(var_idx)?;
                 let insert_result = {
                     let hash = hash64!(crate::level::PARAM_HASH, n);
                     self.dag.levels.insert_full(Level::Param(n, hash))
                 };
                BackRef::check(assigned_idx, insert_result, BackRef::Il)?;
            }
            ExprSort(level) => {
                let level = self.get_level_ptr(level)?;
                let insert_result = {
                    let hash = hash64!(crate::expr::SORT_HASH, level);
                    self.dag.exprs.insert_full(Expr::Sort { level, hash })
                };
                BackRef::check(assigned_idx, insert_result, BackRef::Ie)?;
            }
            ExprMData {..} => {
                return Err("Expr.mdata not supported".into());
            }
            ExprConst {name, levels} => {
                let name = self.get_name_ptr(name)?;
                let levels = self.get_levels_ptr(&levels)?;
                let insert_result = {
                    let hash = hash64!(crate::expr::CONST_HASH, name, levels);
                    self.dag.exprs.insert_full(Expr::Const { name, levels, hash })
                };
                BackRef::check(assigned_idx, insert_result, BackRef::Ie)?;
            }
            ExprApp {fun, arg} => {
                let fun = self.get_expr_ptr(fun)?;
                let arg = self.get_expr_ptr(arg)?;
                let insert_result = {
                    let hash = hash64!(crate::expr::APP_HASH, fun, arg);
                    let num_bvars = self.num_loose_bvars(fun).max(self.num_loose_bvars(arg));
                    let locals = self.has_fvars(fun) || self.has_fvars(arg);
                    self.dag.exprs.insert_full(Expr::App { fun, arg, num_loose_bvars: num_bvars, has_fvars: locals, hash })
                };
                BackRef::check(assigned_idx, insert_result, BackRef::Ie)?;
            }
            ExprBVar(dbj_idx) => {
                if dbj_idx == u16::MAX {
                    return Err("bound-variable index exceeds the supported depth".into());
                }
                let insert_result = {
                    let hash = hash64!(crate::expr::VAR_HASH, dbj_idx);
                    self.dag.exprs.insert_full(Expr::Var { dbj_idx, hash })
                };
                BackRef::check(assigned_idx, insert_result, BackRef::Ie)?;
            }
            ExprLambda {binder_name, binder_type, binder_info, body} => {
                let binder_name = self.get_name_ptr(binder_name)?;
                let binder_type = self.get_expr_ptr(binder_type)?;
                let body = self.get_expr_ptr(body)?;
                let insert_result = {
                    let hash = hash64!(crate::expr::LAMBDA_HASH, binder_name, binder_info, binder_type, body);
                    let num_bvars = self.num_loose_bvars(binder_type).max(self.num_loose_bvars(body).saturating_sub(1));
                    let locals = self.has_fvars(binder_type) || self.has_fvars(body);
                    self.dag.exprs.insert_full(Expr::Lambda {
                        binder_name,
                        binder_style: binder_info,
                        binder_type,
                        body,
                        num_loose_bvars: num_bvars,
                        has_fvars: locals,
                        hash,
                    })
                };
                BackRef::check(assigned_idx, insert_result, BackRef::Ie)?;
            }
            ExprPi {binder_name, binder_type, binder_info, body} => {
                let binder_name = self.get_name_ptr(binder_name)?;
                let binder_type = self.get_expr_ptr(binder_type)?;
                let body = self.get_expr_ptr(body)?;
                let insert_result = {
                    let hash = hash64!(crate::expr::PI_HASH, binder_name, binder_info, binder_type, body);
                    let num_bvars = self.num_loose_bvars(binder_type).max(self.num_loose_bvars(body).saturating_sub(1));
                    let locals = self.has_fvars(binder_type) || self.has_fvars(body);
                    self.dag.exprs.insert_full(Expr::Pi {
                        binder_name,
                        binder_style: binder_info,
                        binder_type,
                        body,
                        num_loose_bvars: num_bvars,
                        has_fvars: locals,
                        hash,
                    })
                };
                BackRef::check(assigned_idx, insert_result, BackRef::Ie)?;
            }
            ExprLet {name, ty, value, body, nondep} => {
                let binder_name = self.get_name_ptr(name)?;
                let binder_type = self.get_expr_ptr(ty)?;
                let val = self.get_expr_ptr(value)?;
                let body = self.get_expr_ptr(body)?;
                let insert_result = {
                    let hash = hash64!(crate::expr::LET_HASH, binder_name, binder_type, val, body, nondep);
                    let num_bvars = self
                        .num_loose_bvars(binder_type)
                        .max(self.num_loose_bvars(val).max(self.num_loose_bvars(body).saturating_sub(1)));
                    let locals = self.has_fvars(binder_type) || self.has_fvars(val) || self.has_fvars(body);
                    self.dag.exprs.insert_full(Expr::Let {
                        binder_name,
                        binder_type,
                        val,
                        body,
                        num_loose_bvars: num_bvars,
                        has_fvars: locals,
                        hash,
                        nondep
                    })
                };
                BackRef::check(assigned_idx, insert_result, BackRef::Ie)?;
            }
            ExprProj {type_name, idx, structure: struct_} => {
                let ty_name = self.get_name_ptr(type_name)?;
                let structure = self.get_expr_ptr(struct_)?;
                let insert_result = {
                    let hash = hash64!(crate::expr::PROJ_HASH, ty_name, idx, structure);
                    let num_bvars = self.num_loose_bvars(structure);
                    let locals = self.has_fvars(structure);
                    self.dag.exprs.insert_full(Expr::Proj {
                        ty_name,
                        idx,
                        structure,
                        num_loose_bvars: num_bvars,
                        has_fvars: locals,
                        hash,
                    })
                };
                BackRef::check(assigned_idx, insert_result, BackRef::Ie)?;
            }
            Axiom {name, ty, uparams, is_unsafe} => {
                if is_unsafe {
                    return Err("unsafe axioms not supported".into());
                }
                let name = self.get_name_ptr(name)?;
                let uparams = self.get_uparams_ptr(&uparams)?;
                let ty = self.get_expr_ptr(ty)?;
                let info = DeclarInfo { name, ty, uparams };
                let axiom = Declar::Axiom { info };
                if self.axiom_permitted(name) {
                    if self.declars.insert(name, axiom).is_some() {
                        return Err("duplicate declaration".into());
                    }
                } else {
                    let name_string = self.name_to_string(name);
                    if self.config.unpermitted_axiom_hard_error {
                        return Err(Box::from(format!("export file declares unpermitted axiom {:?}", name_string)))
                    } else {
                        self.skipped.push(name_string)
                    }
                }
            }
            Defn {name, ty, uparams, value, hint, safety, all} => {
                for index in all { self.get_name_ptr(index)?; }
                if matches!(safety, DefinitionSafety::Unsafe | DefinitionSafety::Partial) {
                    return Err(format!("unsafe and partial definitions not supported; found {:?}", safety).into());
                }
                let name = self.get_name_ptr(name)?;
                let ty = self.get_expr_ptr(ty)?;
                let val = self.get_expr_ptr(value)?;
                let uparams = self.get_uparams_ptr(&uparams)?;
                let info = DeclarInfo { name, ty, uparams };
                let definition = Declar::Definition { info, val, hint };
                if self.declars.insert(name, definition).is_some() {
                    return Err("duplicate declaration".into());
                }
            }
            Thm {name, ty, uparams, value, all} => {
                for index in all { self.get_name_ptr(index)?; }
                let name = self.get_name_ptr(name)?;
                let ty = self.get_expr_ptr(ty)?;
                let val = self.get_expr_ptr(value)?;
                let uparams = self.get_uparams_ptr(&uparams)?;
                let info = DeclarInfo { name, ty, uparams };
                let theorem = Declar::Theorem { info, val };
                if self.declars.insert(name, theorem).is_some() {
                    return Err("duplicate declaration".into());
                }
            }
            Opaque {name, ty, uparams, value, is_unsafe, all} => {
                for index in all { self.get_name_ptr(index)?; }
                if is_unsafe {
                    return Err("unsafe opaques not supported".into());
                }
                let name = self.get_name_ptr(name)?;
                let ty = self.get_expr_ptr(ty)?;
                let val = self.get_expr_ptr(value)?;
                let uparams = self.get_uparams_ptr(&uparams)?;
                let info = DeclarInfo { name, ty, uparams };
                let definition = Declar::Opaque { info, val };
                if self.declars.insert(name, definition).is_some() {
                    return Err("duplicate declaration".into());
                }
            }
            Quot {name, ty, uparams, kind} => {
                let name = self.get_name_ptr(name)?;
                let expected = match kind {
                    QuotKind::Ty => "Quot",
                    QuotKind::Ctor => "Quot.mk",
                    QuotKind::Lift => "Quot.lift",
                    QuotKind::Ind => "Quot.ind",
                };
                if self.name_to_string(name) != expected {
                    self.derived_metadata_mismatches.insert(name, "quotient kind differs");
                }
                let ty = self.get_expr_ptr(ty)?;
                let uparams = self.get_uparams_ptr(&uparams)?;
                let info = DeclarInfo { name, ty, uparams };
                let quot = Declar::Quot { info };
                if self.declars.insert(name, quot).is_some() {
                    return Err(format!("Duplicate quotient declaration {expected}").into());
                }
            }
            Inductive {ind_vals, ctor_vals, rec_vals} => {
                self.check_inductive_block(&ind_vals, &ctor_vals, &rec_vals)?;
                let block_start = self.declars.len();
                let block_size = ind_vals.len() + ctor_vals.len() + rec_vals.len();
                for IndInfo {name, ty, uparams, all, ctors, is_rec, is_reflexive, num_nested, num_params, num_indices, is_unsafe} in ind_vals {
                    let name = self.get_name_ptr(name)?;
                    if is_unsafe {
                        self.derived_metadata_mismatches.insert(name, "inductive safety flag differs");
                    }
                    self.mutual_block_sizes.insert(name, (block_start, block_size));
                    let uparams = self.get_uparams_ptr(&uparams)?;
                    let ty = self.get_expr_ptr(ty)?;
                    let all_ind_names = Arc::from(self.get_names(&all)?);
                    let all_ctor_names = Arc::from(self.get_names(&ctors)?);
                    let inductive = Declar::Inductive(InductiveData {
                        info: DeclarInfo { name, uparams, ty },
                        is_recursive: is_rec,
                        num_nested: usize::from(num_nested),
                        is_reflexive,
                        num_params,
                        num_indices,
                        all_ind_names,
                        all_ctor_names,
                    });
                    if self.declars.insert(name, inductive).is_some() {
                        return Err("Duplicate inductive declaration".into());
                    }
                }
                for Constructor {name, uparams, ty, induct, cidx, num_params, num_fields, is_unsafe} in ctor_vals {
                    let name = self.get_name_ptr(name)?;
                    if is_unsafe {
                        self.derived_metadata_mismatches.insert(name, "constructor safety flag differs");
                    }
                    let ty = self.get_expr_ptr(ty)?;
                    let uparams = self.get_uparams_ptr(&uparams)?;
                    let info = DeclarInfo { name, ty, uparams };
                    let parent_inductive = self.get_name_ptr(induct)?;
                    let ctor_idx = cidx;
                    let ctor = Declar::Constructor(ConstructorData {
                        info,
                        inductive_name: parent_inductive,
                        ctor_idx,
                        num_params,
                        num_fields,
                    });
                    if self.declars.insert(name, ctor).is_some() {
                        return Err("Duplicate constructor declaration".into());
                    }
                }
                for Recursor {name, uparams, ty, rules, num_params, num_indices, num_motives, num_minors, k, all, is_unsafe} in rec_vals {
                    let name = self.get_name_ptr(name)?;
                    if is_unsafe {
                        self.derived_metadata_mismatches.insert(name, "recursor safety flag differs");
                    }
                    let ty = self.get_expr_ptr(ty)?;
                    let uparams = self.get_uparams_ptr(&uparams)?;
                    let info = DeclarInfo { name, ty, uparams };
                    let rules = rules.into_iter().map(|RecursorRule {rhs, ctor, nfields}|
                        Ok(crate::env::RecRule {
                            val: self.get_expr_ptr(rhs)?,
                            ctor_name: self.get_name_ptr(ctor)?,
                            ctor_telescope_size_wo_params: nfields
                        })
                    ).collect::<Result<Vec<_>, String>>()?;
                    let all_inductives = self.get_names(&all)?;
                    let recursor = Declar::Recursor(RecursorData {
                        info,
                        all_inductives: Arc::from(all_inductives),
                        num_params,
                        num_indices,
                        num_motives,
                        num_minors,
                        rec_rules: Arc::from(rules),
                        is_k: k,
                    });
                    if self.declars.insert(name, recursor).is_some() {
                        return Err("Duplicate recursor declaration".into());
                    }
                }
            }
        }
        Ok(())
    }
}

fn push_expr_children<'a>(expr: Expr<'a>, pending: &mut Vec<ExprPtr<'a>>) {
    match expr {
        Expr::App { fun, arg, .. } => pending.extend([arg, fun]),
        Expr::Pi { binder_type, body, .. } | Expr::Lambda { binder_type, body, .. } =>
            pending.extend([body, binder_type]),
        Expr::Let { binder_type, val, body, .. } => pending.extend([body, val, binder_type]),
        Expr::Proj { structure, .. } => pending.push(structure),
        Expr::Local { binder_type, .. } => pending.push(binder_type),
        Expr::Const { .. } | Expr::Sort { .. } | Expr::Var { .. }
        | Expr::StringLit { .. } | Expr::NatLit { .. } => (),
    }
}

/// Decimal string -> BigUint in sub-quadratic time. `BigUint::from_str` is quadratic in the digit count,
/// which makes nat literals with millions of digits (as in large `decide`/`norm_num` proofs) take days.
/// This splits the digit string by 10^(BASE_DIGITS * 2^j) and combines with big multiplications
/// (Karatsuba/Toom-3), so cost is that of multiplication times a log factor. Same value as `from_str`.
pub(crate) fn parse_decimal_fast(s: &str) -> Result<BigUint, String> {
    use std::str::FromStr;
    const BASE_DIGITS: usize = 2048;
    if s.is_empty() || !s.bytes().all(|b| b.is_ascii_digit()) {
        return Err("expected a non-empty string of ASCII digits".to_string());
    }
    let s = s.trim_start_matches('0');
    if s.is_empty() {
        return Ok(BigUint::ZERO);
    }
    fn go(s: &str, pows: &mut Vec<BigUint>) -> BigUint {
        if s.len() <= 2 * BASE_DIGITS {
            return BigUint::from_str(s).expect("validated nonempty ASCII digits");
        }
        // largest j with BASE_DIGITS * 2^j < s.len()
        let mut j = 0usize;
        while BASE_DIGITS << (j + 1) < s.len() { j += 1; }
        while pows.len() <= j {
            let next = match pows.last() {
                None => num_traits::pow::pow(BigUint::from(10u8), BASE_DIGITS),
                Some(last) => last * last,
            };
            pows.push(next);
        }
        let m = BASE_DIGITS << j;
        let (hi, lo) = s.split_at(s.len() - m);
        let hi_v = go(hi, pows);
        let lo_v = go(lo, pows);
        hi_v * &pows[j] + lo_v
    }
    let mut pows: Vec<BigUint> = Vec::new();
    Ok(go(s, &mut pows))
}

#[cfg(test)]
mod parse_decimal_fast_tests {
    use super::*;
    use std::str::FromStr;
    #[test]
    fn matches_from_str() {
        let mut x: u64 = 88172645463325252;
        let mut next = || { x ^= x << 13; x ^= x >> 7; x ^= x << 17; x };
        let lens = [1usize, 2, 9, 4095, 4096, 4097, 4098, 6144, 8191, 8192, 8193, 12345, 40000, 100_000, 300_001];
        for &l in &lens {
            for trial in 0..3 {
                let mut st = String::with_capacity(l);
                for i in 0..l {
                    let d = if trial == 1 && i < l / 2 { 0 } else { (next() % 10) as u8 }; // leading zeros too
                    st.push((b'0' + d) as char);
                }
                assert_eq!(parse_decimal_fast(&st).unwrap(), BigUint::from_str(&st).unwrap(), "len {l} trial {trial}");
            }
        }
        assert_eq!(parse_decimal_fast("0").unwrap(), BigUint::from(0u8));
        let nines = "9".repeat(20000);
        assert_eq!(parse_decimal_fast(&nines).unwrap(), BigUint::from_str(&nines).unwrap());
        assert!(parse_decimal_fast("").is_err());
        assert!(parse_decimal_fast("12a").is_err());
    }
}

/// Needed because the lean4export format serializes nat literals as strings: 
/// https://github.com/leanprover/lean4export/blob/ddeb0869b0b5679b0104e16291ffd929fbaa6a48/format_ndjson.md?plain=1#L186
fn deserialize_biguint_from_string<'de, D>(deserializer: D) -> Result<BigUint, D::Error>
where D: Deserializer<'de> {
    struct BigUintStringVisitor;

    impl<'de> Visitor<'de> for BigUintStringVisitor {
        type Value = BigUint;

        fn expecting(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
            f.write_str("a string containing a natural number")
        }

        fn visit_str<E>(self, v: &str) -> Result<BigUint, E> where E: DeError {
            parse_decimal_fast(v).map_err(|e| E::custom(format!("invalid BigUint decimal string: {e}")))
        }

        fn visit_string<E>(self, v: String) -> Result<BigUint, E> where E: DeError {
            self.visit_str(&v)
        }
    }
    deserializer.deserialize_str(BigUintStringVisitor)
}

mod semver_tests {
    use super::*;
    #[allow(dead_code)]
    fn mk_meta(s: &'static str) -> FileMeta<'static> {
        FileMeta {
            lean: LeanMeta { version: Cow::Borrowed(""), githash: Cow::Borrowed("") },
            exporter: ExporterMeta { version: Cow::Borrowed(""), name: Cow::Borrowed("") },
            format :FormatMeta { version: Cow::Borrowed(s) }
        }
    }

    #[test]
    fn test_ng() {
        let too_small = [
            "2.9.9",
            "2.9.99",
        ];
        let too_big = [
            "4.0.0",
            "4.1.0",
            "3.2.0",
            "3.2.1",
        ];

        for v in too_small {
            assert!(check_semver(&mk_meta(v)).is_err())
        }
        for v in too_big {
            assert!(check_semver(&mk_meta(v)).is_err())
        }
    }

    #[test]
    fn test_ok() {
        let ok = [
            "3.1.0",
            "3.1.9",
        ];
        for v in ok {
            assert!(check_semver(&mk_meta(v)).is_ok())
        }
    }
}
