use crate::expr::Expr;
use crate::util::{new_fx_hash_map, FxHashMap, LeanDag, NamePtr};

#[derive(Clone, Copy)]
pub(crate) struct Requirement<'a> {
    pub(crate) label: &'static str,
    pub(crate) name: Option<NamePtr<'a>>,
    pub(crate) constructors: bool,
}

pub(crate) struct Prerequisites<'a> {
    quot: FxHashMap<NamePtr<'a>, Vec<Requirement<'a>>>,
    reducers: FxHashMap<NamePtr<'a>, Vec<Requirement<'a>>>,
    nat: Vec<Requirement<'a>>,
    string: Vec<Requirement<'a>>,
    projection: bool,
}

impl<'a> Prerequisites<'a> {
    pub(crate) fn new(dag: &LeanDag<'a>) -> Self {
        let mut config = Self {
            quot: new_fx_hash_map(), reducers: new_fx_hash_map(),
            nat: Vec::new(), string: Vec::new(), projection: false,
        };
        for line in include_str!("kernel-prerequisites.txt").lines() {
            let mut words = line.split_ascii_whitespace();
            let category = words.next().expect("kernel prerequisite category");
            let trigger = words.next().expect("kernel prerequisite trigger");
            if category == "projection" {
                assert_eq!(trigger, "structure");
                assert!(words.eq(["@structure", "@ctors:structure"]));
                config.projection = true;
                continue;
            }
            let requirements: Vec<_> = words.map(|requirement| {
                let label = requirement.strip_prefix("@ctors:").unwrap_or(requirement);
                Requirement { label, name: dag.find_name(label), constructors: label != requirement }
            }).collect();
            match (category, trigger) {
                ("literal", "nat") => config.nat = requirements,
                ("literal", "string") => config.string = requirements,
                ("quot" | "reducer", name) => {
                    if let Some(name) = dag.find_name(name) {
                        let rows = if category == "quot" { &mut config.quot } else { &mut config.reducers };
                        assert!(rows.insert(name, requirements).is_none());
                    }
                }
                _ => unreachable!("unrecognized kernel prerequisite trigger"),
            }
        }
        config
    }

    pub(crate) fn for_quot(&self, name: NamePtr<'a>) -> &[Requirement<'a>] {
        self.quot.get(&name).map_or(&[], Vec::as_slice)
    }

    pub(crate) fn for_expr(&self, expression: Expr<'a>) -> impl Iterator<Item = Requirement<'a>> + '_ {
        let (named, projection): (&[Requirement<'a>], Option<NamePtr<'a>>) = match expression {
            Expr::NatLit { .. } => (&self.nat, None),
            Expr::StringLit { .. } => (&self.string, None),
            Expr::Const { name, .. } => (self.reducers.get(&name).map_or(&[], Vec::as_slice), None),
            Expr::Proj { ty_name, .. } if self.projection => (&[], Some(ty_name)),
            _ => (&[], None),
        };
        named.iter().copied().chain(projection.into_iter().map(|name|
            Requirement { label: "projection structure", name: Some(name), constructors: true }))
    }
}
