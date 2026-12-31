//! Implementaiton of the `Name` type (hierarchical names)
use crate::util::{CowStr, NamePtr, StringPtr, TcCtx};
use Name::*;

pub(crate) const ANON_HASH: u64 = 43;
pub(crate) const STR_HASH: u64 = 911;
pub(crate) const NUM_HASH: u64 = 103;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Name<'a> {
    Anon,
    Str(NamePtr<'a>, StringPtr<'a>, u64),
    Num(NamePtr<'a>, u64, u64),
}

impl<'a> std::hash::Hash for Name<'a> {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) { state.write_u64(self.get_hash()) }
}

impl<'a> Name<'a> {
    fn get_hash(&self) -> u64 {
        match self {
            Anon => ANON_HASH,
            Str(.., hash) | Num(.., hash) => *hash,
        }
    }
}

impl<'x, 't: 'x, 'p: 't> TcCtx<'t, 'p> {
    pub(crate) fn read_target_name(&mut self, mut text: &str) -> Option<NamePtr<'t>> {
        let mut name = self.anonymous();
        loop {
            let quoted = text.starts_with('«');
            let (component, rest) = if quoted {
                let (component, rest) = text.strip_prefix('«')?.split_once('»')?;
                (component, rest)
            } else {
                let (component, rest) = text.split_at(text.find('.').unwrap_or(text.len()));
                if component.is_empty() || component.contains(['«', '»']) || component.chars().any(char::is_whitespace) {
                    return None;
                }
                (component, rest)
            };
            name = if !quoted && component.as_bytes().first().is_some_and(u8::is_ascii_digit) {
                if !component.bytes().all(|b| b.is_ascii_digit()) {
                    return None;
                }
                self.num(name, component.parse().ok()?)
            } else {
                let s = self.alloc_string(CowStr::Owned(component.to_owned()));
                self.str(name, s)
            };
            if rest.is_empty() {
                return Some(name);
            }
            text = rest.strip_prefix('.')?;
        }
    }

    pub(crate) fn report_name(&self, mut name: NamePtr<'t>) -> String {
        let mut parts = Vec::new();
        loop {
            let (parent, part) = match self.read_name(name) {
                Anon => break,
                Num(parent, number, _) => (parent, number.to_string()),
                Str(parent, string, _) => {
                    let text = self.read_string(string);
                    let quoted = text.is_empty() || text.contains(['.', '«', '»'])
                        || text.as_bytes().first().is_some_and(u8::is_ascii_digit)
                        || text.chars().any(char::is_whitespace);
                    (parent, if quoted { format!("«{text}»") } else { text.to_string() })
                }
            };
            parts.push(part);
            name = parent;
        }
        parts.reverse();
        parts.join(".")
    }

    pub(crate) fn get_pfx(&self, mut n: NamePtr<'t>) -> NamePtr<'t> {
        let anonymous = self.anonymous();
        loop {
            match self.read_name(n) {
                Anon => return n,
                Str(pfx, ..) | Num(pfx, ..) => { 
                    if pfx == anonymous {
                        return n
                    } else {
                        n = pfx 
                    }
                },
            }
        }
    }

    pub(crate) fn concat_name(&mut self, n1: NamePtr<'t>, n2: NamePtr<'t>) -> NamePtr<'t> {
        match self.read_name(n2) {
            Anon => n1,
            Str(pfx, sfx, ..) => {
                let pfx = self.concat_name(n1, pfx);
                self.str(pfx, sfx)
            }
            Num(pfx, sfx, ..) => {
                let pfx = self.concat_name(n1, pfx);
                self.num(pfx, sfx)
            }
        }
    }

    pub(crate) fn append_index_after(&mut self, n: NamePtr<'t>, idx: u64) -> NamePtr<'t> {
        match self.read_name(n) {
            Str(pfx, sfx, ..) => {
                let s = self.read_string(sfx);
                let s = self.alloc_string(CowStr::Owned(format!("{}_{}", s, idx)));
                self.str(pfx, s)
            }
            _ => {
                let s = self.alloc_string(CowStr::Owned(format!("_{}", idx)));
                self.str(n, s)
            }
        }
    }

    pub(crate) fn replace_pfx(&mut self, n: NamePtr<'t>, outgoing: NamePtr<'t>, incoming: NamePtr<'t>) -> NamePtr<'t> {
        match self.read_name(n) {
            Anon => match self.read_name(outgoing) {
                Anon => incoming,
                _ => self.anonymous(),
            },
            Str(..) | Num(..) if n == outgoing => incoming,
            Str(pfx, sfx, ..) => {
                let pfx = self.replace_pfx(pfx, outgoing, incoming);
                self.str(pfx, sfx)
            }
            Num(pfx, sfx, ..) => {
                let pfx = self.replace_pfx(pfx, outgoing, incoming);
                self.num(pfx, sfx)
            }
        }
    }
}
