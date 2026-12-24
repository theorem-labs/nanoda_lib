//! `test_resources/Deep/deep.export` is `Deep.lean` there, made with Lean v4.36-machcsl-r24's leanexport; Lean's kernel
//! accepts it. Checking `f 200000 = g 200000` compares one successor at a time, each comparison inside the last, so the
//! check recurses deeper than a 32 MiB stack holds. Callers that set no `stack_size_bytes` get the default, which must
//! hold it.
use crate::tests::util::test_export_file;
use std::path::Path;

#[test]
fn deep_recursion_fits_default_stack() {
    test_export_file(Some(Path::new("test_resources/Deep/deep.json")), |export| export.check_all_declars()).unwrap();
}
