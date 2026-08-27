#[test]
fn ui() {
    let tests = trybuild::TestCases::new();
    tests.compile_fail("tests/ui/diagnostic_order.rs");
    tests.compile_fail("tests/ui/invalid_attributes.rs");
    tests.compile_fail("tests/ui/invalid_delimiters.rs");
    tests.compile_fail("tests/ui/invalid_in.rs");
    tests.compile_fail("tests/ui/multiple_variants.rs");
    tests.compile_fail("tests/ui/union.rs");
    #[cfg(feature = "full")]
    tests.compile_fail("tests/ui/malformed_expressions.rs");
    #[cfg(not(feature = "full"))]
    tests.compile_fail("tests/ui/minimal_expressions.rs");
}
