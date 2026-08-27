use syn::parse::ParseStream;
use syn::token::{Bracket, Paren};

fn parse_paren(_: ParseStream) -> syn::Result<Paren> {
    unimplemented!()
}

fn parse_bracket(_: ParseStream) -> syn::Result<Bracket> {
    unimplemented!()
}

#[derive(syn_derive::Parse)]
struct DiagnosticOrder {
    #[syn(first_bad_key)]
    #[syn(parenthesized)]
    #[parse(parse_paren)]
    first: Paren,
    #[syn(second_bad_key)]
    #[syn(bracketed)]
    #[parse(parse_bracket)]
    second: Bracket,
}

fn main() {}
