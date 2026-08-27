use syn::parse::ParseStream;
use syn::token::{Bracket, Paren};

fn parse_paren(_: ParseStream) -> syn::Result<Paren> {
    unimplemented!()
}

fn tokens_bracket(_: &mut proc_macro2::TokenStream, _: &Bracket) {}

#[derive(syn_derive::Parse, syn_derive::ToTokens)]
struct InvalidDelimiters {
    #[syn(parenthesized)]
    #[parse(parse_paren)]
    paren_token: Paren,
    #[syn(bracketed)]
    #[to_tokens(tokens_bracket)]
    bracket_token: Bracket,
}

fn main() {}
