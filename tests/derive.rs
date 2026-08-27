use quote::ToTokens as _;
use syn::punctuated::Punctuated;
use syn::token::Paren;
use syn::{Ident, Token};

#[derive(syn_derive::Parse, syn_derive::ToTokens)]
struct Example {
    name: Ident,
    #[syn(parenthesized)]
    paren_token: Paren,
    #[syn(in = paren_token)]
    #[parse(Punctuated::parse_terminated)]
    arguments: Punctuated<Ident, Token![,]>,
    semi_token: Token![;],
}

#[test]
fn parse_and_to_tokens_round_trip() {
    let source = "example(first, second);";
    let parsed: Example = syn::parse_str(source).expect("example should parse");

    assert_eq!(parsed.arguments.len(), 2);
    assert_eq!(
        parsed.to_token_stream().to_string(),
        source
            .parse::<proc_macro2::TokenStream>()
            .unwrap()
            .to_string()
    );
}
