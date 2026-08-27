#[derive(syn_derive::Parse, syn_derive::ToTokens)]
struct MalformedExpressions {
    #[parse(=)]
    parsed: syn::Ident,
    #[to_tokens(=)]
    tokenized: syn::Ident,
}

fn main() {}
