#[derive(syn_derive::Parse, syn_derive::ToTokens)]
struct PartialOutput {
    #[syn(first_bad_key)]
    first: syn::Ident,
    #[syn(second_bad_key)]
    second: syn::Ident,
}

fn requires_parse<T: syn::parse::Parse>() {}
fn requires_to_tokens<T: quote::ToTokens>() {}

fn main() {
    requires_parse::<PartialOutput>();
    requires_to_tokens::<PartialOutput>();
}
