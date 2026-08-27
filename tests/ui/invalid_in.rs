#[derive(syn_derive::ToTokens)]
struct InvalidIn {
    #[syn(in = missing)]
    value: syn::Ident,
}

fn main() {}
