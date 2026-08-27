#[derive(syn_derive::Parse, syn_derive::ToTokens)]
union Unsupported {
    value: u32,
}

fn main() {}
