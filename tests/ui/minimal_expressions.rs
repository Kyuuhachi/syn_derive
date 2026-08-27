struct Custom;

#[derive(syn_derive::Parse, syn_derive::ToTokens)]
struct MinimalExpressions {
    #[parse(|_| unimplemented!())]
    #[to_tokens(|_, _| {})]
    value: Custom,
}

fn main() {}
