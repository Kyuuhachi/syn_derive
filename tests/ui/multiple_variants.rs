#[derive(syn_derive::Parse)]
enum MultipleVariants {
    #[parse(first_variant_bad_key)]
    First {
        #[syn(first_field_bad_key)]
        value: syn::Ident,
    },
    #[parse(second_variant_bad_key)]
    Second {
        #[syn(second_field_bad_key)]
        value: syn::Ident,
    },
}

fn main() {}
