//! Construction of quotient types

use crate::env::{ConstructorData, Declar, DeclarInfo, InductiveData, EnvLimit};
use crate::expr::{BinderStyle, BinderStyle::*};
use crate::tc::TypeChecker;
use crate::util::TcCtx;

/// From `in ctx, [a, b, c, .., n]`, create `app(app(app(a, b), c).. n)`
#[macro_export]
macro_rules! app {
    ( in $ctx:expr; $fun:expr, $arg:expr ) => {
        {
            $ctx.mk_app($fun, $arg)
        }
    };
    ( in $ctx:expr; $fun:expr, $arg:expr, $($tl:expr),*) => {
        {
            let mut base = $ctx.mk_app($fun, $arg);
            $(
                base = $ctx.mk_app(base, $tl);
            )*
            base
        }
    }
}

/// Create a pi telescope from a list of binders and a body, but...\
/// 1. Do not perform abstraction, because the binders are not `Local`s.
/// 2. Use anonymous binder names
#[macro_export]
macro_rules! arrow {
    ( in $ctx:expr; $dom:expr, $body:expr ) => {
        {
            let anon = $ctx.anonymous();
            $ctx.mk_pi(anon, BinderStyle::Default, $dom, $body)
        }
    };
    ( in $ctx:expr; $dom:expr, $($tl:expr),* ) => {
        {
            let anon = $ctx.anonymous();
            let inner = arrow!(in $ctx; $($tl),*);
            $ctx.mk_pi(anon, BinderStyle::Default, $dom, inner)
        }
    }
}

/// Create a pi telescope from a list of binders and a body, and perform
/// abstraction (re-binding any free variables in the body to suit the pi telescope
/// being constructed).
#[macro_export]
macro_rules! pi_telescope {
    ( in $ctx:expr; $body:expr ) => {
        { $body }
    };
    ( in $ctx:expr; $ty:expr, $($tl:expr),*) => {

        {
            let inner = pi_telescope!(in $ctx; $($tl),*);
            $ctx.abstr_pi($ty, inner)
        }
    }
}

/// The `Quot` declarations rely on `Eq` being defined as it is in
/// the prelude, so a prereq for checking the `Quot` declarations is asserting
/// that a propery constructed `Eq` and `Eq.refl`
fn check_eq<'x, 't: 'x, 'p: 't>(ctx: &'x mut TcCtx<'t, 'p>, declar: &Declar<'p>) -> Result<(), String> {
    let name = ctx.str1("Eq");
    let env = ctx.export_file.new_env(EnvLimit::ByName(declar.info().name));
    let Some(InductiveData { info, num_params: 2, all_ctor_names, .. }) =
        env.get_inductive(&name).cloned()
    else {
        return Err("cannot add Quot without the Eq inductive".into());
    };
    let &[ctor_name] = all_ctor_names.as_ref() else {
        return Err("Eq must have one constructor".into());
    };
    let Some(ConstructorData { info: ctor, .. }) = env.get_constructor(&ctor_name) else {
        return Err("missing Eq constructor".into());
    };
    let &[u] = ctx.read_levels(info.uparams).as_ref() else {
        return Err("Eq must have one universe parameter".into());
    };
    let &[ctor_u] = ctx.read_levels(ctor.uparams).as_ref() else {
        return Err("Eq constructor must have one universe parameter".into());
    };
    let alpha_name = ctx.str1("α");
    let sort = ctx.mk_sort(u);
    let prop = ctx.prop();
    let alpha = ctx.mk_unique(alpha_name, Implicit, sort);
    let inner = arrow!(in ctx; alpha, alpha, prop);
    let expected_eq = pi_telescope!(in ctx; alpha, inner);
    if !ctx.alpha_eq(info.ty, expected_eq) {
        return Err("invalid Eq type".into());
    }
    let sort = ctx.mk_sort(ctor_u);
    let alpha = ctx.mk_unique(alpha_name, Implicit, sort);
    let a_name = ctx.str1("a");
    let a = ctx.mk_unique(a_name, Default, alpha);
    let levels = ctx.alloc_levels_slice(&[ctor_u]);
    let eq_const = ctx.mk_const(name, levels);
    let result = app!(in ctx; eq_const, alpha, a, a);
    let expected_ctor = pi_telescope!(in ctx; alpha, a, result);
    if !ctx.alpha_eq(ctor.ty, expected_ctor) {
        return Err("invalid Eq constructor type".into());
    }
    Ok(())
}

#[allow(non_snake_case)]
pub fn check_quot<'x, 't: 'x, 'p: 't>(ctx: &'x mut TcCtx<'t, 'p>, declar: &Declar<'p>) -> Result<(), String> {
    use crate::util::NamePtr;
    let quot_name = ctx.export_file.name_cache.quot.ok_or("missing quotient type")?;
    let quot_mk_name = ctx.export_file.name_cache.quot_mk.unwrap_or_else(|| ctx.str2("Quot", "mk"));
    let quot_lift_name = ctx.export_file.name_cache.quot_lift.unwrap_or_else(|| ctx.str2("Quot", "lift"));
    let quot_ind_name = ctx.export_file.name_cache.quot_ind.unwrap_or_else(|| ctx.str2("Quot", "ind"));
    if ![quot_name, quot_mk_name, quot_lift_name, quot_ind_name].contains(&declar.info().name) {
        return Err(format!("invalid quotient declaration {:?}", ctx.debug_print(declar.info().name)));
    }
    let u = ctx.str1("u");
    let u_level = ctx.param(u);
    let v = ctx.str1("v");
    let v_level = ctx.param(v);
    let expected_uparams = if declar.info().name == quot_lift_name {
        ctx.alloc_levels_slice(&[u_level, v_level])
    } else {
        ctx.alloc_levels_slice(&[u_level])
    };
    if declar.info().uparams != expected_uparams {
        return Err(format!("invalid universe parameters for {:?}", ctx.debug_print(declar.info().name)));
    }

    let env = ctx.export_file.new_env(EnvLimit::ByName(declar.info().name));
    let dependencies: &[NamePtr<'_>] = if declar.info().name == quot_name {
        &[]
    } else if declar.info().name == quot_mk_name {
        &[quot_name]
    } else {
        &[quot_name, quot_mk_name]
    };
    for dependency in dependencies {
        if !matches!(env.get_declar(dependency), Some(Declar::Quot { .. })) {
            return Err(format!("missing earlier quotient primitive {:?}", ctx.debug_print(*dependency)));
        }
    }
    if declar.info().name == quot_name {
        check_eq(ctx, declar)?;
    }

    let prop = ctx.prop();
    let q_name = ctx.str1("q");
    let sort_u = ctx.mk_sort(u_level);

    let levels_u = ctx.alloc_levels_slice(&[u_level]);

    let A_name = ctx.str1("A");
    let B_name = ctx.str1("B");
    let r_name = ctx.str1("r");
    let f_name = ctx.str1("f");
    let a_name = ctx.str1("a");
    let b_name = ctx.str1("b");

    // local for `{A : Sort u}`
    let A = ctx.mk_unique(A_name, Implicit, sort_u);
    let A_A_Prop = arrow!(in ctx; A, A, prop);
    
    // local for `(r : A -> A -> Prop)`
    let r = ctx.mk_unique(r_name, Default, A_A_Prop);
    // local for `(a1 : A)`
    let a = ctx.mk_unique(a_name, Default, A);
    // local for `(b : A)`
    let b = ctx.mk_unique(b_name, Default, A);

    // Quot : Π {A : Sort u}, (A → A → Prop) → Sort u
    let expected_quot = Declar::Quot {
        info: DeclarInfo { name: quot_name, uparams: levels_u, ty: pi_telescope!(in ctx; A, r, sort_u) },
    };
    let quot_const = ctx.mk_const(expected_quot.info().name, levels_u);
    let quot_A_r = app!(in ctx; quot_const, A, r);

    // Quot.mk : Π {A : Sort u} (r : A → A → Prop), A → @Quot A r
    let expected_quot_mk = Declar::Quot {
        info: DeclarInfo {
            name: quot_mk_name,
            uparams: levels_u,
            ty: pi_telescope! {
                in ctx;
                A,
                r,
                arrow!(in ctx; A, quot_A_r)
            },
        },
    };

    let quot_mk_const = ctx.mk_const(expected_quot_mk.info().name, levels_u);
    let eq_name = ctx.str1("Eq");

    let rab = app!(in ctx; r, a, b);

    if declar.info().name == quot_name {
        let mut tc = TypeChecker::new(ctx, &env, Some(*declar.info()));
        tc.check_derived_expr(declar.info().name, "quotient type", declar.info().ty, expected_quot.info().ty)
    } else if declar.info().name == quot_mk_name {
        let mut tc = TypeChecker::new(ctx, &env, Some(*declar.info()));
        tc.check_derived_expr(declar.info().name, "quotient type", declar.info().ty, expected_quot_mk.info().ty)
    } else if declar.info().name == quot_lift_name {
        let sort_v = ctx.mk_sort(v_level);
        let levels_v = ctx.alloc_levels_slice(&[v_level]);
        let levels_uv = declar.info().uparams;
        check_eq(ctx, declar)?;
        // local for `{B : Sort v}`
        let B = ctx.mk_unique(B_name, Implicit, sort_v);

        let A_B = arrow!(in ctx; A, B);

        // local for `(f : A -> B)`
        let f = ctx.mk_unique(f_name, Default, A_B);
 
        let eq_const = ctx.mk_const(eq_name, levels_v);
        let fa = app!(in ctx; f, a);
        let fb = app!(in ctx; f, b);

        // @eq B (f a) = (f b)
        let eq_app = app!(in ctx; eq_const, B, fa, fb);

        // (∀ (a b : A), r a b → f a = f b)
        let lift_inner = pi_telescope! {
            in ctx;
            a,
            b,
            arrow! {
                in ctx;
                rab,
                eq_app
            }
        };

        // Quot.lift : Π {A : Sort u} {r : A → A → Prop} {B : Sort v} (f : A → B),
        //   (∀ (a b : A), r a b → f a = f b) → @Quot A r → B
        let expected_quot_lift = Declar::Quot {
            info: DeclarInfo {
                name: declar.info().name,
                uparams: levels_uv,
                ty: pi_telescope! {
                    in ctx;
                    A,
                    r,
                    B,
                    f,
                    arrow! {
                        in ctx;
                        lift_inner,
                        quot_A_r,
                        B
                    }
                },
            },
        };
        let mut tc = TypeChecker::new(ctx, &env, Some(*declar.info()));
        tc.check_derived_expr(declar.info().name, "quotient type", declar.info().ty, expected_quot_lift.info().ty)
    } else if declar.info().name == quot_ind_name {
        // {B : @Quot A r → Prop}
        let quot_A_r_prop = arrow!(in ctx; quot_A_r, prop);

        let B_local = ctx.mk_unique(B_name, Implicit, quot_A_r_prop);

        // (q : @Quot A r)
        let q_local = ctx.mk_unique(q_name, Default, quot_A_r);

        // @Quot.mk A r a
        let quot_mk_app = app!(in ctx; quot_mk_const, A, r, a);

        // (∀ (a : A), B (@Quot.mk A r a))
        let lhs = pi_telescope!(in ctx; a, app!(in ctx; B_local, quot_mk_app));
        //  ∀ (q : @Quot A r), B q
        let rhs = pi_telescope!(in ctx; q_local, app!(in ctx; B_local, q_local));

        // Quot.ind : ∀ {A : Sort u} {r : A → A → Prop} {B : @Quot A r → Prop},
        //           (∀ (a : A), B (@Quot.mk A r a)) → ∀ (q : @Quot A r), B q
        let expected_quot_ind = Declar::Quot {
            info: DeclarInfo {
                name: declar.info().name,
                uparams: levels_u,
                ty: pi_telescope!(in ctx; A, r, B_local, arrow!(in ctx; lhs, rhs)),
            },
        };

        let mut tc = TypeChecker::new(ctx, &env, Some(*declar.info()));
        tc.check_derived_expr(declar.info().name, "quotient type", declar.info().ty, expected_quot_ind.info().ty)
    } else {
        Err(format!("invalid quotient declaration {:?}", ctx.debug_print(declar.info().name)))
    }
}
