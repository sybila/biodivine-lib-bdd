//! Integration tests for the public, low-level `Bdd::mk_*` constructors.
//!
//! These tests live outside the crate on purpose: they only compile if the
//! constructors are actually reachable from downstream code, without a
//! `BddVariableSet` being required for the `num_vars`-based ones.

use biodivine_lib_bdd::{Bdd, BddPartialValuation, BddVariable, BddVariableSet};

fn var(index: usize) -> BddVariable {
    BddVariable::from_index(index)
}

#[test]
fn mk_true_and_false() {
    assert!(Bdd::mk_true(0).is_true());
    assert!(Bdd::mk_true(5).is_true());
    assert_eq!(5, Bdd::mk_true(5).num_vars());
    assert!(Bdd::mk_false(0).is_false());
    assert!(Bdd::mk_false(5).is_false());
    assert_eq!(5, Bdd::mk_false(5).num_vars());

    let set = BddVariableSet::new_anonymous(5);
    assert_eq!(set.mk_true(), Bdd::mk_true(5));
    assert_eq!(set.mk_false(), Bdd::mk_false(5));
}

#[test]
fn mk_var_not_var_and_literal() {
    let set = BddVariableSet::new_anonymous(4);
    for index in 0..4 {
        assert_eq!(set.mk_var(var(index)), Bdd::mk_var(4, var(index)));
        assert_eq!(set.mk_not_var(var(index)), Bdd::mk_not_var(4, var(index)));
        assert_eq!(set.mk_literal(var(index), true), Bdd::mk_var(4, var(index)));
        assert_eq!(
            set.mk_literal(var(index), false),
            Bdd::mk_not_var(4, var(index))
        );
        assert_eq!(
            Bdd::mk_literal(4, var(index), true),
            Bdd::mk_literal(4, var(index), true)
        );
    }

    // The low-level BDDs can be combined like any other BDDs.
    let formula = Bdd::mk_var(4, var(0))
        .and(&Bdd::mk_not_var(4, var(1)))
        .or(&Bdd::mk_literal(4, var(2), true));
    assert_eq!(formula, set.eval_expression_string("x_0 & !x_1 | x_2"));
    assert!(formula.validate().is_ok());
}

#[test]
#[should_panic]
fn mk_var_with_out_of_range_variable_panics() {
    let _ = Bdd::mk_var(3, var(3));
}

#[test]
#[should_panic]
fn mk_not_var_with_out_of_range_variable_panics() {
    let _ = Bdd::mk_not_var(3, var(10));
}

#[test]
#[should_panic]
fn mk_literal_with_out_of_range_variable_panics() {
    let _ = Bdd::mk_literal(3, var(3), true);
}

#[test]
fn mk_conjunctive_clause_matches_variable_set() {
    let set = BddVariableSet::new_anonymous(5);
    let clause =
        BddPartialValuation::from_values(&[(var(0), true), (var(2), false), (var(4), true)]);
    assert_eq!(
        set.mk_conjunctive_clause(&clause),
        Bdd::mk_conjunctive_clause(5, &clause)
    );
    assert_eq!(
        Bdd::mk_conjunctive_clause(5, &BddPartialValuation::empty()),
        Bdd::mk_true(5)
    );
    assert_eq!(
        Bdd::mk_conjunctive_clause(5, &clause),
        set.eval_expression_string("x_0 & !x_2 & x_4")
    );
}

#[test]
#[should_panic]
fn mk_conjunctive_clause_with_out_of_range_variable_panics() {
    let clause = BddPartialValuation::from_values(&[(var(5), true)]);
    let _ = Bdd::mk_conjunctive_clause(5, &clause);
}

#[test]
fn mk_disjunctive_clause_matches_variable_set() {
    let set = BddVariableSet::new_anonymous(5);
    let clause =
        BddPartialValuation::from_values(&[(var(0), true), (var(2), false), (var(4), true)]);
    assert_eq!(
        set.mk_disjunctive_clause(&clause),
        Bdd::mk_disjunctive_clause(5, &clause)
    );
    assert_eq!(
        Bdd::mk_disjunctive_clause(5, &BddPartialValuation::empty()),
        Bdd::mk_false(5)
    );
    assert_eq!(
        Bdd::mk_disjunctive_clause(5, &clause),
        set.eval_expression_string("x_0 | !x_2 | x_4")
    );
}

#[test]
#[should_panic]
fn mk_disjunctive_clause_with_out_of_range_variable_panics() {
    let clause = BddPartialValuation::from_values(&[(var(5), true)]);
    let _ = Bdd::mk_disjunctive_clause(5, &clause);
}
