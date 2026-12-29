//! Integration tests for the public, low-level `Bdd::mk_*` constructors.
//!
//! These tests live outside the crate on purpose: they only compile if the
//! constructors are actually reachable from downstream code, without a
//! `BddVariableSet` being required for the `num_vars`-based ones.

use biodivine_lib_bdd::{Bdd, BddPartialValuation, BddValuation, BddVariable, BddVariableSet};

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
fn mk_partial_valuation_matches_conjunctive_clause() {
    let set = BddVariableSet::new_anonymous(5);
    let clause =
        BddPartialValuation::from_values(&[(var(0), true), (var(2), false), (var(4), true)]);
    assert_eq!(
        set.mk_conjunctive_clause(&clause),
        Bdd::mk_partial_valuation(5, &clause)
    );
    assert_eq!(
        Bdd::mk_partial_valuation(5, &BddPartialValuation::empty()),
        Bdd::mk_true(5)
    );
    assert_eq!(
        Bdd::mk_partial_valuation(5, &clause),
        set.eval_expression_string("x_0 & !x_2 & x_4")
    );
}

#[test]
#[should_panic]
fn mk_partial_valuation_with_out_of_range_variable_panics() {
    let clause = BddPartialValuation::from_values(&[(var(5), true)]);
    let _ = Bdd::mk_partial_valuation(5, &clause);
}

#[test]
fn mk_dnf_and_mk_dnf_valuation() {
    let set = BddVariableSet::new_anonymous(3);
    let clauses = [
        BddPartialValuation::from_values(&[(var(0), true), (var(1), false)]),
        BddPartialValuation::from_values(&[(var(2), true)]),
    ];
    let dnf_refs: Vec<&BddPartialValuation> = clauses.iter().collect();
    assert_eq!(set.mk_dnf_ref(&dnf_refs), Bdd::mk_dnf(3, &dnf_refs));
    assert_eq!(
        Bdd::mk_dnf(3, &dnf_refs),
        set.eval_expression_string("(x_0 & !x_1) | x_2")
    );
    assert_eq!(Bdd::mk_dnf(3, &[]), Bdd::mk_false(3));

    let valuations = [
        BddValuation::new(vec![true, false, true]),
        BddValuation::new(vec![false, true, true]),
    ];
    let valuation_refs: Vec<&BddValuation> = valuations.iter().collect();
    assert_eq!(
        set.mk_dnf_valuation_ref(&valuation_refs),
        Bdd::mk_dnf_valuation(3, &valuation_refs)
    );
    assert_eq!(
        Bdd::mk_dnf_valuation(3, &valuation_refs),
        set.eval_expression_string("(x_0 & !x_1 & x_2) | (!x_0 & x_1 & x_2)")
    );
    assert_eq!(Bdd::mk_dnf_valuation(3, &[]), Bdd::mk_false(3));
}

#[test]
#[should_panic]
fn mk_dnf_valuation_with_mismatched_num_vars_panics() {
    let valuations = [BddValuation::new(vec![true, false])];
    let valuation_refs: Vec<&BddValuation> = valuations.iter().collect();
    let _ = Bdd::mk_dnf_valuation(3, &valuation_refs);
}

#[test]
fn mk_cnf_and_mk_cnf_valuation() {
    let set = BddVariableSet::new_anonymous(3);
    let clauses = [
        BddPartialValuation::from_values(&[(var(0), true), (var(1), false)]),
        BddPartialValuation::from_values(&[(var(2), true)]),
    ];
    let cnf_refs: Vec<&BddPartialValuation> = clauses.iter().collect();
    assert_eq!(set.mk_cnf_ref(&cnf_refs), Bdd::mk_cnf(&set, &cnf_refs));
    assert_eq!(
        Bdd::mk_cnf(&set, &cnf_refs),
        set.eval_expression_string("(x_0 | !x_1) & x_2")
    );
    assert_eq!(Bdd::mk_cnf(&set, &[]), Bdd::mk_true(3));

    let valuations = [
        BddValuation::new(vec![true, false, true]),
        BddValuation::new(vec![false, true, true]),
    ];
    let valuation_refs: Vec<&BddValuation> = valuations.iter().collect();
    assert_eq!(
        set.mk_cnf_valuation_ref(&valuation_refs),
        Bdd::mk_cnf_valuation(&set, &valuation_refs)
    );
}

#[test]
#[should_panic]
fn mk_dnf_with_out_of_range_variable_panics() {
    let clauses = [BddPartialValuation::from_values(&[(var(3), true)])];
    let dnf_refs: Vec<&BddPartialValuation> = clauses.iter().collect();
    let _ = Bdd::mk_dnf(3, &dnf_refs);
}

#[test]
#[should_panic]
fn mk_cnf_with_out_of_range_variable_panics() {
    let set = BddVariableSet::new_anonymous(3);
    let clauses = [BddPartialValuation::from_values(&[(var(3), true)])];
    let cnf_refs: Vec<&BddPartialValuation> = clauses.iter().collect();
    let _ = Bdd::mk_cnf(&set, &cnf_refs);
}

#[test]
#[should_panic]
fn mk_cnf_valuation_with_too_short_valuation_panics() {
    // Single-clause case: previously this slipped through the recursion
    // and silently produced a BDD instead of panicking.
    let set = BddVariableSet::new_anonymous(3);
    let valuations = [BddValuation::new(vec![true, false])];
    let valuation_refs: Vec<&BddValuation> = valuations.iter().collect();
    let _ = Bdd::mk_cnf_valuation(&set, &valuation_refs);
}

#[test]
#[should_panic]
fn mk_cnf_valuation_with_too_long_valuation_panics() {
    let set = BddVariableSet::new_anonymous(3);
    let valuations = [BddValuation::new(vec![true, false, true, false])];
    let valuation_refs: Vec<&BddValuation> = valuations.iter().collect();
    let _ = Bdd::mk_cnf_valuation(&set, &valuation_refs);
}
