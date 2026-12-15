/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QQueryIntro25.MainResults.SourceModel
public import Qatlib.Concepts.Query.LowerBounds.QueryComplexity.DegreeMethod.OrAndSearchUpper

@[expose] public section

/-!
# The dual-adversary algorithm for OR

We give the balanced one-dimensional complex vector realization of
[Hamoudi2025QueryIntro], Proposition 66. The all-zero input has a constant
witness, while each positive input has a witness on its first marked bit.
The squared Euclidean budget is `sqrt n` on either side. The public
two-reflection construction turns these vectors into a bounded-error,
finite-workspace bit-query circuit. The circuit statement uses a nonempty
address register and counts bit-oracle calls.

See [the original paper](https://arxiv.org/abs/2508.08852v1).
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.QQueryIntro25.MainResults

open Qatlib.Papers.QQueryIntro25.MainResults
open Qatlib.Concepts.QueryComplexity.DegreeMethod.OrAndSearchUpper (firstMarked firstMarked_none
  firstMarked_some)
open Qatlib.Concepts.QueryComplexity.Reflections
open Qatlib.Concepts.QueryComplexity.AdversarySearch
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open scoped BigOperators

/-- Balanced scalar witnesses for OR. The all-zero input uses an inverse fourth
root at each address, and a positive input uses the fourth root at its first mark. -/
def orDualWitness (n : ℕ) (x : Fin n → Bool) (i : Fin n) (_ : Fin 1) : ℂ :=
  let a := Real.sqrt (Real.sqrt (n : ℝ))
  match firstMarked n x with
  | none => (a⁻¹ : ℝ)
  | some j => if i = j then (a : ℂ) else 0

/-- For positive width, the scalar OR witnesses have squared Euclidean budget
`sqrt n` and their cross-output inner products sum to one over the differing
coordinates. This is the feasible realization in [Hamoudi2025QueryIntro], Proposition 66. -/
theorem or_dual_witness_feasible (n : ℕ) (hn : 0 < n) :
    SourceDualFeasible id (ORn n) (orDualWitness n) (Real.sqrt (n : ℝ)) := by
  classical
  let s := Real.sqrt (n : ℝ)
  let a := Real.sqrt s
  have hs : 0 < s := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  have ha : 0 < a := Real.sqrt_pos.mpr hs
  have ha2 : a ^ 2 = s := Real.sq_sqrt hs.le
  have hs2 : s ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
  change SourceDualFeasible id (ORn n) (orDualWitness n) s
  constructor
  · intro x
    cases h : firstMarked n x with
    | none =>
      calc
        (∑ i : Fin n, ∑ k : Fin 1, ‖orDualWitness n x i k‖ ^ 2) =
            (n : ℝ) * (a⁻¹) ^ 2 := by
          simp [orDualWitness, h, show Real.sqrt (Real.sqrt (n : ℝ)) = a from rfl,
            Complex.norm_real, Real.norm_eq_abs]
        _ = s := by
          rw [inv_pow, ha2, ← hs2]
          field_simp [hs.ne']
        _ ≤ s := le_rfl
    | some j =>
      have hp (i : Fin n) : (‖orDualWitness n x i 0‖ ^ 2) = if i = j then s else 0 := by
        by_cases hij : i = j <;>
          simp [orDualWitness, h, hij, show Real.sqrt (Real.sqrt (n : ℝ)) = a from rfl,
            Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ha.le, ha2]
      simp only [Fin.sum_univ_one, hp, Finset.sum_ite_eq', Finset.mem_univ, ite_true, le_refl]
  · intro x y hx hy
    have hxzero : ∀ i, x i = false := by
      intro i
      by_contra hi
      have hit : x i = true := Bool.eq_true_of_not_eq_false hi
      have he : ORn n x = true := by simp [ORn, show ∃ j, x j = true from ⟨i, hit⟩]
      simp [he] at hx
    have hnone := (firstMarked_none x).2 hxzero
    cases h : firstMarked n y with
    | none =>
      have hyzero := (firstMarked_none y).1 h
      simp [ORn, hyzero] at hy
    | some j =>
      have hj := (firstMarked_some y j h).1
      have hp (i : Fin n) :
          (if x i ≠ y i then Inner (orDualWitness n x i) (orDualWitness n y i) else 0) =
            if i = j then (1 : ℂ) else 0 := by
        by_cases hij : i = j
        · subst i
          simp [hxzero, hj, orDualWitness, hnone, h, Qatlib.Foundations.PureStateMath.Inner,
            dotProduct,
            show Real.sqrt (Real.sqrt (n : ℝ)) = a from rfl, ha.ne']
        · simp [orDualWitness, h, hij, Qatlib.Foundations.PureStateMath.Inner, dotProduct]
      simp only [id_eq, hp, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- A single universal constant bounds the bit queries of the dual OR algorithm
by `K * sqrt n` for every positive width. The circuit succeeds on every input
with probability at least `2/3`, as in [Hamoudi2025QueryIntro], Proposition 66. -/
theorem exists_uniform_or_query_upper_bound :
    ∃ K : ℝ, 0 < K ∧ ∀ (n : ℕ) (hn : 0 < n),
      ∃ (r : ℕ) (hr : 0 < r) (C : Circuit ((Fin n × Bool) × Fin r))
        (E : Finset ((Fin n × Bool) × Fin r)),
        IsUnitaryCircuit C ∧ (QueryCount C : ℝ) ≤ K * Real.sqrt (n : ℝ) ∧
        ∀ x : Fin n → Bool, (2 / 3 : ℝ) ≤ MeasureProb
          (Run (workspaceBitOracle x) C (Ket ((⟨0, hn⟩, false), ⟨0, hr⟩)))
          (if ORn n x then E else Eᶜ) := by
  refine ⟨2000000, by norm_num, fun n hn => ?_⟩
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hs : 1 ≤ Real.sqrt (n : ℝ) := by simpa using Real.sqrt_le_sqrt hn'
  obtain ⟨r, hr, C, E, hC, hq, _, hsuccess⟩ :=
    twoReflectionQueryAlgorithm (Fin n → Bool) n 1 hn id (ORn n) (orDualWitness n)
      (Real.sqrt (n : ℝ)) (or_dual_witness_feasible n hn) hs
  refine ⟨r, hr, C, E, hC, ?_, hsuccess⟩
  have hq' : (QueryCount C : ℝ) ≤ 1000000 * (Nat.ceil (Real.sqrt (n : ℝ)) : ℝ) := by
    exact_mod_cast hq
  linarith [Nat.ceil_lt_add_one (show 0 ≤ Real.sqrt (n : ℝ) by positivity)]

end Qatlib.Papers.QQueryIntro25.MainResults
