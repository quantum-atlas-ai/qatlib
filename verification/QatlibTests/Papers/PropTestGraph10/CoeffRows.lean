/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.PropTestGraph10.MainResults.CoeffBound
public import Qatlib.Papers.PropTestGraph10.MainResults.PartitionMethod.Proposition5ChainIdentity
public import Mathlib.Tactic.NormNum

@[expose] public section


/-! # Full original coefficient and chain targets with satisfiable cube examples

The arbitrary variable universe is retained, and a genuinely nonzero
coordinate polynomial witnesses the hypotheses. Existing public
Proposition 5 is checked on its full original finite-partition target.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical BigOperators
namespace QatlibTests.Papers.PropTestGraph10.CoeffRows
open Qatlib.Papers.PropTestGraph10.MainResults.Model
universe u

/-- The whole original Lemma15 target holds without restricting the variable universe or the monomial domain. -/
theorem wholeOriginal {σ : Type u} [Fintype σ] [DecidableEq σ]
    (P : AcceptancePolynomial σ) {k : ℕ} (d : σ →₀ ℕ) (hd : d.support.card=k) :
    |P.poly.coeff d| ≤ (2 : ℝ)^k :=
  Qatlib.Papers.PropTestGraph10.MainResults.CoeffBound.coeffBound P d hd

/-- A coordinate variable is a genuine nonzero polynomial with Boolean values in the unit interval. -/
def coordinate {σ : Type u} [Fintype σ] [DecidableEq σ] (a : σ) : AcceptancePolynomial σ where
  poly := MvPolynomial.X a
  multilinear := by
    intro e he i
    have heq : Finsupp.single a 1=e := by
      by_contra hn
      apply he
      rw [MvPolynomial.coeff_X, ite_eq_right hn]
    subst e
    by_cases h : a=i <;> simp [h]
  nonneg := by
    intro x hx
    rw [MvPolynomial.eval_X]
    rcases hx a with h | h <;> simp [h]
  le_one := by
    intro x hx
    rw [MvPolynomial.eval_X]
    rcases hx a with h | h <;> simp [h]

/-- The actual coordinate example has nonzero coefficient one. -/
theorem coordinateCoeff :
    (coordinate (0 : Fin 1)).poly.coeff (Finsupp.single 0 1)=1 := by
  simp [coordinate]

/-- A monomial with exponent two has actual coefficient zero in the multilinear coordinate example. -/
theorem squareZero :
    (coordinate (0 : Fin 1)).poly.coeff (Finsupp.single 0 2)=0 := by
  have he : (Finsupp.single 0 1 : Fin 1 →₀ ℕ) ≠ Finsupp.single 0 2 := by
    intro h
    have hh := congrArg (fun f : Fin 1 →₀ ℕ => f 0) h
    norm_num at hh
  simp [coordinate, MvPolynomial.coeff_X, he]

/-- The same whole coefficient theorem applies to an actual variable type in a higher universe. -/
theorem liftedCoeff :
    |(coordinate (ULift.up (0 : Fin 1) : ULift.{1} (Fin 1))).poly.coeff
      (Finsupp.single (ULift.up 0) 1)| ≤ 2 := by
  simpa using wholeOriginal (k := 1) (coordinate (ULift.up (0 : Fin 1) : ULift.{1} (Fin 1)))
    (Finsupp.single (ULift.up 0) 1) (by simp)

/-- The full original closed Proposition5 statement is the actual proved public chain identity. -/
theorem closedProp5 {k : ℕ} {L'' L : Finpartition (Finset.univ : Finset (Fin k))}
    (h : L'' < L) :
    ∑ L' ∈ Finset.univ.filter
      (fun L' : Finpartition (Finset.univ : Finset (Fin k)) => L'' ≤ L' ∧ L' ≤ L),
      chainCoeff L' L=0 :=
  Qatlib.Papers.PropTestGraph10.MainResults.PartitionMethod.proposition5_chain_identity h

end QatlibTests.Papers.PropTestGraph10.CoeffRows
