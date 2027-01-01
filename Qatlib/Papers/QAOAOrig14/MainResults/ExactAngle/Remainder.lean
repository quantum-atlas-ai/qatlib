/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.ExactAngle.Sign
public import Mathlib.Algebra.Polynomial.EraseLead
public import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Division-free remainders over the coefficient ring

Only multiplication by a power of the tested leading coefficient is needed.
This allows later sign decisions at algebraic roots to be pushed back to
ordinary polynomial tests in the input parameters.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults.ExactAngle

open Polynomial

variable {R : Type} [CommRing R]

/-- Evaluate a polynomial after specializing its parameters. -/
def atPoint (u : R →+* ℝ) (p : R[X]) (x : ℝ) := (p.map u).eval x

/-- Erasing a vanishing leading coefficient changes no value. -/
theorem at_erase (u : R →+* ℝ) (q : R[X]) (hu : u q.leadingCoeff = 0) :
    atPoint u q.eraseLead = atPoint u q := by
  ext x
  simp [atPoint, ← self_sub_C_mul_X_pow, hu]

/-- One long-division step written using the two lower tails. -/
def lower (p q : R[X]) :=
  C q.leadingCoeff * p.eraseLead -
    C p.leadingCoeff * (X ^ (p.natDegree - q.natDegree) * q.eraseLead)

/-- The degree falls even if the coefficient ring has zero divisors. -/
theorem lower_degree (p q : R[X]) (hq : 0 < q.natDegree)
    (h : q.natDegree ≤ p.natDegree) : (lower p q).natDegree < p.natDegree := by
  unfold lower
  refine lt_of_le_of_lt (natDegree_sub_le _ _) (max_lt ?_ ?_)
  · apply (natDegree_C_mul_le _ _).trans_lt
    exact (eraseLead_natDegree_le p).trans_lt (by omega)
  apply (natDegree_C_mul_le _ _).trans_lt
  apply natDegree_mul_le.trans_lt
  apply (Nat.add_le_add_right (natDegree_X_pow_le _) _).trans_lt
  have he := eraseLead_natDegree_le q
  omega

/-- At a zero of the second polynomial the remaining evaluation has the
same known multiplier at every specialization. -/
theorem lower_eval (p q : R[X]) (h : q.natDegree ≤ p.natDegree)
    (u : R →+* ℝ) (x : ℝ) (hx : atPoint u q x = 0) :
    atPoint u (lower p q) x = u q.leadingCoeff * atPoint u p x := by
  have e : x ^ p.natDegree = x ^ (p.natDegree - q.natDegree) * x ^ q.natDegree :=
    by rw [← pow_add, Nat.sub_add_cancel h]
  unfold atPoint at hx ⊢
  rw [lower, ← self_sub_C_mul_X_pow, ← self_sub_C_mul_X_pow]
  simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C,
    Polynomial.map_pow, Polynomial.map_X, eval_sub, eval_mul, eval_C, eval_pow, eval_X, hx, e]
  ring

/-- A bounded-degree remainder certificate without any field divisions. -/
theorem remainder (q : R[X]) (hq : 0 < q.natDegree) (p : R[X]) :
    ∃ (r : R[X]) (e : ℕ), r.natDegree < q.natDegree ∧
      ∀ (u : R →+* ℝ) (x : ℝ), atPoint u q x = 0 →
        atPoint u r x = u q.leadingCoeff ^ e * atPoint u p x := by
  induction p using WellFounded.induction (measure fun p : R[X] => p.natDegree).wf with
  | h p ih =>
    rcases lt_or_ge p.natDegree q.natDegree with hl|hl
    · exact ⟨p,0,hl,fun _ _ _ => by rw [pow_zero, one_mul]⟩
    obtain ⟨r,e,hr,he⟩ := ih (lower p q) (lower_degree p q hq hl)
    refine ⟨r,e+1,hr,fun u x hx => ?_⟩
    rw [he u x hx, lower_eval p q hl u x hx, pow_succ, mul_assoc]

end Qatlib.Papers.QAOAOrig14.MainResults.ExactAngle
