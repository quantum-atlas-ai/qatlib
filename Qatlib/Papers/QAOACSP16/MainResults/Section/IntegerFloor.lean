/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOACSP16.MainResults.Complexity.Restriction
public import Qatlib.Papers.QAOACSP16.MainResults.Fourier.Examples
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Nonzero Fourier coefficients of a Boolean table

On a scope of size r every coefficient is an integer multiple of
2⁻ʳ. This gives the exponential floors in (6.14) and Appendix A
without any lower bound on the probabilities of individual tables.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults.Walsh

open PredicateFour.CSPModel PredicateFour.Typicality PredicateFour.FamilySupport
open Complexity.Table

variable {V : Type} [Fintype V] [DecidableEq V] {k : ℕ}
variable (Q : Predicate V) (hb : ∀ x, Q.val x = 0 ∨ Q.val x = 1)
include hb

/-- The denominator comes from the local table size. -/
theorem integral {T : Finset V} (ht : T ⊆ Q.scope) :
    ∃ z : ℤ, coeff Q.val T = z / (2:ℝ)^Q.scope.card := by
  have h (x : V → Bool) : ∃ z : ℤ, Q.val x * charFun T x = z := by
    rcases hb x with hx|hx
    · exact ⟨0,by simp [hx]⟩
    · rcases charFun_eq_one_or_neg_one T x with hc|hc
      · exact ⟨1,by simp [hx,hc]⟩
      · exact ⟨-1,by simp [hx,hc]⟩
  choose z hz using h
  refine ⟨∑ y : Q.scope → Bool, z (extend Q.scope y),?_⟩
  rw [projection Q.scope Q rfl ht,Int.cast_sum]
  simp only [hz]

/-- A nonzero coefficient has magnitude at least 2⁻ᵏ. -/
theorem floor {T : Finset V} (hw : Q.scope.card ≤ k) (hne : coeff Q.val T ≠ 0) :
    1/(2:ℝ)^k ≤ |coeff Q.val T| := by
  have ht : T ⊆ Q.scope := by by_contra h;exact hne (outside Q h)
  obtain ⟨z,hz⟩ := integral Q hb ht
  have hn : z ≠ 0 := by
    intro h
    simp [h,hz] at hne
  rw [hz,abs_div,abs_of_pos (by positivity : 0 < (2:ℝ)^Q.scope.card)]
  exact div_le_div₀ (abs_nonneg _) (by exact_mod_cast Int.one_le_abs hn)
    (by positivity) (pow_le_pow_right₀ (by norm_num) hw)

/-- The square bound used when adding distinct coefficient contributions. -/
theorem square_floor {T : Finset V} (hw : Q.scope.card ≤ k) (hne : coeff Q.val T ≠ 0) :
    1/(4:ℝ)^k ≤ coeff Q.val T ^ 2 := by
  have h := pow_le_pow_left₀ (by positivity) (floor Q hb hw hne) 2
  rw [sq_abs,div_pow,one_pow,pow_right_comm] at h
  simpa only [show (2:ℝ)^2 = 4 by norm_num] using h

end Qatlib.Papers.QAOACSP16.MainResults.Walsh
