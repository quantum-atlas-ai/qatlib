/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOACSP16.MainResults.Estimate.Scalar
public import Qatlib.Papers.QAOACSP16.MainResults.Readout.Marked
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# One marked factor and independent neighboring factors

At a marked clause an arbitrary centered readout b can be
correlated with the selected coefficient. Its first-order
term contains their actual cross moment. At unmarked clauses
the centered amplitude cancels the imaginary linear term.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults.Estimate

open Readout PredicateFour.Typicality

variable {V P : Type} [Fintype P] {m : ℕ} {A : Drive V P m}
variable {u : Fin m} {b : P → ℝ} {γ : ℝ}

/-- The moment retained when the phase and readout coefficients
come from the same constraint. -/
def moment (A : Drive V P m) (u : Fin m) (b : P → ℝ) :=
  (A.law u).expect fun p => b p * A.amplitude u p

/-- The linear response has norm at most the phase angle. -/
theorem moment_bound (ha : A.bounded) (hb : ∀ p, |b p| ≤ 1)
    (hγ : 0 ≤ γ) (i : Fin m) : |2*γ*moment A i b| ≤ γ := by
  have hc : |moment A i b| ≤ 1/2 := by
    have hn := norm_mean (A.law i)
      (f := fun p => (↑(b p * A.amplitude i p) : ℂ)) (B := 1/2) (by
        intro p
        rw [Complex.norm_real,Real.norm_eq_abs,abs_mul]
        exact (mul_le_of_le_one_left (abs_nonneg _) (hb p)).trans (ha i p))
    rwa [mean_real,Complex.norm_real,Real.norm_eq_abs] at hn
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*γ)]
  linarith [mul_le_mul_of_nonneg_left hc hγ]

/-- The signed argument in a local phase has modulus at most γ. -/
theorem argument (ha : A.bounded) (hγ : 0 ≤ γ) (i : Fin m) (x : V → Bool) (p : P) :
    |2*γ*A.amplitude i p * charFun (A.support i) x| ≤ γ := by
  rw [abs_mul,Walsh.abs_char,mul_one,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*γ)]
  linarith [mul_le_mul_of_nonneg_left (ha i p) hγ]

/-- The joint average at a marked location, with no symmetry
or within-clause independence assumption. -/
theorem marked_error (ha : A.bounded) (hb : ∀ p, |b p| ≤ 1)
    (hc : (A.law u).expect b = 0) (hγ : 0 ≤ γ) (hγ' : γ ≤ 1) (x : V → Bool) :
    ‖A.marked u b γ x - Complex.I * (↑(2*γ*moment A u b) : ℂ) *
      charFun (A.support u) x‖ ≤ γ^2 := by
  let t (p : P) := 2*γ*A.amplitude u p * charFun (A.support u) x
  let F (p : P) := (b p : ℂ) * (1 + Complex.I * t p)
  have he : mean (A.law u) F =
      Complex.I * (↑(2*γ*moment A u b) : ℂ) * charFun (A.support u) x := by
    have hf (p : P) : F p = (b p : ℂ) +
        (Complex.I * (↑(2*γ*charFun (A.support u) x) : ℂ)) * ↑(b p * A.amplitude u p) := by
      unfold F t
      push_cast
      ring
    rw [funext hf]
    rw [mean_add,mean_mul,mean_real,mean_real,hc,moment]
    push_cast
    ring
  rw [← he,Drive.marked]
  refine mean_error _ fun p => ?_
  have ht : |t p| ≤ γ := argument ha hγ u x p
  unfold F
  rw [← mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hb p)).trans
    ((exp_linear (ht.trans hγ')).trans (pow_le_pow_left₀ (abs_nonneg _) ht _))

/-- After averaging each other clause its phase differs from a
register-independent real factor by at most γ³. -/
theorem unmarked_error (ha : A.bounded) (hc : A.centered)
    (hγ : 0 ≤ γ) (hγ' : γ ≤ 1) (i : Fin m) (x : V → Bool) :
    ‖mean (A.law i) (A.turn i γ x) - (A.cosine i γ : ℂ)‖ ≤ γ^3 := by
  let t (p : P) := 2*γ*A.amplitude i p * charFun (A.support i) x
  let F (p : P) := (Real.cos (t p):ℂ) + Complex.I * t p
  have he : mean (A.law i) F = A.cosine i γ := by
    have hcos (p : P) : Real.cos (t p) = Real.cos (2*γ*A.amplitude i p) := by
      classical
      rcases PredicateFour.FamilySupport.charFun_eq_one_or_neg_one (A.support i) x with h|h <;>
        simp [t,h]
    have hlin (p : P) : Complex.I * (t p : ℂ) =
        (Complex.I * (↑(2*γ*charFun (A.support i) x) : ℂ)) * A.amplitude i p := by
      unfold t
      push_cast
      ring
    unfold F
    simp_rw [hcos,hlin]
    rw [mean_add,mean_mul,mean_real,mean_real,hc i,Complex.ofReal_zero,mul_zero,add_zero]
    rfl
  rw [← he]
  refine mean_error _ fun p => ?_
  have ht : |t p| ≤ γ := argument ha hγ i x p
  exact (exp_cosine (ht.trans hγ')).trans (pow_le_pow_left₀ (abs_nonneg _) ht _)

end Qatlib.Papers.QAOACSP16.MainResults.Estimate
