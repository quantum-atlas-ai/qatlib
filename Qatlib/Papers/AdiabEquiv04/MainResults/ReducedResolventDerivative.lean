/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Dynamics.Evolution.TimeEvolution.TimeOrderedEvolution

@[expose] public section

/-!
# Derivative bounds for the reduced resolvent

In the estimate used in [AharonovEtAl2007Adiabatic], Claim 3.9,
the derivative of the adiabatic commutator solution must be controlled
uniformly by the gap. Differentiating the complementary inverse
identities removes the diagonal part of the projector derivative.
For an affine Hamiltonian this gives an explicit inverse-cubic gap bound
for the derivative of the commutator solution.
-/

set_option autoImplicit false
noncomputable section

open Matrix Filter
open scoped Matrix.Norms.L2Operator Topology

namespace Qatlib.Papers.AdiabEquiv04.MainResults

variable {n : ℕ}

/-- Differentiating the two reduced-resolvent identities gives its derivative
from the derivatives of the energy-shifted Hamiltonian and the projector. -/
theorem reduced_resolvent_derivative
    (A P R : ℝ → Matrix (Fin n) (Fin n) ℂ)
    (Adot Pdot Rdot : Matrix (Fin n) (Fin n) ℂ) (s : ℝ)
    (hA : HasDerivAt A Adot s) (hP : HasDerivAt P Pdot s) (hR : HasDerivAt R Rdot s)
    (hRA : ∀ᶠ u in 𝓝 s, R u * A u = 1 - P u)
    (hAR : A s * R s = 1 - P s)
    (hRP : ∀ᶠ u in 𝓝 s, R u * P u = 0) :
    Rdot = -(R s * Adot * R s) - R s * Pdot - Pdot * R s := by
  have hd₁ : Rdot * A s + R s * Adot = -Pdot :=
    (hR.fun_mul hA).unique ((hP.const_sub 1).congr_of_eventuallyEq hRA)
  have hd₂ : Rdot * P s + R s * Pdot = 0 :=
    (hR.fun_mul hP).unique ((hasDerivAt_const s 0).congr_of_eventuallyEq hRP)
  have hleft := congrArg (fun Z : Matrix (Fin n) (Fin n) ℂ => Z * R s) hd₁
  have heq : (Rdot * A s + R s * Adot) * R s =
      Rdot * (A s * R s) + R s * Adot * R s := by noncomm_ring
  rw [heq, hAR, neg_mul] at hleft
  calc
    Rdot = (Rdot * (1 - P s) + R s * Adot * R s) + (Rdot * P s + R s * Pdot) -
        (R s * Adot * R s + R s * Pdot) := by noncomm_ring
    _ = _ := by rw [hleft, hd₂]; abel

/-- The operator norm of a three-factor product is bounded by the product
of pointwise nonnegative upper bounds for its factors. -/
private theorem norm_three_mul_le
    (A B C : Matrix (Fin n) (Fin n) ℂ) {a b c : ℝ}
    (ha : ‖A‖ ≤ a) (hb : ‖B‖ ≤ b) (hc : ‖C‖ ≤ c) :
    ‖A * B * C‖ ≤ a * b * c := by
  calc
    _ ≤ ‖A * B‖ * ‖C‖ := norm_mul_le _ _
    _ ≤ (‖A‖ * ‖B‖) * ‖C‖ := mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
    _ ≤ _ := by
      exact mul_le_mul (mul_le_mul ha hb (norm_nonneg _) ((norm_nonneg _).trans ha))
        hc (norm_nonneg _) (mul_nonneg ((norm_nonneg _).trans ha) ((norm_nonneg _).trans hb))

/-- Triangle inequality for a sum of three matrices. -/
private theorem norm_three_add_le (A B C : Matrix (Fin n) (Fin n) ℂ) :
    ‖A + B + C‖ ≤ ‖A‖ + ‖B‖ + ‖C‖ :=
  (norm_add_le (A + B) C).trans (add_le_add (norm_add_le A B) le_rfl)

set_option maxHeartbeats 600000 in
/-- For the affine drive `B`, the projector derivative is expressed using
the reduced resolvent. The derivative of the resulting commutator solution
then has norm at most `30 * d² / γ³` when the drive is bounded by `d`.
Here `A` is the Hamiltonian shifted by its ground energy. -/
theorem affine_adiabatic_commutator_derivative_bound
    (A P R : ℝ → Matrix (Fin n) (Fin n) ℂ)
    (Adot Pdot Rdot B : Matrix (Fin n) (Fin n) ℂ) (s γ d : ℝ) (hγ : 0 < γ)
    (hA : HasDerivAt A Adot s) (hP : HasDerivAt P Pdot s) (hR : HasDerivAt R Rdot s)
    (hRA : ∀ᶠ u in 𝓝 s, R u * A u = 1 - P u) (hAR : A s * R s = 1 - P s)
    (hRP : ∀ᶠ u in 𝓝 s, R u * P u = 0)
    (hVelocity : Pdot = -(R s * B * P s + P s * B * R s))
    (hA_bound : ‖Adot‖ ≤ 2 * d) (hB_bound : ‖B‖ ≤ d) (hP_bound : ‖P s‖ ≤ 1)
    (hR_bound : ‖R s‖ ≤ 1 / γ) (hPdot_bound : ‖Pdot‖ ≤ d / γ) :
    let V := fun u => -(R u * B * P u + P u * B * R u)
    let X := fun u => R u * V u * P u + P u * V u * R u
    ∃ Xdot, HasDerivAt X Xdot s ∧ ‖Xdot‖ ≤ 30 * d ^ 2 / γ ^ 3 := by
  intro V X
  have hRformula := reduced_resolvent_derivative A P R Adot Pdot Rdot s hA hP hR hRA hAR hRP
  have hd : 0 ≤ d := (norm_nonneg B).trans hB_bound
  have hg : 0 ≤ 1 / γ := one_div_nonneg.mpr hγ.le
  have hv : 0 ≤ d / γ := div_nonneg hd hγ.le
  have hRdot_bound : ‖Rdot‖ ≤ 4 * d / γ ^ 2 := by
    rw [hRformula]
    have h₁ := norm_three_mul_le (R s) Adot (R s) hR_bound hA_bound hR_bound
    have h₂ : ‖R s * Pdot‖ ≤ (1 / γ) * (d / γ) :=
      (norm_mul_le _ _).trans (mul_le_mul hR_bound hPdot_bound (norm_nonneg _) hg)
    have h₃ : ‖Pdot * R s‖ ≤ (d / γ) * (1 / γ) :=
      (norm_mul_le _ _).trans (mul_le_mul hPdot_bound hR_bound (norm_nonneg _) hv)
    have hsub := norm_sub_le (-(R s * Adot * R s)) (R s * Pdot)
    rw [norm_neg] at hsub
    calc
      _ ≤ ‖R s * Adot * R s‖ + ‖R s * Pdot‖ + ‖Pdot * R s‖ := by
        exact (norm_sub_le (-(R s * Adot * R s) - R s * Pdot) (Pdot * R s)).trans
          (add_le_add hsub le_rfl)
      _ ≤ 1 / γ * (2 * d) * (1 / γ) + 1 / γ * (d / γ) + d / γ * (1 / γ) :=
        add_le_add (add_le_add h₁ h₂) h₃
      _ = _ := by simp only [div_eq_mul_inv]; ring
  let Vdot := -((Rdot * B * P s + R s * B * Pdot) +
    (Pdot * B * R s + P s * B * Rdot))
  have hV : HasDerivAt V Vdot s := by
    exact (((hR.mul_const B).fun_mul hP).add ((hP.mul_const B).fun_mul hR)).neg
  have hVs : V s = Pdot := hVelocity.symm
  have hVdot_bound : ‖Vdot‖ ≤ 10 * d ^ 2 / γ ^ 2 := by
    change ‖-((Rdot * B * P s + R s * B * Pdot) +
      (Pdot * B * R s + P s * B * Rdot))‖ ≤ _
    rw [norm_neg]
    have h₁ := norm_three_mul_le Rdot B (P s) hRdot_bound hB_bound hP_bound
    have h₂ := norm_three_mul_le (R s) B Pdot hR_bound hB_bound hPdot_bound
    have h₃ := norm_three_mul_le Pdot B (R s) hPdot_bound hB_bound hR_bound
    have h₄ := norm_three_mul_le (P s) B Rdot hP_bound hB_bound hRdot_bound
    calc
      _ ≤ (‖Rdot * B * P s‖ + ‖R s * B * Pdot‖) +
          (‖Pdot * B * R s‖ + ‖P s * B * Rdot‖) :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (norm_add_le _ _))
      _ ≤ (4 * d / γ ^ 2 * d * 1 + 1 / γ * d * (d / γ)) +
          (d / γ * d * (1 / γ) + 1 * d * (4 * d / γ ^ 2)) :=
        add_le_add (add_le_add h₁ h₂) (add_le_add h₃ h₄)
      _ = _ := by simp only [div_eq_mul_inv]; ring
  let Xdot := ((Rdot * V s + R s * Vdot) * P s + R s * V s * Pdot) +
    ((Pdot * V s + P s * Vdot) * R s + P s * V s * Rdot)
  have hX : HasDerivAt X Xdot s := ((hR.fun_mul hV).fun_mul hP).fun_add
    ((hP.fun_mul hV).fun_mul hR)
  refine ⟨Xdot, hX, ?_⟩
  have hVnorm : ‖V s‖ ≤ d / γ := by rw [hVs]; exact hPdot_bound
  have h₁ := norm_three_mul_le Rdot (V s) (P s) hRdot_bound hVnorm hP_bound
  have h₂ := norm_three_mul_le (R s) Vdot (P s) hR_bound hVdot_bound hP_bound
  have h₃ := norm_three_mul_le (R s) (V s) Pdot hR_bound hVnorm hPdot_bound
  have h₄ := norm_three_mul_le Pdot (V s) (R s) hPdot_bound hVnorm hR_bound
  have h₅ := norm_three_mul_le (P s) Vdot (R s) hP_bound hVdot_bound hR_bound
  have h₆ := norm_three_mul_le (P s) (V s) Rdot hP_bound hVnorm hRdot_bound
  change ‖((Rdot * V s + R s * Vdot) * P s + R s * V s * Pdot) +
      ((Pdot * V s + P s * Vdot) * R s + P s * V s * Rdot)‖ ≤ _
  simp only [add_mul]
  calc
    _ ≤ (‖Rdot * V s * P s‖ + ‖R s * Vdot * P s‖ + ‖R s * V s * Pdot‖) +
        (‖Pdot * V s * R s‖ + ‖P s * Vdot * R s‖ + ‖P s * V s * Rdot‖) := by
      exact (norm_add_le _ _).trans (add_le_add
        (norm_three_add_le (Rdot * V s * P s) (R s * Vdot * P s) (R s * V s * Pdot))
        (norm_three_add_le (Pdot * V s * R s) (P s * Vdot * R s) (P s * V s * Rdot)))
    _ ≤ (4 * d / γ ^ 2 * (d / γ) * 1 + 1 / γ * (10 * d ^ 2 / γ ^ 2) * 1 +
          1 / γ * (d / γ) * (d / γ)) +
        (d / γ * (d / γ) * (1 / γ) + 1 * (10 * d ^ 2 / γ ^ 2) * (1 / γ) +
          1 * (d / γ) * (4 * d / γ ^ 2)) :=
      add_le_add (add_le_add (add_le_add h₁ h₂) h₃) (add_le_add (add_le_add h₄ h₅) h₆)
    _ = _ := by simp only [div_eq_mul_inv]; ring

end Qatlib.Papers.AdiabEquiv04.MainResults
