/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AbelianStabil95.AbelianStabil.Assembly.ProjectedUncompute
public import Qatlib.Foundations.Information.States.PureStateMath.Qubit

@[expose] public section

/-!
# The source error budget for coherent cyclic Fourier readout

[Kitaev1995], Section 5, Theorem 2 and Equation (25). A cyclic
modulus uses one orthogonal input block for each residue. The
same finite error budget works for all moduli fitting the
binary register. Inversion transfers the estimate to ideal
prepared inputs, and orthogonal control branches retain
the worst branch error bound.
-/

set_option autoImplicit false
set_option warningAsError true

noncomputable section

open scoped BigOperators

namespace Qatlib.Papers.AbelianStabil95.AbelianStabil.QFTAlgorithm

/-- The trial failure parameter sufficient for a coherent tolerance on
all moduli that fit in the binary register. -/
def cyclicTrialTolerance (n : ℕ) (η : ℝ) : ℝ := η^2/(4*(2 : ℝ)^n)

/-- The tolerance is valid for the source trial theorem and gives the
desired operator error with the source's factor of two. -/
theorem cyclic_trial_tolerance_spec {n q : ℕ} (hcap : q ≤ 2^n)
    (η : ℝ) (hη : 0 < η) (hη₁ : η ≤ 1) :
    0 < cyclicTrialTolerance n η ∧ cyclicTrialTolerance n η < 1 ∧
    2*Real.sqrt ((q : ℝ)*cyclicTrialTolerance n η) ≤ η := by
  let d := (2 : ℝ)^n
  let ε := cyclicTrialTolerance n η
  have hd : 0 < d := by positivity
  have hd₁ : 1 ≤ d := by
    change 1 ≤ (2 : ℝ)^n
    exact_mod_cast (Nat.one_le_two_pow (n := n))
  have hq : (q : ℝ) ≤ d := by
    change (q : ℝ) ≤ (2 : ℝ)^n
    exact_mod_cast hcap
  have hε : 0 < ε := by unfold ε cyclicTrialTolerance; positivity
  have hde : d*ε = η^2/4 := by
    unfold ε cyclicTrialTolerance d
    field_simp
  have hs : (q : ℝ)*ε ≤ (η/2)^2 := by
    calc
      _ ≤ d*ε := mul_le_mul_of_nonneg_right hq hε.le
      _ = _ := by rw [hde]; ring
  have hr : Real.sqrt ((q : ℝ)*ε) ≤ η/2 :=
    Real.sqrt_le_iff.mpr ⟨by linarith, hs⟩
  refine ⟨hε, ?_, by linarith⟩
  change η^2/(4*d) < 1
  apply (div_lt_one (by positivity : 0 < 4*d)).mpr
  nlinarith only [hd₁, hη, hη₁, mul_nonneg hη.le (sub_nonneg.mpr hη₁)]

/-- Reversing an actual isometric computation on a target prepared by
the ideal computation incurs exactly the forward error on the
corresponding original initialized input. -/
theorem cyclic_inverse_error_on_ideal_output
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (actual : E ≃ₗᵢ[ℂ] E) (x ideal : E) :
    ‖actual.symm ideal - x‖ = ‖ideal - actual x‖ := by
  calc
    _ = ‖actual (actual.symm ideal - x)‖ := (actual.norm_map _).symm
    _ = _ := by rw [map_sub, LinearIsometryEquiv.apply_symm_apply]

/-- A coherent control register combines squared errors by
orthogonal summation. The maximum branch bound applies to a
superposition across different moduli. -/
theorem cyclic_coherent_control_error
    {C S : Type} [Fintype C] [Fintype S] (η : ℝ)
    (δ v : C × S → ℂ)
    (hbound : ∀ c, ∑ s, ‖δ (c,s)‖^2 ≤ η^2 * ∑ s, ‖v (c,s)‖^2) :
    ∑ x, ‖δ x‖^2 ≤ η^2 * ∑ x, ‖v x‖^2 := by
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.mul_sum]
  exact Finset.sum_le_sum fun c _ => hbound c

end Qatlib.Papers.AbelianStabil95.AbelianStabil.QFTAlgorithm
