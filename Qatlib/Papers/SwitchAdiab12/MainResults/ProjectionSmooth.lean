/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SwitchAdiab12.MainResults.SpectralBranch

@[expose] public section

/-!
# Smoothness of the full spectral projection

The exact first derivative yields all higher derivatives by induction.
The input in [ElgartHagedorn2012SwitchAdiab, Section III] is the Hamiltonian,
with a continuous selection of isolated energy. No energy derivative or
prior regularity of the eigenspace projection is assumed.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.SwitchAdiab12.MainResults.Spectral.Branch

open Filter Set

open scoped Topology ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

variable (A : Branch E)

/-- The projection derivative equals the negative sum of the two off-diagonal
products of the Hamiltonian derivative with the reduced inverse. -/
theorem projection_derivative (s : ℝ) :
    HasDerivAt A.P (-(A.R s * deriv A.H s * A.P s) - A.P s * deriv A.H s * A.R s) s := by
  let D (t : ℝ) := shifted (A.H t) (A.energy t)
  let V := deriv A.H s - deriv A.energy s • (1 : (E →L[ℂ] E))
  have ht : HasDerivAt D V s :=
    ((A.smooth.differentiable (by simp)) s).hasDerivAt.sub
      ((A.differentiable_energy s).hasDerivAt.smul_const (1 : (E →L[ℂ] E)))
  have hd := hasDerivAt_iff_tendsto_slope.mp ht
  have hp : Tendsto A.P (𝓝[≠] s) (𝓝 (A.P s)) :=
    (A.continuous_P.tendsto s).mono_left nhdsWithin_le_nhds
  have hr : Tendsto A.R (𝓝[≠] s) (𝓝 (A.R s)) :=
    (A.continuous_R.tendsto s).mono_left nhdsWithin_le_nhds
  have h : HasDerivAt A.P (-(A.R s * V * A.P s) - A.P s * V * A.R s) s := by
    refine hasDerivAt_iff_tendsto_slope.mpr
      ((((hd.const_mul (A.R s)).mul hp).neg.sub ((hd.const_mul (A.P s)).mul hr)).congr' ?_)
    refine Eventually.of_forall fun t => ?_
    have he : A.P t - A.P s = -(A.R s * (D t - D s) * A.P t) -
        A.P s * (D t - D s) * A.R t := (A.isolated s).difference (A.isolated t)
    change -(A.R s * slope D s t * A.P t) - A.P s * slope D s t * A.R t = slope A.P s t
    rw [slope_def_module, slope_def_module, he]
    conv_rhs => rw [smul_sub, smul_neg]
    simp only [mul_smul_comm, smul_mul_assoc]
  have hrp : A.R s * A.P s = 0 := (A.isolated s).reduced_proj
  have hpr : A.P s * A.R s = 0 := (A.isolated s).proj_reduced
  dsimp only [V] at h
  simpa only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, hrp, hpr,
    smul_zero, sub_zero] using h

/-- The full spectral projection of a smooth Hamiltonian is smooth in operator
norm along every continuous branch with a positive uniform gap. -/
theorem smooth_P : ContDiff ℝ ∞ A.P := by
  have hP : Differentiable ℝ A.P := fun s => (A.projection_derivative s).differentiableAt
  have hh := (contDiff_infty_iff_deriv.mp A.smooth).2
  have hder : deriv A.P = fun s => -(A.R s * deriv A.H s * A.P s) -
      A.P s * deriv A.H s * A.R s := funext fun s => (A.projection_derivative s).deriv
  refine contDiff_infty.mpr fun n => ?_
  induction n with
  | zero => simpa using (contDiff_zero.mpr A.continuous_P : ContDiff ℝ 0 A.P)
  | succ n ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_deriv]
    refine ⟨hP, by simp, ?_⟩
    rw [hder]
    have hR := A.reduced_of_projection (by simp) ih
    have hv := contDiff_infty.mp hh n
    exact ((hR.mul hv).mul ih).neg.sub ((ih.mul hv).mul hR)

/-- The selected energy inherits smoothness even at infinite spectral multiplicity. -/
theorem smooth_energy : ContDiff ℝ ∞ A.energy :=
  A.energy_of_projection le_rfl A.smooth_P

/-- The reduced inverse along the same branch is smooth in operator norm. -/
theorem smooth_R : ContDiff ℝ ∞ A.R :=
  A.reduced_of_projection le_rfl A.smooth_P

end Qatlib.Papers.SwitchAdiab12.MainResults.Spectral.Branch
