/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SwitchAdiab12.MainResults.SpectralComparison
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.Analysis.Calculus.Deriv.Mul

@[expose] public section

/-!
# Continuing the isolated spectral branch

A smooth Hamiltonian in [ElgartHagedorn2012SwitchAdiab, Assumption I.1]
can have several isolated spectral values. We follow one continuous branch.
The derivative of its energy and continuity of the full projection follow
from the two-time identities, including for infinite-rank projections.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.SwitchAdiab12.MainResults.Spectral

open Filter Set

open scoped Topology ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- A smooth self-adjoint Hamiltonian path with one continuously selected
isolated energy and a uniform gap. The path may be constant outside [0,1]. -/
structure Branch (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] where
  /-- The bounded Hamiltonian at each rescaled time. -/
  H : ℝ → (E →L[ℂ] E)
  /-- The selected real energy along the path. -/
  energy : ℝ → ℝ
  /-- A single lower bound on the distance to the remaining spectrum. -/
  gap : ℝ
  /-- The Hamiltonian is smooth in the operator norm. -/
  smooth : ContDiff ℝ ∞ H
  /-- The energy follows one continuous branch, including at degenerate points. -/
  continuous : Continuous energy
  /-- At every time the Hamiltonian is self-adjoint and the selected spectral value
  is separated from the rest by the same positive gap. -/
  isolated : ∀ s, Isolated (H s) (energy s) gap

namespace Branch

variable (A : Branch E)

/-- The orthogonal spectral projection along the selected branch. -/
def P (s : ℝ) : (E →L[ℂ] E) := proj (A.H s) (A.energy s)

/-- The reduced inverse along the branch, vanishing on the selected eigenspace. -/
def R (s : ℝ) : (E →L[ℂ] E) := reduced (A.H s) (A.energy s)

/-- The branch gap is strictly positive. -/
theorem gap_pos : 0 < A.gap := (A.isolated 0).positive

/-- Continuity of the chosen energy and of the Hamiltonian implies operator-norm
continuity of the projection without a rank restriction. -/
theorem continuous_P : Continuous A.P := by
  let D (s : ℝ) := shifted (A.H s) (A.energy s)
  have hd : Continuous D := A.smooth.continuous.sub (A.continuous.smul continuous_const)
  refine continuous_iff_continuousAt.mpr fun s => tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  refine squeeze_zero (fun _ => norm_nonneg _) (fun t => (A.isolated s).difference_le
    (A.isolated t)) ?_
  have ht := tendsto_iff_norm_sub_tendsto_zero.mp (hd.tendsto s)
  simpa only [mul_zero] using ht.const_mul (2 * A.gap⁻¹)

/-- If the projection has n continuous derivatives, the energy does too.
A local scalar functional normalized on the projection recovers the energy. -/
theorem energy_of_projection {n : ℕ∞ω} (hn : n ≤ ∞) (hp : ContDiff ℝ n A.P) :
    ContDiff ℝ n A.energy := by
  refine contDiff_iff_contDiffAt.mpr fun s => ?_
  obtain ⟨φ, _, hφ⟩ := exists_dual_vector'' ℝ (A.P s)
  have hone : φ (A.P s) = 1 := by
    rw [hφ]
    change ‖proj (A.H s) (A.energy s)‖ = 1
    exact (A.isolated s).proj_norm
  have hne : φ (A.P s) ≠ 0 := by rw [hone]; exact one_ne_zero
  have hu : ContDiff ℝ n (fun t => φ (A.H t * A.P t)) :=
    φ.contDiff.comp ((A.smooth.of_le hn).mul hp)
  have hv : ContDiff ℝ n (fun t => φ (A.P t)) := φ.contDiff.comp hp
  refine (hu.contDiffAt.div hv.contDiffAt hne).congr_of_eventuallyEq ?_
  filter_upwards [(hv.continuous.tendsto s).eventually_ne hne] with t ht
  change A.energy t = φ (A.H t * proj (A.H t) (A.energy t)) / φ (A.P t)
  rw [(A.isolated t).mul_proj, map_smul, smul_eq_mul]
  exact (mul_div_cancel_right₀ _ ht).symm

/-- Projection regularity transfers to the reduced inverse by ordinary inversion
of the operator obtained by adding the projection to H − E. -/
theorem reduced_of_projection {n : ℕ∞ω} (hn : n ≤ ∞) (hp : ContDiff ℝ n A.P) :
    ContDiff ℝ n A.R := by
  have he := A.energy_of_projection hn hp
  let D (s : ℝ) := shifted (A.H s) (A.energy s) + A.P s
  have hd : ContDiff ℝ n D := ((A.smooth.of_le hn).sub (he.smul_const (1 : (E →L[ℂ] E)))).add hp
  have hu : ContDiff ℝ n (fun t => Ring.inverse (D t)) := by
    refine contDiff_iff_contDiffAt.mpr fun t => ?_
    have ht : ContDiffAt ℝ n Ring.inverse (D t) :=
      contDiffAt_ringInverse ℝ (A.isolated t).regularized
    exact ht.comp t hd.contDiffAt
  have hr : A.R = (fun t => Ring.inverse (D t) - A.P t) :=
    funext fun t => (A.isolated t).reduced_eq
  rw [hr]
  exact hu.sub hp

/-- The reduced inverse is continuous along a continuously selected spectral branch. -/
theorem continuous_R : Continuous A.R :=
  (A.reduced_of_projection (n := 0) (by simp) (contDiff_zero.mpr A.continuous_P)).continuous

/-- The energy is differentiable even though the branch is only assumed continuous.
The proof sandwiches the difference of the Hamiltonians between the two projections. -/
theorem differentiable_energy : Differentiable ℝ A.energy := by
  intro s
  obtain ⟨φ, _, hφ⟩ := exists_dual_vector'' ℝ (A.P s)
  have hne : φ (A.P s * A.P s) ≠ 0 := by
    have hid : A.P s * A.P s = A.P s := (A.isolated s).idempotent
    rw [hid, hφ]
    change ‖proj (A.H s) (A.energy s)‖ ≠ 0
    rw [(A.isolated s).proj_norm]
    exact one_ne_zero
  have hp : Tendsto A.P (𝓝[≠] s) (𝓝 (A.P s)) :=
    (A.continuous_P.tendsto s).mono_left nhdsWithin_le_nhds
  have hh := hasDerivAt_iff_tendsto_slope.mp
    ((A.smooth.differentiable (by simp)) s).hasDerivAt
  have ht := (φ.continuous.tendsto _).comp ((hh.const_mul (A.P s)).mul hp)
  have hb := (φ.continuous.tendsto _).comp (hp.const_mul (A.P s))
  refine (HasDerivAt.differentiableAt (hasDerivAt_iff_tendsto_slope.mpr
    ((ht.div hb hne).congr' ?_)))
  filter_upwards [hb.eventually_ne hne] with t h
  change φ (A.P s * A.P t) ≠ 0 at h
  change φ (A.P s * slope A.H s t * A.P t) / φ (A.P s * A.P t) =
    slope A.energy s t
  have he : A.P s * (A.H t - A.H s) * A.P t =
      (A.energy t - A.energy s) • (A.P s * A.P t) :=
    (A.isolated s).energy_difference (A.isolated t)
  rw [slope_def_module, mul_smul_comm, smul_mul_assoc, he, map_smul, map_smul,
    smul_eq_mul, smul_eq_mul, ← mul_assoc, mul_div_cancel_right₀ _ h,
    slope_def_field, div_eq_inv_mul]

end Branch

end Qatlib.Papers.SwitchAdiab12.MainResults.Spectral
