/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SwitchAdiab12.MainResults.GroundSwitch

@[expose] public section

/-!
# Physical time and the rescaled Schrödinger equation

Section I of [ElgartHagedorn2012SwitchAdiab] counts elapsed physical
time τ. We realize (I.1) on the original interval [0,τ] with generator
−iH(t/τ). This cost concerns continuous evolution. No gate decomposition
or query accounting is assumed.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.SwitchAdiab12.MainResults.Spectral.Branch

open Evolution Set

open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  (A : Branch E) {τ : ℝ}

/-- The physical Hamiltonian, run for duration τ by the clock s = t/τ. -/
def schedule (τ t : ℝ) : E →L[ℂ] E := A.H (t / τ)

/-- The actual vector obtained at physical time t from the initial state v. -/
def trajectory (τ : ℝ) (v : E) (t : ℝ) : E := state A.H τ v (t / τ)

/-- Rescaling takes the physical execution window into the closed unit interval. -/
theorem rescale_time (hτ : 0 < τ) {t : ℝ} (ht : t ∈ Icc 0 τ) :
    t / τ ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg ht.1 hτ.le, (div_le_one hτ).mpr ht.2⟩

/-- The physical schedule is smooth and self-adjoint, with derivative supported
in [0,τ]. Its values on the two tails are exactly the prescribed endpoints. -/
theorem schedule_properties (hs : Function.support (deriv A.H) ⊆ Icc (0 : ℝ) 1) (hτ : 0 < τ) :
    ContDiff ℝ ∞ (A.schedule τ) ∧ (∀ t, IsSelfAdjoint (A.schedule τ t)) ∧
    Function.support (deriv (A.schedule τ)) ⊆ Icc (0 : ℝ) τ ∧
    (∀ t ≤ 0, A.schedule τ t = A.H 0) ∧ (∀ t ≥ τ, A.schedule τ t = A.H 1) := by
  refine ⟨A.smooth.comp (contDiff_id.div_const τ), fun t => (A.isolated _).hermitian, ?_, ?_, ?_⟩
  · intro t ht
    have hd : HasDerivAt (A.schedule τ) ((1 / τ) • deriv A.H (t / τ)) t :=
      ((A.smooth.differentiable (by simp) _).hasDerivAt).scomp t
        ((hasDerivAt_id' t).div_const τ)
    have he : deriv A.H (t / τ) ≠ 0 := by
      intro he
      apply ht
      rw [hd.deriv, he, smul_zero]
    obtain ⟨hl, hr⟩ := hs he
    exact ⟨(le_div_iff₀ hτ).mp hl |>.trans' (by simp), (div_le_one hτ).mp hr⟩
  · intro t ht
    have hh := clamp_switch A.smooth hs (t / τ)
    rw [projIcc_of_le_left zero_le_one (div_nonpos_of_nonpos_of_nonneg ht hτ.le)] at hh
    exact hh.symm
  intro t ht
  have hh := clamp_switch A.smooth hs (t / τ)
  rw [projIcc_of_right_le zero_le_one ((one_le_div hτ).mpr ht)] at hh
  exact hh.symm

/-- The physical trajectory starts at v, solves the unscaled equation at
every time, preserves the norm, and reaches the rescaled final state at τ. -/
theorem trajectory_properties (hτ : 0 < τ) (v : E) :
    A.trajectory τ v 0 = v ∧
    (∀ t, HasDerivAt (A.trajectory τ v)
      ((-Complex.I) • A.schedule τ t (A.trajectory τ v t)) t) ∧
    (∀ t, ‖A.trajectory τ v t‖ = ‖v‖) ∧ A.trajectory τ v τ = state A.H τ v 1 := by
  refine ⟨?_, ?_, fun t => state_norm A.smooth.continuous
    (fun s => (A.isolated s).hermitian) τ v _, ?_⟩
  · rw [trajectory, zero_div, state_initial A.smooth.continuous]
  · intro t
    have hd := (state_derivative A.smooth.continuous τ v (t / τ)).scomp t
      ((hasDerivAt_id' t).div_const τ)
    have h : ((1 / τ : ℝ) : ℂ) * (-Complex.I * (τ : ℂ)) = -Complex.I := by
      push_cast
      have hn : (τ : ℂ) ≠ 0 := by exact_mod_cast hτ.ne'
      field_simp
    rw [← Complex.coe_smul, smul_smul, h] at hd
    exact hd
  rw [trajectory, div_self hτ.ne']

/-- Every solution to the unscaled physical initial-value problem agrees
with the trajectory used for the elapsed-time guarantee. -/
theorem trajectory_unique (hτ : 0 < τ) {ψ : ℝ → E}
    (hψ : ∀ t, HasDerivAt ψ ((-Complex.I) • A.schedule τ t (ψ t)) t) (t : ℝ) :
    ψ t = A.trajectory τ (ψ 0) t := by
  let φ (s : ℝ) := ψ (s * τ)
  have hd (s : ℝ) : HasDerivAt φ ((-Complex.I * (τ : ℂ)) • A.H s (φ s)) s := by
    have hs := (hψ (s * τ)).scomp s ((hasDerivAt_id' s).mul_const τ)
    rw [one_mul, ← Complex.coe_smul, smul_smul, mul_comm (τ : ℂ), schedule,
      mul_div_cancel_right₀ s hτ.ne'] at hs
    exact hs
  have he := determined A.smooth.continuous (fun s => (A.isolated s).hermitian) hd (t / τ)
  unfold φ at he
  rw [div_mul_cancel₀ _ hτ.ne', zero_mul] at he
  exact he

end Qatlib.Papers.SwitchAdiab12.MainResults.Spectral.Branch
