/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow.TrapDecay
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# An exact affine spectral description on a physical prefix
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow.Trap

open Qatlib.Papers.AdiabVsAnn02.MainResults Coherent LinearEvolution Tunneling
open Qatlib.Papers.SwitchAdiab12.MainResults Spectral
open Finset Real Set Matrix
open scoped Matrix.Norms.L2Operator
variable {n : ℕ} {s δ : ℝ}


/-- The rescaled unit interval parametrizes the original prefix
and leaves an endpoint distance of at least δ. -/
theorem prefix_time (hδ : δ ∈ Ioo (0:ℝ) 1) (hs : s ∈ Icc (0:ℝ) 1) :
    (1-δ)*s ∈ Icc (0:ℝ) (1-δ) :=
  ⟨mul_nonneg (sub_nonneg.mpr hδ.2.le) hs.1,
    mul_le_of_le_one_right (sub_nonneg.mpr hδ.2.le) hs.2⟩

/-- Every rescaled prefix time is a physical interpolation parameter. -/
theorem prefix_mem (hδ : δ ∈ Ioo (0:ℝ) 1) (hs : s ∈ Icc (0:ℝ) 1) :
    (1-δ)*s ∈ Icc (0:ℝ) 1 :=
  ⟨(prefix_time hδ hs).1,(prefix_time hδ hs).2.trans (sub_le_self _ hδ.1.le)⟩

/-- Real affine parametrization in the complex Hilbert space. -/
theorem aux_eq (n : ℕ) (s : ℝ) :
    aux n s = lift (spinH0 n)+s • velocity n := by
  rw [aux,well,lift_add,lift_scale,lift_scale,velocity]
  module

/-- Spectral data on the prefix, with the gap proved from the
finite comparison, for the reparametrized auxiliary path. -/
def early (hr : Ready n δ) (hδ : δ ∈ Ioo (0:ℝ) 1) : Data (Sector n) where
  A := lift (spinH0 n)
  B := (1-δ) • velocity n
  g := δ/32*(n:ℝ)^2
  self := by
    intro t
    rw [smul_smul,mul_comm t,← aux_eq]
    exact lift_self (well_self _ _)
  isolated := by
    intro t ht
    rw [smul_smul,mul_comm t,← aux_eq]
    have hn := hr.1
    have hd := hδ.1
    have h : 0 < n := by omega
    exact isolate (well_self n _) (by rw [Fintype.card_fin];omega)
      (by positivity) (well_gap hd hr (prefix_time hδ ht))

/-- The auxiliary evolution agrees with the affine operator on
the exact rescaled parameter. -/
theorem early_eq (hr : Ready n δ) (hδ : δ ∈ Ioo (0:ℝ) 1) (s : ℝ) :
    (early hr hδ).H s = aux n ((1-δ)*s) := by
  rw [Data.H,early,aux_eq]
  dsimp only
  rw [smul_smul,mul_comm s]

/-- The initial projection fixes the uniform superposition in
normalized layer coordinates. -/
theorem early_start (hr : Ready n δ) (hδ : δ ∈ Ioo (0:ℝ) 1) :
    (early hr hδ).P 0 (QuantumSpike.initial n) = QuantumSpike.initial n := by
  have hn := hr.1
  have hd : 0 < (Nat.choose (n-1) 2:ℝ) := by exact_mod_cast Nat.choose_pos (by omega : 2 ≤ n-1)
  have he : (early hr hδ).H 0 = lift ((Nat.choose (n-1) 2:ℝ) • unitDriver n) := by
    rw [early_eq]
    simp [aux,well,spinH0]
  have hi := (early hr hδ).isolated 0 (left_mem_Icc.mpr zero_le_one)
  apply (hi.fixes_iff _).mpr
  change (early hr hδ).H 0 _ = groundEnergy ((early hr hδ).H 0) • _
  rw [he,QuantumSpike.driver_zero _ hd,lift_scale,_root_.smul_apply,QuantumSpike.initial_zero,
    smul_zero,zero_smul]

/-- Prefix velocity in the original energy units. -/
theorem early_velocity (hr : Ready n δ) (hδ : δ ∈ Ioo (0:ℝ) 1) :
    ‖(early hr hδ).B‖ ≤ 7*(n:ℝ)^3 := by
  have := hr.1
  change ‖(1-δ) • velocity n‖ ≤ _
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (sub_pos.mpr hδ.2)]
  exact (mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ hδ.1.le)).trans
    (velocity_bound (by omega))

/-- On the chosen asymptotic size range the inverse estimates
also hold with the coarse bound one. -/
theorem early_gap (hr : Ready n δ) (hδ : δ ∈ Ioo (0:ℝ) 1) :
    1 ≤ (early hr hδ).g := by
  change 1 ≤ δ/32*(n:ℝ)^2
  have ht : (10000:ℝ) ≤ n := by exact_mod_cast hr.1
  have h : δ ≤ (n:ℝ) := by linarith [hδ.2]
  linarith only [hr.2.1,mul_le_mul_of_nonneg_left h
    (show 0 ≤ (n:ℝ)*δ from mul_nonneg (Nat.cast_nonneg _) hδ.1.le)]

end Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow.Trap
