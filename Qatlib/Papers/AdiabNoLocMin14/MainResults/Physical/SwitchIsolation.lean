/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical.SwitchScale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Ground isolation in normalized units throughout the bump interpolation

Adiabatic optimization without local minima, after Jarret and Jordan,
arXiv:1405.7552v2.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical

open Matrix Filter Set Qatlib.Papers.AdiabNoLocMin14.MainResults
open Qatlib.Papers.UnstrRandom10.MainResults Qatlib.Papers.UnstrRandom10.MainResults.Physical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {W u v w f g ψ : V → ℝ} {a b c d E F s t : ℝ} {x y z : V}


namespace Runtime

open Qatlib.Papers.SwitchAdiab12.MainResults Spectral
open Qatlib.Papers.AdiabVsAnn02.MainResults.LinearEvolution
open scoped Matrix.Norms.L2Operator
variable {T ε g M : ℝ}

namespace Smooth

open Qatlib.Papers.SwitchAdiab12.MainResults.Interpolation

open Qatlib.Papers.AdiabVsAnn02.MainResults (lowTwoGapD lowTwoGap)

/-- Self-adjointness of the normalized driver. -/
theorem start_self (G : SimpleGraph V) [DecidableRel G.Adj] (M : ℝ) :
    IsSelfAdjoint (start G M) :=
  by rw [start,← lift_scale]; exact lift_self (hermitian_scale (kinetic_real G) _)

/-- Self-adjointness of the normalized problem term. -/
theorem finish_self (W : V → ℝ) (M : ℝ) : IsSelfAdjoint (finish W M) :=
  by rw [finish,← lift_scale]; exact lift_self (hermitian_scale (diagonal_real _) _)

/-- The normalized driver still annihilates the uniform input. -/
theorem starts_uniform [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] (hm : 0 < M) :
    start G M (uniform V) = groundEnergy (start G M) • uniform V := by
  rw [start,bottom_scale (kinetic_real G) (inv_pos.mpr hm).le,driver_ground,
    _root_.smul_apply,uniform_kernel,smul_zero,mul_zero,zero_smul]

variable [Nontrivial V]

/-- A common normalized gap isolates the same full eigenspace, with no differentiability
assumption on the eigenvectors. -/
theorem scaled (hm : 0 < M) (hg : 0 < g) (hs : g ≤ pathGap G W s) :
    Isolated (M⁻¹ • operator G W s) (groundEnergy (M⁻¹ • operator G W s)) (g/M) := by
  have hu := hermitian_scale (path_real G W s) M⁻¹
  have hn : 2 ≤ Fintype.card V := Fintype.one_lt_card
  rw [operator,← lift_scale]
  apply isolate hu hn (div_pos hg hm)
  have he : lowTwoGapD _ hu = second hu-low hu := by
    rw [lowTwoGapD,dite_eq_left hn,lowTwoGap,second,low]
    simp only [Matrix.IsHermitian.eigenvalues,nextIndex,bottomIndex,ordering,
      Equiv.symm_apply_apply]
  have hq := gap_affine hu (path_real G W s) (a := 0) (inv_pos.mpr hm).le (fun u => by
    simp only [qform,smul_mulVec,dotProduct_smul,smul_eq_mul,zero_mul,add_zero])
  rw [he,hq,div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left hs (inv_pos.mpr hm).le

/-- The spectral input for the switching theorem follows by evaluating the ordered
gap exactly at the value of (84), after normalizing energies. -/
theorem excited (hm : 0 < M) (hg : 0 < g) (h : ∀ r ∈ Icc (0:ℝ) 1, g ≤ pathGap G W r)
    (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1)
    (a : ℝ) (ha : a ∈ _root_.spectrum ℝ (switch G W M s))
    (hne : a ≠ groundEnergy (switch G W M s)) :
    groundEnergy (switch G W M s)+g/M ≤ a := by
  have hi : Isolated (switch G W M s) (groundEnergy (switch G W M s)) (g/M) := by
    rw [switch_eq]
    exact scaled hm hg (h _ (interval hs))
  have hn := (ground_isLeast hi.hermitian).2 ha
  have ht := hi.separated _ ha hne
  rw [abs_of_nonneg (sub_nonneg.mpr hn)] at ht
  linarith

end Smooth

end Runtime

end Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical
