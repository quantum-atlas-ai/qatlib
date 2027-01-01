/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Endpoint.Offset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

@[expose] public section

/-!
# Uniform control at all weights outside the tied pair
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Endpoint

open Qatlib.Papers.AdiabVsAnn02.MainResults Coherent LinearEvolution Tunneling
open Qatlib.Papers.SwitchAdiab12.MainResults Spectral
open Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow Trap
open Finset Real Set Matrix
open scoped Matrix.Norms.L2Operator
variable {n w : ℕ} {s δ : ℝ}

variable {u f : Sector n}

/-- The affine displacement from the final diagonal is exact. -/
theorem affine_end (n : ℕ) (s : ℝ) :
    aux n s = lift (rightCost n)-(1-s) • velocity n := by
  rw [aux_eq]
  unfold velocity
  module

/-- An equation for the unperturbed diagonal shift. -/
theorem cost_eq (he : aux n s u = groundEnergy (aux n s) • u+f) :
    lift (rightCost n) u-baseCost n • u =
      f+((groundEnergy (aux n s)-baseCost n) • u+(1-s) • velocity n u) := by
  conv_lhs at he => rw [affine_end,_root_.sub_apply,_root_.smul_apply]
  rw [sub_eq_iff_eq_add.mp he]
  module

/-- Substituting a ground vector makes the forcing term vanish.
For a reduced-resolvent vector the forcing term stays bounded. -/
theorem cost_control (hn : 10000 ≤ n) (hs : s ∈ Ico (0:ℝ) 1)
    (he : aux n s u = groundEnergy (aux n s) • u+f) :
    ‖lift (rightCost n) u-baseCost n • u‖ ≤ ‖f‖+8*(n:ℝ)^3*(1-s)*‖u‖ := by
  have ht := sub_nonneg.mpr hs.2.le
  rw [cost_eq he]
  refine (norm_add_le _ _).trans (add_le_add le_rfl ((norm_add_le _ _).trans ?_))
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg ht]
  have hv := ((velocity n).le_opNorm u).trans
    (mul_le_mul_of_nonneg_right (velocity_bound (by omega : 4 ≤ n)) (norm_nonneg u))
  linarith only [mul_le_mul_of_nonneg_right (drift hn hs) (norm_nonneg u),
    mul_le_mul_of_nonneg_left hv ht]

/-- Every component away from the pair is bounded by the diagonal residual. -/
theorem off_control (hn : 10000 ≤ n) (hs : s ∈ Ico (0:ℝ) 1)
    (he : aux n s u = groundEnergy (aux n s) • u+f)
    (i : Fin (n+1)) (hi : ¬paired n i.val) :
    ‖u i‖ ≤ ‖f‖+8*(n:ℝ)^3*(1-s)*‖u‖ := by
  have hb := site_split hn (by omega : i.val ≤ n) hi
  have hd : (1:ℝ) ≤ site n i.val-baseCost n := by linarith only [hb]
  have ha := (PiLp.norm_apply_le (lift (rightCost n) u-baseCost n • u) i).trans
    (cost_control hn hs he)
  have hz : (lift (rightCost n) u-baseCost n • u) i =
      (site n i.val-baseCost n) • u i := by
    rw [PiLp.sub_apply,PiLp.smul_apply,sub_smul,rightCost,Trap.diagonal_apply,site]
    rw [← Complex.coe_smul (cost13 3 n i.val+penalty n i.val) (u i),smul_eq_mul]
  rw [hz,norm_smul,Real.norm_eq_abs,abs_of_nonneg (zero_le_one.trans hd)] at ha
  exact (le_mul_of_one_le_left (norm_nonneg _) hd).trans ha

/-- Ground-vector specialization with no normalization constraint. -/
theorem off_ground (hn : 10000 ≤ n) (hs : s ∈ Ico (0:ℝ) 1)
    (he : aux n s u = groundEnergy (aux n s) • u)
    (i : Fin (n+1)) (hi : ¬paired n i.val) :
    ‖u i‖ ≤ 8*(n:ℝ)^3*(1-s)*‖u‖ := by
  have hx : aux n s u = groundEnergy (aux n s) • u+0 := by rw [he,add_zero]
  simpa only [norm_zero,zero_add] using off_control hn hs hx i hi

end Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Endpoint
