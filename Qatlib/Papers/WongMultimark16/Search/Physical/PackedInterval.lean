/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.WongMultimark16.Search.Physical.PackedRemainder
public import Qatlib.Papers.WongMultimark16.Search.Physical.PackedEigenstate
public import Qatlib.Papers.WongMultimark16.Search.Physical.EnergyCenters
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Full-graph eigenvectors between the two packed prescriptions

We analyze the continuous-time search of [WongMultimark2016] in the full vertex space.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.WongMultimark16.Search.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
open Qatlib.Papers.Connectivity14.MainResults.Physical.Simplex
variable {m p k : ℕ} {R : Finset (Label m)} {F : Finset (Vertex m)}
variable {a b c t γ δ ε β : ℝ} {i : Label m} {v : Vertex m} {x y : Vec m}

/-- The residual on the entire interval is bounded by the upper endpoint. -/
theorem interval_residual (hm : 0 < m) (hl : 1 ≤ γ) (hu : γ ≤ 1+3/m) :
    fullResidual m γ ≤ 16*(ρ m)^2 := by
  refine le_trans ?_ (packed_residual hm)
  rw [fullResidual,fullResidual,abs_of_nonneg (sub_nonneg.mpr hl),
    abs_of_nonneg (sub_nonneg.mpr (hl.trans hu)),abs_of_nonneg (by linarith : 0 ≤ γ),
    abs_of_nonneg (by linarith : (0:ℝ) ≤ 1+3/m)]
  gcongr

/-- Actual full-graph directions hold uniformly between rates 1 and
1+3/M, with the varying common center −Mγ. -/
theorem interval_directions (hm : 0 < m) (hv : v.1 ≠ i) (hg : 1 ≤ γ) (hu : γ ≤ 1+3/m)
    (hb : 0 < b) (hc : b ≤ 1/8) (ht : 64*ρ m ≤ b^2) :
    Directions (generator (packed i v) γ) (-(m*γ)) (ρ m)
      (b*ρ m) b (flat m) (fullMode i) := by
  have hr : ρ m ≤ 1/16 := by nlinarith
  have hρ := rho_pos hm
  have hl := packed_detected hm hr hv hg
    (show |-ρ m| ≤ ρ m by rw [abs_neg,abs_of_pos hρ]) hb hc
  rw [← sub_eq_add_neg] at hl
  have hh : ‖op (oracle (packed i v)) (club i)‖ = 1 := by
    rw [packed_club,club_norm hm]
  have hs := pair_size (contract _) hh (flat_error hm) (full_target hm i).le
    (full_input hm hv) (by nlinarith)
  have hi := full_first_bound hm hv γ
  have ho := full_return_bound hm i v γ
  rw [shifted_eq] at hi ho
  have ha : 4*fullResidual m γ ≤ b*ρ m*b := by
    nlinarith [interval_residual hm hg hu,mul_le_mul_of_nonneg_right ht hρ.le]
  exact detect_pair hl (packed_detected hm hr hv hg (abs_of_pos hρ).le hb hc)
    (fun _ _ => Submodule.mem_top) Submodule.mem_top hs (mul_pos hb hρ)
    (by nlinarith) hi ho ha (by linarith)

/-- Including the radical instead of the table changes the energy
center by at most 5/M. -/
theorem radical_center (hm : 0 < m) :
    |-(m*Leading.packedRate (1/m))-(-(m:ℝ)-3)| ≤ 5*(ρ m)^2 := by
  have hs := Leading.packed_bounds (by positivity : 0 < (1:ℝ)/m)
  have he : -(m*Leading.packedRate (1/m))-(-(m:ℝ)-3) =
      m*(1+3*(1/(m:ℝ))-Leading.packedRate (1/m)) := by
    field_simp
    ring
  rw [he,abs_of_nonneg (mul_nonneg (by positivity) hs.2.1),rho_sq]
  apply le_trans (mul_le_mul_of_nonneg_left hs.2.2 (by positivity : 0 ≤ (m:ℝ)))
  apply le_of_eq
  field_simp

end Qatlib.Papers.WongMultimark16.Search.Physical
