/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.WongMultimark16.Search.Physical.MeanGap
public import Qatlib.Papers.WongMultimark16.Search.Physical.MissedPulse
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Controlling the sum over the fully marked row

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

/-- The norm of the all-ones vector is at most twice M. -/
theorem whole_bound (hm : 0 < m) : ‖whole m‖ ≤ 2*(m:ℝ) := by
  have ht := scaled_whole_bound hm
  rw [rho_sq,one_div,inv_mul_le_iff₀ (by positivity : (0:ℝ) < m)] at ht
  linarith

/-- Cauchy bound on the linear functional used to select the search mode. -/
theorem sum_bound (hm : 0 < m) (x : Vec m) : ‖amplitudeSum m x‖ ≤ 2*(m:ℝ)*‖x‖ :=
  (norm_inner_le_norm (𝕜 := ℂ) (whole m) x).trans
    (mul_le_mul_of_nonneg_right (whole_bound hm) (norm_nonneg _))

/-- The total amplitude of the free generator is exactly its constant-mode energy. -/
theorem sum_adj (x : Vec m) :
    amplitudeSum m (op (adjacency m) x) = (m:ℂ)*amplitudeSum m x := by
  have ha : (adjacency m).IsHermitian :=
    ((blocks_hermitian m).sub Matrix.isHermitian_one).add (matching_hermitian m)
  change ⟪whole m,op (adjacency m) x⟫_ℂ = (m:ℂ)*⟪whole m,x⟫_ℂ
  rw [← test_hermitian ha,act_whole,inner_smul_left]
  simp

/-- Only the marked part survives summation of the shifted generator. -/
theorem sum_shift (F : Finset (Vertex m)) (γ : ℝ) (x : Vec m) :
    amplitudeSum m (shifted F γ x) = -amplitudeSum m (op (oracle F) x) := by
  rw [shifted_act,map_sub,map_sub,map_smul,map_smul,sum_adj,smul_eq_mul,smul_eq_mul]
  ring

/-- Split the extra vertex off the complete-row oracle. -/
theorem unpack (hv : v.1 ≠ i) (x : Vec m) :
    op (oracle (packed i v)) x = op (oracle (rows {i})) x + x v • ket v := by
  ext1 u
  by_cases he : u = v
  · subst u
    simp [oracle_at,ket_at,packed,in_rows,hv]
  simp [oracle_at,ket_at,packed,he]

/-- The marked sum is a row total and a single amplitude. -/
theorem sum_packed (hv : v.1 ≠ i) (x : Vec m) :
    amplitudeSum m (op (oracle (packed i v)) x) = Simplex.row x.ofLp i + x v := by
  rw [unpack hv,map_add,map_smul,sum_coords,sum_coords,Fintype.sum_sigma]
  simp [Simplex.row,oracle_at,in_rows,ket_at]

/-- A state with sum zero in a narrow physical band cannot have a large
coherent amplitude on the whole marked clique. -/
theorem row_amplitude (hm : 0 < m) (hv : v.1 ≠ i) (hz : amplitudeSum m x = 0)
    (he : ‖shifted (packed i v) γ x - (a:ℂ) • x‖ ≤ ε*‖x‖) :
    ‖Simplex.row x.ofLp i‖ ≤ (2*m*ε+1)*‖x‖ := by
  have hs := (sum_bound hm _).trans (mul_le_mul_of_nonneg_left he (by positivity))
  rw [map_sub,map_smul,hz,smul_zero,sub_zero,sum_shift,sum_packed hv,norm_neg] at hs
  have ht := norm_sub_le (Simplex.row x.ofLp i + x v) (x v)
  rw [add_sub_cancel_right] at ht
  linarith [PiLp.norm_apply_le x v]

end Qatlib.Papers.WongMultimark16.Search.Physical
