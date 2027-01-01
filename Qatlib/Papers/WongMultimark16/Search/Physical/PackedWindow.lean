/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.WongMultimark16.Search.Physical.PackedThreshold
public import Qatlib.Papers.WongMultimark16.Search.Physical.PackedRemainder
public import Qatlib.Papers.WongMultimark16.Search.Physical.RateOffsets
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Testing both centers of the packed precision claim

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

open Leading

/-- A direct reading of the paper's little-o condition around h. -/
def CloseRate (g h : ℕ → ℝ) :=
  Tendsto (fun m : ℕ => (m:ℝ)*Real.sqrt m*(g m-h m)) atTop (𝓝 0)

variable {g h : ℕ → ℝ}

/-- The printed condition is sufficient at either packed center. -/
theorem CloseRate.sufficient (hg : CloseRate g h) (hh : FullTuned h) : FullTuned g := by
  have he := Tendsto.add hh ((rho_limit.pow 2).mul hg)
  rw [mul_zero,zero_add] at he
  apply he.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with m hm
  rw [rho_sq]
  field_simp
  ring

/-- Uniform convergence of the second scaled coefficient makes the
two B.2 centers interchangeable at the printed precision. -/
theorem radical_close : CloseRate (fun m => packedRate (1/m)) (fun m => 1+3/m) := by
  have he := rho_limit.mul packed_limit
  rw [zero_mul] at he
  apply he.congr
  intro m
  rw [← size_rho]
  ring

/-- The same constant rate lies outside the little-o condition if
measured relative to a nonzero multiple of M^(-1). -/
theorem outside_packed (hh : Tendsto (fun m : ℕ => (m:ℝ)*(h m-1)) atTop (𝓝 3)) :
    ¬ CloseRate (fun _ => 1) h := by
  intro ht
  have he := (rho_limit.mul ht).neg
  rw [zero_mul,neg_zero] at he
  have hs : Tendsto (fun m : ℕ => (m:ℝ)*(h m-1)) atTop (𝓝 0) := by
    apply he.congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with m hm
    linear_combination (m:ℝ)*(h m-1)*sqrt_rho hm
  exact (show (3:ℝ) ≠ 0 by norm_num) (tendsto_nhds_unique hh hs)

/-- Unit success on the displayed family at γ=1 is outside both
printed little-o tests, including the test at the exact radical. -/
theorem sixB_precision :
    Tendsto (fun m => chance (figureSixB m) (walk (generator (figureSixB m) 1)
      (Real.pi/2 * Real.sqrt m) (start m))) atTop (𝓝 1) ∧
    ¬ CloseRate (fun _ => 1) (fun m => 1+3/m) ∧
    ¬ CloseRate (fun _ => 1) (fun m => packedRate (1/m)) := by
  refine ⟨(sixB_iff (g := fun _ => 1) tendsto_const_nhds).mpr full_one,
    printed_full_window_fails,outside_packed ?_⟩
  have he := (rho_limit.mul radical_close).add_const 3
  rw [zero_mul,zero_add] at he
  apply he.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with m hm
  rw [← mul_assoc (ρ m),mul_left_comm (ρ m) (m:ℝ),mul_comm (ρ m),sqrt_rho hm,mul_one]
  field_simp
  ring

end Qatlib.Papers.WongMultimark16.Search.Physical
