/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.WongMultimark16.Search.Physical.TwoStage
public import Qatlib.Papers.WongMultimark16.Search.Physical.Readout
public import Qatlib.Papers.Connectivity14.MainResults.Physical.SimplexConservation
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A short final pulse cannot recover a missed first transfer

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

/-- Residual of the physical initial state at any rate. -/
theorem start_shift (F : Finset (Vertex m)) (γ : ℝ) :
    shifted F γ (start m) = -op (oracle F) (start m) := by
  rw [shifted_act,unmarked]
  module

/-- Initial marked amplitude of a sparse configuration. -/
theorem Layout.start_projection (h : Layout R F k) (hm : 0 < m) :
    ‖op (oracle F) (start m)‖ ≤ (ρ m)^2*(1 + Real.sqrt ((R.card:ℝ)*k)) := by
  have hi := (contract F _).trans (flat_error hm)
  rw [map_sub] at hi
  refine (norm_le_norm_sub_add _ (op (oracle F) (flat m))).trans
    ((add_le_add hi le_rfl).trans_eq ?_)
  have he : op (oracle F) (whole m) = indicator F := included (Finset.subset_univ _)
  rw [← scaled_whole,map_smul,he,rho2_norm,h.size.1,mul_add,mul_one]

/-- Cost of final processing on the still uniform input. -/
def startLoss (m p k : ℕ) := (Real.pi/2 * ρ k * ρ m + (ρ m)^2) *
  (1 + Real.sqrt ((p:ℝ)*k))

/-- The projection of the uniform component after the second pulse is
small even when its physical jumping rate is unrestricted. -/
theorem Layout.after_start (h : Layout R F k) (hm : 0 < m) (γ : ℝ) :
    ‖afterWalk F (generator F γ) (lastTime m k) (start m)‖ ≤ startLoss m R.card k := by
  have he := start_shift F γ
  rw [shifted_eq] at he
  have hi := h.start_projection hm
  have ht : 0 ≤ lastTime m k := by unfold lastTime ρ; positivity
  have hd := after_eigen F (generator_hermitian F γ) ht
    ((congrArg norm he).le.trans ((norm_neg _).le.trans hi))
  refine hd.trans ((add_le_add le_rfl hi).trans_eq ?_)
  unfold startLoss lastTime
  linear_combination Real.pi/2*ρ k*ρ m*(1+Real.sqrt ((R.card:ℝ)*k)) * sqrt_rho hm

/-- The projection bound vanishes at fixed active and marked counts. -/
theorem start_loss_limit (p k : ℕ) : Tendsto (fun m => startLoss m p k) atTop (𝓝 0) := by
  have h := ((rho_limit.const_mul (Real.pi/2*ρ k)).add (rho_limit.pow 2)).mul_const
    (1 + Real.sqrt ((p:ℝ)*k))
  simpa only [startLoss,mul_zero,show (0:ℝ)^2 = 0 by norm_num,zero_add,zero_mul] using h

end Qatlib.Papers.WongMultimark16.Search.Physical
