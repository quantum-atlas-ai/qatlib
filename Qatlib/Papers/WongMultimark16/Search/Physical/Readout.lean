/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.WongMultimark16.Search.Physical.TransferCeiling
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Probability bounds for a marked-event measurement after a pulse

We analyze the continuous-time search of [WongMultimark2016] in the full vertex space.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.WongMultimark16.Search.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
variable {V : Type} [Fintype V] [DecidableEq V] {F : Finset V} {x y u v : EuclideanSpace ℂ V}
variable {a b c d q E t γ δ ε : ℝ} {H : Matrix V V ℂ} {T : EuclideanSpace ℂ V →L[ℂ] EuclideanSpace ℂ V}

/-- For a unit input the probability is at most the projected norm. -/
theorem chance_norm (F : Finset V) (hx : ‖x‖ = 1) :
    chance F x ≤ ‖op (oracle F) x‖ := by
  rw [chance_eq,sq]
  exact mul_le_of_le_one_left (norm_nonneg _) ((contract F _).trans_eq hx)

/-- Read all accepted components after a second evolution. -/
def afterWalk (F : Finset V) (H : Matrix V V ℂ) (t : ℝ) :=
  (op (oracle F)).comp (walk H t)

/-- The postprocessing map is a contraction. -/
theorem after_contract (F : Finset V) (hh : H.IsHermitian) (t : ℝ) (x : EuclideanSpace ℂ V) :
    ‖afterWalk F H t x‖ ≤ ‖x‖ :=
  (contract F _).trans_eq (walk_norm hh t x)

/-- An approximate eigenstate starts and finishes with at most the initial
marked amplitude plus the time-integrated residual. -/
theorem after_eigen (F : Finset V) (hh : H.IsHermitian) (ht : 0 ≤ t)
    (he : ‖op H x - (E:ℂ) • x‖ ≤ ε) :
    ‖afterWalk F H t x‖ ≤ t*ε + ‖op (oracle F) x‖ := by
  rw [afterWalk,ContinuousLinearMap.comp_apply]
  exact observed_bound (T := op (oracle F)) (x := walk H t x) (y := x) (E := E)
    (t := t) (contract F) (approximate hh ht he)

/-- No preprocessing error is needed if the two model states are exact. -/
theorem Detuned.chance_le_share (h : Detuned H E c q ε x y) (hh : H.IsHermitian)
    (ht : 0 ≤ t) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hs : ‖op (oracle F) x‖ ≤ d) :
    chance F (walk H t x) ≤ share q + (2*d + 3*t*ε) := by
  refine (chance_norm _ ((walk_norm hh t x).trans hx)).trans ?_
  have he := h.ceiling hh ht (contract F)
  have hv := mul_le_of_le_one_right (share_pos q).le ((contract F y).trans_eq hy)
  linarith only [he,hv,hs]

end Qatlib.Papers.WongMultimark16.Search.Physical
