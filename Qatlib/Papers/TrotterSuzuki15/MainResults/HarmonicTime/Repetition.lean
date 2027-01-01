/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.BoundaryData.LiteralRepetition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The valid trajectory and operator-norm versions of the repetition argument
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.HarmonicTime

open Filter Set
open scoped Topology ContDiff
variable {d n : ℕ} {R x y : ℝ}
open DomainFlow DomainFlow.Gauge MeasureTheory
open Coupled.Schrodinger
open Anharmonic Anharmonic.EvenPower
variable {U : ℝ → Gate (Hilbert 1)} {z : ℕ → Hilbert 1}
open Symplectic SourceTermCount
variable {k m : ℕ} {C t ε : ℝ}
open EvenCore
variable {q : ℕ} {z : Hilbert 1}
open BoundaryData BoundaryData.Obstruction
variable {r : ℕ} {η c : ℝ}

namespace Repetition

/-- Uniform control at the exact mesh inputs suffices for repetition.
The factor r is charged to the error at each of those inputs. -/
theorem shifted (hu : Solves (generators q).sum U) (hr : 0 < r)
    (h : ∀ j : ℕ, j < r → (r:ℝ)*localError q k U (t/r) (U (j*(t/r)) z) ≤ ε) :
    ‖U t z - product (word q k r t) z‖ ≤ ε := by
  have hp : 0 < (r:ℝ) := by exact_mod_cast hr
  by_contra! hbad
  obtain ⟨j,hj,he⟩ := missed_input (k := k) (z := z) (t := t) (C := ε/r)
    hu hr ((mul_div_cancel₀ ε hp.ne').le.trans_lt hbad)
  exact he.not_ge ((le_div_iff₀' hp).mpr (h j hj))

/-- The genuine operator norm of the deviation W†U−I on L².
Both factors here act on the entire Hilbert space. -/
def deviation (q k : ℕ) (U : ℝ → Gate (Hilbert 1)) (h : ℝ) :=
  let W := product (word q k 1 h)
  ‖((U h).trans W.symm).toContinuousLinearEquiv.toContinuousLinearMap -
    ContinuousLinearMap.id ℂ (Hilbert 1)‖

/-- The operator norm controls every unit input. -/
theorem dominates (q k : ℕ) (U : ℝ → Gate (Hilbert 1)) (h : ℝ) (hz : ‖z‖ ≤ 1) :
    localError q k U h z ≤ deviation q k U h := by
  let W := product (word q k 1 h)
  let F := ((U h).trans W.symm).toContinuousLinearEquiv.toContinuousLinearMap -
    ContinuousLinearMap.id ℂ (Hilbert 1)
  rw [inverse_error]
  exact (F.le_opNorm z).trans (mul_le_of_le_one_right (norm_nonneg _) hz)

/-- A local operator-norm budget suffices, simultaneously on the
entire unit ball. -/
theorem operator_bound (hu : Solves (generators q).sum U) (hr : 0 < r)
    (h : (r:ℝ)*deviation q k U (t/r) ≤ ε) (hz : ‖z‖ ≤ 1) :
    ‖U t z - product (word q k r t) z‖ ≤ ε := by
  refine shifted hu hr (fun j _ => le_trans ?_ h)
  exact mul_le_mul_of_nonneg_left (dominates q k U _ (z := U (j*(t/r)) z)
    (by rwa [LinearIsometryEquiv.norm_map])) (Nat.cast_nonneg _)

/-- In a failing odd instance a noninitial exact input breaks
even the full local budget ε/r, and so does the operator norm. -/
theorem separates (hu : Solves (generators q).sum U) (hz : ‖z‖ ≤ 1)
    (he : ε < η) (h : Instance q k n r c t ε η U z) :
    (r:ℝ)*localError q k U (t/r) z ≤ ε ∧
    (∃ j : ℕ, 0 < j ∧ j < r ∧ ε < (r:ℝ)*localError q k U (t/r) (U (j*(t/r)) z)) ∧
    ε < (r:ℝ)*deviation q k U (t/r) := by
  obtain ⟨hr,_,ha,hb,_⟩ := h
  have hi := ha.2.2.2
  have hx := he.trans hb
  refine ⟨hi,?_,lt_of_not_ge (fun h => hx.not_ge (operator_bound hu hr h hz))⟩
  by_contra! hn
  refine hx.not_ge (shifted hu hr (fun j hj => ?_))
  by_cases h : j = 0
  · rw [h,Nat.cast_zero,zero_mul,hu.1]
    exact hi
  exact hn j (Nat.pos_of_ne_zero h) hj

end Repetition

end Qatlib.Papers.TrotterSuzuki15.MainResults.HarmonicTime
