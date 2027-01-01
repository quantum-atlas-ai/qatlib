/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.FiniteLie.Heights
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exact calibration of the active-height prediction at any segment count
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.FiniteLie

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang Trajectory
open DomainFlow Coupled Symplectic Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology


namespace PolynomialGauge
open DomainFlow.Gauge Polynomial
open scoped ContDiff
open UniformSpace (Completion)

open SourceTermCount

/-- Positive scale producing an exact pre-rounding count. -/
def scale (r : ℕ) (y ε : ℝ) := (r:ℝ) / sourceSegmentReal 1 2 1 y 1 ε

/-- At a positive height and precision the specified row norm
is positive for each positive number of segments. -/
theorem scale_positive {r : ℕ} {y ε : ℝ} (hr : 0 < r) (hy : 0 < y) (he : 0 < ε) :
    0 < scale r y ε := by
  unfold scale sourceSegmentReal
  positivity

/-- The tuning is exact before taking the ceiling. -/
theorem calibrated (r : ℕ) {y ε : ℝ} (hy : 0 < y) (he : 0 < ε) :
    sourceSegmentReal 1 2 (scale r y ε) y 1 ε = (r:ℝ) := by
  have hp : 0 < sourceSegmentReal 1 2 1 y 1 ε := by
    unfold sourceSegmentReal
    positivity
  calc
    _ = scale r y ε * sourceSegmentReal 1 2 1 y 1 ε := by
      unfold sourceSegmentReal
      ring
    _ = _ := div_mul_cancel₀ _ hp.ne'

/-- The exact numerical values of (14) and the scale on the
right of (5) for two summands, first order index p = 1,
and time one. -/
def Counts (r : ℕ) (β y ε : ℝ) :=
  sourceSegmentReal 1 2 β y 1 ε = (r:ℝ) ∧
  sourceSegments 1 2 β y 1 ε = r ∧
  sourceNumTerms 1 2 β y 1 ε = 4*(r:ℝ) ∧
  eq5Bound 1 2 β y 1 ε = 4*(r:ℝ)/10

/-- No rounding slack enters these examples. -/
theorem counts {r : ℕ} {y ε : ℝ} (hr : 0 < r) (hy : 0 < y) (he : 0 < ε) :
    Counts r (scale r y ε) y ε := by
  have hc := calibrated r hy he
  have hm : sourceMacroCount 2 1 = 4 := by norm_num [sourceMacroCount]
  have hs : sourceSegments 1 2 (scale r y ε) y 1 ε = r := by
    rw [sourceSegments,hc,Nat.ceil_natCast]
  refine ⟨hc,hs,?_,?_⟩
  · rw [sourceNumTerms,hs,hm,mul_comm]
  have hh := sourceSegmentReal_mul_macro (p := 1) (y := y) (t := 1) (ε := ε)
    le_rfl (show (0:ℝ) < 2 by norm_num) (scale_positive hr hy he).le
  rw [hc,hm] at hh
  linarith

/-- Calibrating the true row maximum on a linearly independent
basis. Every basis direction has an invariant group, and the
height is calculated on the actual sum trajectory. -/
theorem realization {r d : ℕ} {ε : ℝ} (hd : 0 < d) (hr : 0 < r) (he : 0 < ε) :
    ∃ (γ : Index d → Index d → Index d → ℝ)
      (h : Presentation (summands (d+1)) (family d (rowMax γ)) γ),
      0 < rowMax γ ∧ LinearIndependent ℝ (family d (rowMax γ)) ∧
      (∀ i, ∃ g : Flow Packet, g.gen = family d (rowMax γ) i) ∧
      h.activeHeight input 1 = pairHeight d ∧
      Counts r (rowMax γ) (h.activeHeight input 1) ε := by
  have hy := derivative_pos.trans_le (height_lower hd)
  have hb := scale_positive hr hy he
  obtain ⟨γ,h,hb'⟩ := prescribed hd hb
  have hp : Presentation (summands (d+1)) (family d (rowMax γ)) γ := by rwa [hb']
  have hb₀ : 0 < rowMax γ := hb.trans_eq hb'.symm
  refine ⟨γ,hp,hb₀,independent hd hb₀,groups _ _,height_eq hp,?_⟩
  rw [height_eq hp,hb']
  exact counts hr hy he

end PolynomialGauge

end Qatlib.Papers.TrotterSuzuki15.MainResults.FiniteLie
