/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.FiniteLie.Discrepancy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Failure of the uniform active-height complexity estimate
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

/-- No data-independent big-O constant works in (5) with
active height. For every cutoff R the displayed scale, segment
count and ratio yt/ε can all exceed R, with arbitrarily small
positive precision. The order, time and number of summands stay
fixed. Even one extra block of slack does not suffice. -/
theorem uniform_failure (C R : ℝ) (hR : 0 < R) :
    ∃ (r d : ℕ) (δ : ℝ), R < (r:ℝ) ∧ 0 < d ∧ 0 < δ ∧
      ∀ ε : ℝ, 0 < ε → ε < δ →
      ∃ (γ : Index d → Index d → Index d → ℝ)
        (h : Presentation (summands (d+1)) (family d (rowMax γ)) γ),
        LinearIndependent ℝ (family d (rowMax γ)) ∧
        (∀ i, ∃ g : Flow Packet, g.gen = family d (rowMax γ) i) ∧
        0 < rowMax γ ∧ ε ≤ h.activeHeight input 1 ∧
        R < h.activeHeight input 1 / ε ∧
        Counts r (rowMax γ) (h.activeHeight input 1) ε ∧
        R < eq5Bound 1 2 (rowMax γ) (h.activeHeight input 1) 1 ε ∧
        ∀ w : List (Gate (Completion Packet)),
          Approximates (summands (d+1)) (input : Completion Packet) 1 ε w →
            C * eq5Bound 1 2 (rowMax γ) (h.activeHeight input 1) 1 ε + 4 < (w.length:ℝ) := by
  obtain ⟨r,hr⟩ := exists_nat_gt (10*R)
  have hr₀ : 0 < r := by exact_mod_cast (show (0:ℝ) < r by linarith)
  let n := ⌈C * (4*(r:ℝ)/10) + 4⌉₊
  let d := 2*n+1
  have hd : 0 < d := by unfold d; omega
  obtain ⟨δ,hδ,hl⟩ := discrepancy (d := d) n (Nat.lt_succ_self _)
  have hy := derivative_pos.trans_le (height_lower hd)
  refine ⟨r,d,min δ (pairHeight d/R),by linarith,hd,lt_min hδ (div_pos hy hR),
    fun ε he hε => ?_⟩
  obtain ⟨γ,h,hi,hg,hb,hε',hc,hn,_⟩ := hl r hr₀ ε he (lt_min_iff.mp hε).1
  refine ⟨γ,h,hi,hg,hb,hε',?_,hc,?_,fun w hw => ?_⟩
  · rw [height_eq h,lt_div_iff₀ he,mul_comm]
    exact (lt_div_iff₀ hR).mp (lt_min_iff.mp hε).2
  · rw [hc.2.2.2]
    linarith
  rw [hc.2.2.2]
  have hh : n < w.length := lt_of_not_ge fun h' => hn ⟨w,h',hw⟩
  exact lt_of_le_of_lt (Nat.le_ceil _) (show (n:ℝ) < w.length by exact_mod_cast hh)

end PolynomialGauge

end Qatlib.Papers.TrotterSuzuki15.MainResults.FiniteLie
