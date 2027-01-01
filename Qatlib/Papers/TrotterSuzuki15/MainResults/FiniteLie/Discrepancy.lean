/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.FiniteLie.Calibration
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A strict discrepancy between active and closing-family counts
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

variable {d n r : ℕ} {γ : Index d → Index d → Index d → ℝ}

/-- The same presentation with the full height must charge
strictly more than n pulses whenever the short-word gap holds. -/
theorem full_count (h : Presentation (summands (d+1)) (family d (rowMax γ)) γ)
    (hb : 0 < rowMax γ) {ε : ℝ} (he : 0 < ε) (hy : ε ≤ h.activeHeight input 1)
    (hl : ¬ ∃ w : List (Gate (Completion Packet)), w.length ≤ n ∧
      Approximates (summands (d+1)) (input : Completion Packet) 1 ε w) :
    (n:ℝ) < sourceNumTerms 1 2 (rowMax γ) (h.fullHeight input 1) 1 ε := by
  have hL : 0 < (summands (d+1)).length := by simp [summands]
  have hr : ε ≤ h.fullHeight input 1 * 1 := by
    simpa using hy.trans (h.height_le hL input zero_le_one)
  obtain ⟨_,hw,_,ha⟩ := h.ceiling hL input hb zero_le_one he hr 0
  have hn := lt_of_not_ge fun hw' => hl ⟨_,hw',ha⟩
  rw [hw] at hn
  norm_num [summands] at hn
  unfold sourceNumTerms sourceMacroCount
  norm_num
  exact_mod_cast hn

/-- A counterexample for any desired number r of segments and
any lower bound n on the required number of pulses. Both heights
and both predicted counts use the very same presentation. -/
theorem discrepancy (n : ℕ) (hd : 2*n < d) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ r : ℕ, 0 < r → ∀ ε : ℝ, 0 < ε → ε < δ →
      ∃ (γ : Index d → Index d → Index d → ℝ)
        (h : Presentation (summands (d+1)) (family d (rowMax γ)) γ),
        LinearIndependent ℝ (family d (rowMax γ)) ∧
        (∀ i, ∃ g : Flow Packet, g.gen = family d (rowMax γ) i) ∧
        0 < rowMax γ ∧ ε ≤ h.activeHeight input 1 ∧
        Counts r (rowMax γ) (h.activeHeight input 1) ε ∧
        (¬ ∃ w : List (Gate (Completion Packet)), w.length ≤ n ∧
            Approximates (summands (d+1)) (input : Completion Packet) 1 ε w) ∧
        (n:ℝ) < sourceNumTerms 1 2 (rowMax γ) (h.fullHeight input 1) 1 ε := by
  have hd₀ : 0 < d := by omega
  obtain ⟨δ,hδ,hl⟩ := no_short_word n (d+1) (by omega)
  refine ⟨min δ (pairHeight d),lt_min hδ (derivative_pos.trans_le (height_lower hd₀)),
    fun r hr ε he hε => ?_⟩
  obtain ⟨γ,h,hb,hi,hg,hh,hc⟩ := realization hd₀ hr he
  have hy := (lt_min_iff.mp hε).2.le.trans_eq hh.symm
  have hn := hl ε (lt_min_iff.mp hε).1
  exact ⟨γ,h,hi,hg,hb,hy,hc,hn,full_count h hb he hy hn⟩

end PolynomialGauge

end Qatlib.Papers.TrotterSuzuki15.MainResults.FiniteLie
