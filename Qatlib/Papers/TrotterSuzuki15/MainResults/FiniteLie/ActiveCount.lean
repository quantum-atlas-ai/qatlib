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
# Failure of the prescribed segment count with the active height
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

/-- On any finite presentation the absence of a word with the
claimed length also rules out the hypothesis of (4) at that r. -/
theorem exceeds_budget {d r : ℕ} {ε : ℝ} {γ : Index d → Index d → Index d → ℝ}
    (h : Presentation (summands (d+1)) (family d (rowMax γ)) γ)
    (hr : 0 < r)
    (hl : ¬ ∃ w : List (Gate (Completion Packet)), w.length ≤ 4*r ∧
        Approximates (summands (d+1)) (input : Completion Packet) 1 ε w) :
    ε < budget 2 4 r 1 (maximum (summands (d+1)) h.flow input 1) := by
  by_contra! hh
  have hL : 0 < (summands (d+1)).length := by simp [summands]
  have hs : 2*(summands (d+1)).length*5^0 = 4 := by simp [summands]
  rw [← hs] at hh
  obtain ⟨_,hw,ha⟩ := h.criterion hL input 0 zero_le_one hr hh
  exact hl ⟨_,by rw [hw,hs,mul_comm],ha⟩

/-- Equation (14) fails with active-only height for every desired
positive segment count. The active pair and normalized state can
be fixed before the precision is chosen. At r = 1 this gives two
summands and a basis of dimension eleven. -/
theorem active_count_failure (r : ℕ) (hr : 0 < r) :
    let d := 8*r+1
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε < δ →
      ∃ (γ : Index d → Index d → Index d → ℝ)
        (h : Presentation (summands (d+1)) (family d (rowMax γ)) γ),
        LinearIndependent ℝ (family d (rowMax γ)) ∧
        (∀ i, ∃ g : Flow Packet, g.gen = family d (rowMax γ) i) ∧
        0 < rowMax γ ∧ ε ≤ h.activeHeight input 1 ∧
        Counts r (rowMax γ) (h.activeHeight input 1) ε ∧
        ε < budget 2 4 r 1 (maximum (summands (d+1)) h.flow input 1) ∧
        (∀ w : List (Gate (Completion Packet)),
          Approximates (summands (d+1)) (input : Completion Packet) 1 ε w →
            sourceNumTerms 1 2 (rowMax γ) (h.activeHeight input 1) 1 ε < (w.length:ℝ)) ∧
        sourceNumTerms 1 2 (rowMax γ) (h.activeHeight input 1) 1 ε <
          sourceNumTerms 1 2 (rowMax γ) (h.fullHeight input 1) 1 ε := by
  obtain ⟨δ,hδ,hl⟩ := discrepancy (d := 8*r+1) (4*r) (by omega)
  refine ⟨δ,hδ,fun ε he hε => ?_⟩
  obtain ⟨γ,h,hi,hg,hb,hy,hc,hn,hf⟩ := hl r hr ε he hε
  refine ⟨γ,h,hi,hg,hb,hy,hc,exceeds_budget h hr hn,fun w hw => ?_,?_⟩
  · rw [hc.2.2.1]
    have hh : 4*r < w.length := lt_of_not_ge fun h' => hn ⟨w,h',hw⟩
    exact_mod_cast hh
  rw [hc.2.2.1]
  push_cast at hf
  exact hf

end PolynomialGauge

end Qatlib.Papers.TrotterSuzuki15.MainResults.FiniteLie
