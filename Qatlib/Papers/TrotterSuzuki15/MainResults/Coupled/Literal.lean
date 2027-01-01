/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Coupled.SpaceTransfer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The coupled Hamiltonian implemented on the physical M-mode Hilbert space
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Coupled

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang Trajectory
open DomainFlow Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology


namespace Schrodinger
open UniformSpace (Completion)
open MeasureTheory
variable {M : ℕ}

/-- An elementary step in the sense of (3), now on L² itself.
Its generator is a single kinetic square, potential square or
unequal-mode interaction from the coupled Hamiltonian. -/
def Elementary (G : Gate (Hilbert M)) :=
  ∃ A ∈ primitive (position (M := M)) momentum, ∃ s : ℝ,
    ∃! U, Solves A U ∧ (∀ f, Continuous fun t => U t f) ∧ G = U s

/-- The coupled Hamiltonian times −i on the actual M-variable
Schwartz domain. -/
def generator (M : ℕ) (κ : ℝ) := target (position (M := M)) momentum κ

/-- A complete exact implementation of the physical problem.
The single list is independent of the input state. -/
def Correct (κ t : ℝ) (w : List (Gate (Hilbert M))) :=
  (∀ G ∈ w, Elementary G) ∧ (∃! U, Solves (generator M κ) U) ∧
  ∀ U, Solves (generator M κ) U → product w = U t

/-- A pulse from the dense-domain proof realizes one literal
term of the physical Hamiltonian, with unique ambient evolution. -/
theorem elementary {G : Gate (Completion (Wave M))}
    (h : Physical (primitive position momentum) G) : Elementary (realize G) := by
  obtain ⟨A,hA,s,U,⟨hu,_,rfl⟩,_⟩ := h
  obtain ⟨g,rfl⟩ := available M A hA
  have hU := realize_group hu
  refine ⟨g.gen,hA,s,fun t => realize (U t),⟨hU,hU.continuous,rfl⟩,?_⟩
  intro V hv
  have hb : (fun t => retract (V t)) = U := hv.1.back.unique.trans hu.unique.symm
  funext t
  rw [← hb,realize_retract]

/-- The complete-space theorem on the abstract completion
transfers to exactly the same list of physical pulses on L². -/
theorem correct {κ t : ℝ} {w : List (Gate (Completion (Wave M)))}
    (hw : Implements position momentum κ t w) : Correct κ t (w.map realize) := by
  refine ⟨?_,solves_unique hw.2.1,?_⟩
  · intro G hG
    obtain ⟨F,hF,rfl⟩ := List.mem_map.mp hG
    exact elementary (hw.1 F hF)
  intro U hU
  rw [realize_product,hw.2.2 _ hU.back,realize_retract]

/-- The error norm in (2) is zero for every L² input, regardless of
whether the vector lies in the domain of any unbounded generator. -/
theorem Correct.zero_error {κ t : ℝ} {w : List (Gate (Hilbert M))} (h : Correct κ t w)
    {U : ℝ → Gate (Hilbert M)} (hu : Solves (generator M κ) U) (f : Hilbert M) :
    ‖U t f - product w f‖ = 0 := by rw [h.2.2 U hu,sub_self,norm_zero]

/-- Exact simulation of the explicit coupled problem on standard
L², for every positive mode count and all signed times. All
domain and generator hypotheses have been discharged. -/
theorem physical_product (hm : 0 < M) {κ : ℝ} (hk : 0 < κ) (hk' : κ ≤ 1) (t : ℝ) :
    ∃ w : List (Gate (Hilbert M)), Correct κ t w ∧
      w.length ≤ slices t*(21*M+6*M^2) ∧ (w.length:ℝ) ≤ 54*(M:ℝ)^2*(1+|t|) := by
  obtain ⟨w,hw,h₁,h₂⟩ := (canonical M).exact hm (available M) hk.le hk' t
  exact ⟨w.map realize,correct hw,by rwa [List.length_map],by rwa [List.length_map]⟩

/-- The original ordered-pair Hamiltonian on page 4 uses κ=1. -/
theorem page_four (hm : 0 < M) (t : ℝ) :
    ∃ w : List (Gate (Hilbert M)), Correct 1 t w ∧
      (w.length:ℝ) ≤ 54*(M:ℝ)^2*(1+|t|) := by
  obtain ⟨w,hw,_,hl⟩ := physical_product hm zero_lt_one le_rfl t
  exact ⟨w,hw,hl⟩

/-- The convention with one copy of each unordered pair has
κ=1/2. Its collective sector includes the free case at M=2. -/
theorem once_per_pair (hm : 0 < M) (t : ℝ) :
    ∃ w : List (Gate (Hilbert M)), Correct (1/2) t w ∧
      (w.length:ℝ) ≤ 54*(M:ℝ)^2*(1+|t|) := by
  obtain ⟨w,hw,_,hl⟩ := physical_product hm (show 0 < (1:ℝ)/2 by norm_num) (by norm_num) t
  exact ⟨w,hw,hl⟩

end Schrodinger

end Qatlib.Papers.TrotterSuzuki15.MainResults.Coupled
