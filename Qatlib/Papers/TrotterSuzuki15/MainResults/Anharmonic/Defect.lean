/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Anharmonic.Prefixes
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Cancellation at every fixed order on the actual displaced state
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Anharmonic

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang Trajectory
open DomainFlow Coupled Symplectic Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology
variable {D : Type} [NormedAddCommGroup D] [InnerProductSpace ℂ D]
variable {x p A B : Operator D} {q n m : ℕ}
variable {E : ℝ → Set D} {s u : ℝ} {g : Flow D}


/-- The true left generator of any permitted list differs
from its prefix Taylor polynomial by the predicted order. -/
theorem ControlledClass.partial (h : ControlledClass x p q E)
    (hc : Relation x p) (hq : 2 ≤ q)
    (gs : List (Flow D)) (ha : ∀ f ∈ gs, Direction x p q f.gen) (j : ℕ) :
    Estimate E q j (2*q+j*(q-2))
      (fun u => left gs u - partialGenerator (gs.map Flow.gen) j u) := by
  have he := Estimate.sum (Finset.range gs.length)
    (fun i u => DomainFlow.transport (gs.take i) u ((gs.map Flow.gen).getD i 0) -
      truncation ((gs.map Flow.gen).take i) ((gs.map Flow.gen).getD i 0) j u)
    (fun i hi => h.letter hc hq gs ha (Finset.mem_range.mp hi) j)
  exact he.congr fun u => by
    rw [Finset.sum_sub_distrib,DomainFlow.left_sum,partialGenerator,List.length_map]

/-- All entries of the actual recursive block are allowed
polynomial directions, including the central negative pulses. -/
theorem block_directions {gs : List (Flow D)}
    (ha : ∀ f ∈ gs, Direction x p q f.gen) (k : ℕ) :
    ∀ f ∈ block gs k, Direction x p q f.gen :=
  fun _ hf => fraction_direction ha (block_fraction gs k _ hf)

/-- The left defect of the actual order-2(k+1) recursive
block is small on the class displaced by that same block.
The only cancellation used is the finite coefficient identity. -/
theorem ControlledClass.defect (h : ControlledClass x p q E)
    (hc : Relation x p) (hq : 2 ≤ q)
    (gs : List (Flow D)) (ha : ∀ f ∈ gs, Direction x p q f.gen) (k : ℕ) :
    Estimate (reached q E (block gs k)) q (2*(k+1)) (2*q+2*(k+1)*(q-2))
      (fun u => left (block gs k) u - (gs.map Flow.gen).sum) := by
  have hg := block_directions ha k
  have he := (h.run hc hq _ hg).partial hc hq _ hg (2*(k+1))
  exact he.congr fun u => by rw [cancellation]

/-- Uniform control of the defect on the genuine intermediate
state, with no projection applied between pulses. -/
theorem ControlledClass.displaced_defect (h : ControlledClass x p q E)
    (hc : Relation x p) (hq : 2 ≤ q)
    (gs : List (Flow D)) (ha : ∀ f ∈ gs, Direction x p q f.gen) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℝ, 1 ≤ s → ∀ u : ℝ, Short q s u →
      ∀ v ∈ E s, ‖(left (block gs k) u - (gs.map Flow.gen).sum) (DomainFlow.run (block gs k) u v)‖ ≤
        C*u^(2*(k+1))*s^(2*q+2*(k+1)*(q-2)) := by
  obtain ⟨C,hC,he⟩ := h.defect hc hq gs ha k
  refine ⟨C+1,by positivity,fun s hs u hu v hv => ?_⟩
  have ht := hu.1
  have hs₀ := zero_le_one.trans hs
  refine (he s hs u hu _ (run_mem _ hu hv)).trans ?_
  gcongr
  linarith

end Qatlib.Papers.TrotterSuzuki15.MainResults.Anharmonic
