/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.FiniteLie.Presentation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The actual recursive word for arbitrary finite Lie data
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.FiniteLie

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang Trajectory
open DomainFlow Coupled Symplectic Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology
variable {D : Type} [NormedAddCommGroup D] [InnerProductSpace ℂ D]
variable {J : Type} [Fintype J] {H : J → Operator D} {γ : J → J → J → ℝ} {gs : List (Flow D)}


open UniformSpace (Completion)
open SourceTermCount

/-- A charged list of real-duration exponentials of just the
active directions, together with the state error against the
unique unitary evolution having the sum as its generator. -/
def Approximates (gs : List (Flow D)) (z : Completion D) (t ε : ℝ)
    (w : List (Gate (Completion D))) :=
  (∃! U, Generated (gs.map Flow.gen).sum U) ∧
  (∀ G ∈ w, Physical {A | A ∈ gs.map Flow.gen} G) ∧
  ∀ U, Generated (gs.map Flow.gen).sum U → ‖U t z - product w z‖ ≤ ε

/-- The recursive word always uses just the permitted active
directions, for both signs of the Suzuki coefficients. -/
theorem permitted (gs : List (Flow D)) (k r : ℕ) (t : ℝ) :
    ∀ G ∈ execution gs k r t, Physical {A | A ∈ gs.map Flow.gen} G := by
  intro G hG
  obtain ⟨g,hm,a,_,he⟩ := execution_times gs k r t G hG
  exact ⟨g.gen,List.mem_map.mpr ⟨g,hm,rfl⟩,a*(t/r),he⟩

/-- A nonempty active list automatically supplies a nonempty
set of indices in the closing family. -/
theorem Presentation.nonempty (h : Presentation gs H γ) (hl : 0 < gs.length) : Nonempty J := by
  obtain ⟨i,_⟩ := h.active gs[0] (List.getElem_mem _)
  exact ⟨i⟩

/-- The exact-orbit bracket maxima exist and the full series
in (4) is convergent in every finite Lie presentation. No
invariance assumption on the sum group is required. -/
theorem Presentation.series (h : Presentation gs H γ) (hl : 0 < gs.length)
    (v : D) {t : ℝ} (ht : 0 ≤ t) (k r : ℕ) :
    (∀ j, maximum gs h.flow v t j ∈ values gs h.flow v t j) ∧
      Converges (2*(k+1)) (2*gs.length*5^k) r t (maximum gs h.flow v t) := by
  have : Nonempty J := h.nonempty hl
  exact ⟨h.invariant.represents.exact.attained hl v ht,
    h.invariant.represents.converges hl v ht (by positivity) _ _⟩

/-- The finite Lie case of (4) at every admissible segment count.
The physical list itself, its actual length, convergence and the
state error refer to the same trajectory and signed pulses. -/
theorem Presentation.criterion (h : Presentation gs H γ) (hl : 0 < gs.length)
    (v : D) (k : ℕ) {r : ℕ} {t ε : ℝ} (ht : 0 ≤ t) (hr : 0 < r)
    (hb : budget (2*(k+1)) (2*gs.length*5^k) r t (maximum gs h.flow v t) ≤ ε) :
    let w := execution gs k r t
    Converges (2*(k+1)) (2*gs.length*5^k) r t (maximum gs h.flow v t) ∧
    w.length = r*(2*gs.length*5^k) ∧
    Approximates gs (v : Completion D) t ε w := by
  have : Nonempty J := h.nonempty hl
  refine ⟨(h.series hl v ht k r).2,execution_length _ _ _ _,
    h.unique,permitted _ _ _ _,fun U hu => ?_⟩
  rw [← h.total] at hu
  exact (h.invariant.criterion hl v k ht hr hb).physical hu

end Qatlib.Papers.TrotterSuzuki15.MainResults.FiniteLie
