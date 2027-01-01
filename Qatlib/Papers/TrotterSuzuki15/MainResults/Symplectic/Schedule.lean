/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Symplectic.Inputs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The literal recursive list and its full-space guarantee
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Symplectic

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang Trajectory
open DomainFlow Coupled Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology
open Schrodinger
open UniformSpace (Completion)
variable {M : ℕ}

open SourceTermCount

/-- Equation (14) with the explicit closing-row and height
bounds for a list of real quadratic combinations. The recursive
order is 2(k+1). -/
def segments (vs : List (Pair M → ℝ)) (k : ℕ) (C m t ε : ℝ) :=
  sourceSegments (k+1) vs.length (4*C) (C*m) t ε

/-- The actual recursive word on L², using the original summands
in list order, with a prescribed integer subdivision count. -/
def steps (gs : List (Flow (Wave M))) (k r : ℕ) (t : ℝ) :=
  (execution gs k r t).map realize

/-- One physical schedule with all of the promised properties.
The error and length concern the same uncompressed pulse list. -/
structure Schedule (vs : List (Pair M → ℝ)) (k : ℕ) (C m t ε : ℝ)
    (w : List (Gate (Hilbert M))) : Prop where
  /-- The actual number of subintervals is positive. -/
  positive : 0 < segments vs k C m t ε
  /-- The list is a realized, repeated recursive Suzuki block. -/
  recursive : ∃ gs : List (Flow (Wave M)), gs.map Flow.gen = terms vs ∧ w = steps gs k (segments vs k C m t ε) t
  /-- Every physical pulse is from the original summands. -/
  allowed : ∀ G ∈ w, Allowed (terms vs) G
  /-- The count agrees with the number of subintervals times
  the block length, including repeated factors. -/
  length : w.length = segments vs k C m t ε * (2*vs.length*5^k)
  /-- The physical evolution exists and is unique. -/
  solution : ∃! U, Solves (terms vs).sum U
  /-- The word works simultaneously on the whole height class. -/
  accuracy : ∀ U, Solves (terms vs).sum U → ∀ z ∈ heightClass U t m,
    ‖U t z - product w z‖ ≤ ε

variable {vs : List (Pair M → ℝ)} {gs : List (Flow (Wave M))} {k : ℕ}
variable {C m t ε : ℝ} {w : List (Gate (Hilbert M))}

/-- Every pulse in a realized recursive list has a permitted
generator and signed real duration. -/
theorem steps_allowed (hg : gs.map Flow.gen = terms vs) (k r : ℕ) (t : ℝ) :
    ∀ G ∈ steps gs k r t, Allowed (terms vs) G := by
  intro G hG
  obtain ⟨F,hF,rfl⟩ := List.mem_map.mp hG
  obtain ⟨g,hm,a,_,he⟩ := execution_times gs k r t F hF
  have ha : g.gen ∈ terms vs := by rw [← hg];exact List.mem_map.mpr ⟨g,hm,rfl⟩
  exact allowed (terms_mem vs) ⟨g.gen,ha,a*(t/r),he⟩

/-- The precise real count function in the source, at the
effective row and height bounds, equals the actual list length. -/
theorem Schedule.paid (h : Schedule vs k C m t ε w) :
    (w.length:ℝ) = sourceNumTerms (k+1) vs.length (4*C) (C*m) t ε := by
  rw [h.length,sourceNumTerms,sourceMacroCount,Nat.add_sub_cancel,segments]
  push_cast
  rfl

/-- A uniform accuracy guarantee for every input at distance
at most δ from one certified input. The overhead is charged once. -/
theorem Schedule.nearby (h : Schedule vs k C m t ε w) {U : ℝ → Gate (Hilbert M)}
    (hu : Solves (terms vs).sum U) {z : Hilbert M} (hz : z ∈ heightClass U t m)
    {v : Hilbert M} {δ : ℝ} (hd : dist v z ≤ δ) :
    ‖U t v - product w v‖ ≤ ε + 2*δ :=
  perturbation _ _ (h.accuracy U hu z hz) hd

end Qatlib.Papers.TrotterSuzuki15.MainResults.Symplectic
