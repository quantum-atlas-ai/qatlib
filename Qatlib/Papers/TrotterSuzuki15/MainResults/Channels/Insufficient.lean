/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Channels.Data
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The fixed representation defeats both finite Lie costs
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Channels

open Filter Set
open scoped Topology ContDiff
open DomainFlow Wall
variable {δ x y t C L ε M : ℝ} {j k m n p r : ℕ} {a b : Ambient}
variable {U V : ℕ → ℝ → Gate Ambient} {u v z w : Space}
variable {A B : (n : ℕ) → Operator (Test (width n))}
variable {G H : ℝ → Gate Space} {X Y : Module.End ℂ Domain}
open SourceTermCount

/-- The two finite Lie estimates tested on the nth input
of the fixed physical problem. The index m selects the
height convention and p is the order parameter. -/
def Insufficient (n m p : ℕ) (ε C L M : ℝ) :=
  let h := heightAt n m
  let r := sourceSegments p 2 (Trajectory.rowMax rows) h clock ε
  0 < ε ∧ ε ≤ h*clock ∧ 0 < r ∧ M ≤ h ∧ M ≤ h*clock/ε ∧ M ≤ charge p h ε ∧
  Converges (2*p) (Wall.size p) r clock (profile n) ∧
  Trajectory.budget (2*p) (Wall.size p) r clock (profile n) = 0 ∧
  ∀ xs : List (Gate Space), (∀ G ∈ xs, Legal G) →
    ((xs.length:ℝ) ≤ C*charge p h ε + L ∨ xs.length ≤ r*Wall.size p) →
    ∀ c : ℂ, ‖c‖ = 1 →
      ε < ‖c • evolution clock (state n) - product xs (state n)‖

/-- A lower bound for all signed products in the packet
representation transfers to every signed product of the full
fixed groups. No comparison between different lengths is needed. -/
theorem transfer (h : Fails (pos n) (small n) m p ε C L M) :
    Insufficient n m p ε C L M := by
  unfold Insufficient
  rw [height_eq,profile_eq]
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉⟩ := h
  refine ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,fun xs hw hl c hc => ?_⟩
  obtain ⟨ys,he,hf,hx⟩ := restrict_error n xs hw
  rw [hx]
  exact h₉ _ hf (by rwa [he]) c hc

/-- The two finite Lie estimates fail at fixed positive order
inside a single fixed representation with fixed generators,
time and structure factors. Either convention for y and all
tolerances in the specified range work at once. -/
theorem fixed_failure (hp : 0 < p) (hC : 0 ≤ C) (hL : 0 ≤ L) (hM : 1 ≤ M) :
    Fixed ∧ ∀ᶠ n : ℕ in atTop,
      ‖state n‖ = 1 ∧
      (∀ t : ℝ, evolution t (state n) = embed (path n t)) ∧
      ∀ m ∈ ([2,3] : List ℕ), ∀ ε : ℝ,
        Accuracy (resolution n) ε → Insufficient n m p ε C L M := by
  refine ⟨fixed,?_⟩
  filter_upwards [large_resolution.eventually (nonuniform hp hC hL hM)] with n h
  refine ⟨unit _,on_path _,fun m hm ε he => transfer ?_⟩
  exact (h (resolution_ge n)).2 m (by simp at hm;omega) ε he

/-- In particular, the tolerance may be fixed at 1/16 throughout
the input sequence, or decrease to zero with n. -/
theorem both_tolerances (hp : 0 < p) (hC : 0 ≤ C) (hL : 0 ≤ L) (hM : 1 ≤ M) :
    ∀ᶠ n : ℕ in atTop, ∀ m ∈ ([2,3] : List ℕ),
      Insufficient n m p (1/16) C L M ∧
      Insufficient n m p (1/(16*resolution n^2)) C L M := by
  filter_upwards [(fixed_failure hp hC hL hM).2] with n h m hm
  exact ⟨h.2.2 _ hm _ (endpoints (resolution_ge n)).2,
    h.2.2 _ hm _ (endpoints (resolution_ge n)).1⟩

end Qatlib.Papers.TrotterSuzuki15.MainResults.Channels
