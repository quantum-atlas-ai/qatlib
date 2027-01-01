/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Wall.Smooth
public import Qatlib.Papers.TrotterSuzuki15.MainResults.Wall.ExactBlocks
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# All orders with the smooth realization of the same common derivative
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Wall

open Filter Set
open scoped Topology ContDiff
open DomainFlow DomainFlow.Gauge MeasureTheory UniformSpace
variable {δ x y t C ε : ℝ} {n m : ℕ} {v f g : Packet}
open scoped Real
variable {u : Test δ} {a b : ℝ} {z : Ambient}

/-- Use the same first term and choose the smooth realization of
the second. Both act on all smooth compactly supported packets. -/
def standard : List (Flow Packet) := [drift,reverseDrift bowl smooth_bowl]

/-- Every instruction in this precise recursive list is a signed
pulse of the selected smooth realization. -/
theorem smooth_factors (k r : ℕ) (t : ℝ) :
    ∀ G ∈ execution standard k r t, ∃ s : ℝ, G = right s ∨ G = smoothReverse s := by
  intro G hG
  obtain ⟨f,hf,a,_,U,⟨hU,_,rfl⟩,_⟩ := execution_times _ _ _ _ G hG
  refine ⟨a*(t/r),?_⟩
  rw [hU.unique]
  simp only [standard,List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl
  · exact .inl rfl
  exact .inr rfl

/-- With the smooth extension of the reverse pulse, every order
and every positive subdivision count meet the source estimate
with zero vector error on the entire Hilbert space. -/
theorem smooth_recursion (k : ℕ) {r : ℕ} (hr : 0 < r) (t : ℝ) :
    let w := execution standard k r t
    w.length = r*(4*5^k) ∧
    (∀ G ∈ w, ∃ s : ℝ, G = right s ∨ G = smoothReverse s) ∧
    product w = target t := by
  obtain ⟨hl,ha⟩ := exact_execution (A := drift) (B := reverseDrift bowl smooth_bowl)
    (X := scalarFlow id contDiff_id) (fun t v => packet_exact v t) k hr t
  exact ⟨hl,smooth_factors _ _ _,ha⟩

end Qatlib.Papers.TrotterSuzuki15.MainResults.Wall
