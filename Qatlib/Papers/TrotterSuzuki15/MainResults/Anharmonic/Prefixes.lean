/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Anharmonic.Elementary
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Uniform finite-order bounds for physical prefix conjugations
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


/-- Prefix conjugation error at any prescribed finite order
on a controlled input class. Constants can depend on the
entire prefix and on the order. -/
theorem ControlledClass.prefix (h : ControlledClass x p q E)
    (hc : Relation x p) (hq : 2 ≤ q)
    (gs : List (Flow D)) (ha : ∀ f ∈ gs, Direction x p q f.gen)
    (hb : Weighted x p q n B) (hs : Skew B) (j : ℕ) :
    Estimate E q j (n+j*(q-2))
      (fun u => DomainFlow.transport gs u B - truncation (gs.map Flow.gen) B j u) := by
  induction gs generalizing E with
  | nil =>
    by_cases hj : 0 < j
    · exact .zero (by simp [DomainFlow.transport,truncation_empty B hj])
    have hj' : j = 0 := by omega
    subst j
    obtain ⟨C,hC,he⟩ := h hb hs
    exact ⟨C,hC,fun s hs₀ u _ v hv => by
      simpa [DomainFlow.transport,truncation] using he s hs₀ v hv⟩
  | cons g gs ih =>
    have hg := ha g List.mem_cons_self
    have hf (f) (h : f ∈ gs) := ha f (List.mem_cons_of_mem _ h)
    have h₁ := (ih (h.inverse hc hq hg) hf).outer
    have h₂ := Estimate.sum Finset.univ (fun (a : Fin j) u => u^a.val •
      (conjugate g u (jet (gs.map Flow.gen) B a.val) -
        DomainFlow.single g.gen (jet (gs.map Flow.gen) B a.val) (j-a.val) u))
      (fun a _ => h.prefix_term hc hq hg gs hf hb hs a)
    exact (h₁.add h₂).congr fun u => (split_prefix g gs B j u).symm

/-- The defect contribution of one differentiated pulse.
The seed of the prefix is the actual list element. -/
theorem ControlledClass.letter (h : ControlledClass x p q E)
    (hc : Relation x p) (hq : 2 ≤ q)
    (gs : List (Flow D)) (ha : ∀ f ∈ gs, Direction x p q f.gen)
    {i : ℕ} (hi : i < gs.length) (j : ℕ) :
    Estimate E q j (2*q+j*(q-2))
      (fun u => DomainFlow.transport (gs.take i) u ((gs.map Flow.gen).getD i 0) -
        truncation ((gs.map Flow.gen).take i) ((gs.map Flow.gen).getD i 0) j u) := by
  rw [List.getD_eq_getElem _ _ (by simpa only [List.length_map] using hi),
    List.getElem_map,← List.map_take]
  exact h.prefix hc hq _ (fun f hf => ha f (List.mem_of_mem_take hf))
    (ha _ (List.getElem_mem _)).degree (gs[i]).skew j

end Qatlib.Papers.TrotterSuzuki15.MainResults.Anharmonic
