/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Anharmonic.Growth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Propagation on a fixed list with no global Lie closure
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


/-- The reversed group stays in the permitted directions. -/
theorem Direction.opposite (h : Direction x p q g.gen) :
    Direction x p q (g.scale (-1)).gen := h.scale (-1)

/-- Measuring after an inverse pulse is equivalent in norm
to measuring the conjugated observable before it. -/
theorem displaced_norm (g : Flow D) (u : ℝ) (A : Operator D) (v : D) :
    ‖A (g.act (-u) v)‖ = ‖conjugate g u A v‖ := by
  rw [conjugate_apply,LinearIsometryEquiv.norm_map]

/-- A uniform polynomial bound propagates through an inverse
elementary pulse without increasing its degree. The finite
termination order may depend on the observable and the pulse. -/
theorem ControlledClass.inverse (h : ControlledClass x p q E)
    (hc : Relation x p) (hq : 2 ≤ q) (hg : Direction x p q g.gen) :
    ControlledClass x p q (displaced q E (g.scale (-1))) := by
  intro n Y hy hs
  obtain ⟨j,hj⟩ := hg.ends hc hq hy
  have he (k : Fin j) := h (hg.iterated hc hq hy k.val) (skew_iteration g.skew hs k.val)
  unfold Bound at he
  choose C hC hbound using he
  refine ⟨∑ k, C k,Finset.sum_nonneg (fun k _ => hC k),?_⟩
  rintro s hs₀ _ ⟨v,hv,u,hu,rfl⟩
  change ‖Y (g.act ((-1)*u) v)‖ ≤ _
  rw [neg_one_mul,displaced_norm,hg.exact_single hc hq hy hs hj hu.1,
    DomainFlow.single,LinearMap.sum_apply,Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [LinearMap.smul_apply]
  exact hu.term hs₀ (hC k) (hbound k s hs₀ v hv)

/-- The same growth bounds propagate through a forward pulse. -/
theorem ControlledClass.forward (h : ControlledClass x p q E)
    (hc : Relation x p) (hq : 2 ≤ q) (hg : Direction x p q g.gen) :
    ControlledClass x p q (displaced q E g) := by
  have he := h.inverse hc hq hg.opposite
  intro n Y hy hs
  obtain ⟨C,hC,hb⟩ := he hy hs
  refine ⟨C,hC,?_⟩
  rintro s hs₀ _ ⟨v,hv,u,hu,rfl⟩
  exact hb s hs₀ _ ⟨v,hv,u,hu,by simp [Flow.scale]⟩

/-- A class allowing the short durations of all pulses in
the list to be chosen independently. -/
def reached (q : ℕ) (E : ℝ → Set D) : List (Flow D) → ℝ → Set D
  | [] => E
  | g::gs => displaced q (reached q E gs) g

/-- The actual common-time word occurs in the larger class. -/
theorem run_mem (gs : List (Flow D)) (hu : Short q s u) {v : D} (hv : v ∈ E s) :
    run gs u v ∈ reached q E gs s := by
  induction gs with
  | nil => exact hv
  | cons g gs ih => exact ⟨_,ih,u,hu,rfl⟩

/-- Every fixed finite list of permitted pulses preserves
control, with a constant allowed to depend on the list. -/
theorem ControlledClass.run (h : ControlledClass x p q E)
    (hc : Relation x p) (hq : 2 ≤ q) (gs : List (Flow D))
    (hs : ∀ g ∈ gs, Direction x p q g.gen) : ControlledClass x p q (reached q E gs) := by
  induction gs with
  | nil => exact h
  | cons g gs ih =>
    exact (ih (fun f hf => hs _ (List.mem_cons_of_mem _ hf))).forward hc hq (hs g List.mem_cons_self)

end Qatlib.Papers.TrotterSuzuki15.MainResults.Anharmonic
