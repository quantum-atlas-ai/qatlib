/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.BndErrSearch03.MainResults.Policy

@[expose] public section

/-!
# Joint distribution of stopping time and answer

For the stopped search in [HoyerMoscaDeWolf2003, p. 7], the joint
first-hit measure is a countable distribution on the stage and a finite
label. Its marginals recover the events read from the finite circuits.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.BndErrSearch03.MainResults.Search

open Finset

variable {X I W : Type} [Fintype W] [DecidableEq W] {V : Verifier X I W}

variable [Fintype I] [DecidableEq I]

namespace Experiment

/-- Partition an event on nonempty responses into its individual labels. -/
theorem returned_sum (P : Experiment V (Option I)) (x : X) (b : I → Bool) :
    (∑ i, if b i then P.prob x (returned fun j => Decidable.decide (j = i)) else 0) =
      P.prob x (returned b) := by
  unfold prob mass
  have hd (i : I) : (if b i then ∑ r, if returned (fun j => Decidable.decide (j = i))
      (P.read r) then ‖P.state x r‖ ^ 2 else 0 else 0) =
      ∑ r, if b i then (if returned (fun j => Decidable.decide (j = i)) (P.read r)
        then ‖P.state x r‖ ^ 2 else 0) else 0 := by
    cases hb : b i <;> simp
  simp only [hd]
  rw [sum_comm]
  refine sum_congr rfl fun r _ => ?_
  obtain ⟨z,hz⟩ : ∃ z, P.read r = z := ⟨_,rfl⟩
  cases z with
  | none => simp [hz, returned]
  | some i =>
    rw [sum_eq_single i]
    · simp [hz, returned]
    · intro j _ h
      simp [hz, returned, Ne.symm h]
    simp

end Experiment

namespace Policy

variable (A : Policy V) (x : X)

/-- Probability of first accepting address i at stage s. -/
def atom (z : ℕ × I) : ℝ := A.hit x (fun j => Decidable.decide (j = z.2)) z.1

omit [Fintype I] in
/-- Every atom is nonnegative. -/
theorem atom_nonneg : 0 ≤ A.atom x := fun z => A.hit_nonneg x _ z.1

/-- Sum over the accepted addresses in a given event at one stage. -/
theorem atom_event (s : ℕ) (b : I → Bool) :
    (∑ i, if b i then A.atom x (s,i) else 0) = A.hit x b s := by
  unfold atom hit
  rw [← Experiment.returned_sum (A.run s) x b, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  cases b i <;> simp

/-- Marginalizing over addresses gives the exact stop-time distribution. -/
theorem atom_stage (s : ℕ) : (∑' i, A.atom x (s,i)) = A.exits x s := by
  simpa [tsum_fintype, exits] using A.atom_event x s (fun _ => true)

/-- Provided the algorithm terminates almost surely, the joint output law
is normalized on stage-address pairs. -/
theorem atom_law (h : HasSum (A.exits x) 1) : HasSum (A.atom x) 1 := by
  have hs : Summable (A.atom x) := by
    apply (summable_prod_of_nonneg (A.atom_nonneg x)).mpr
    refine ⟨fun _ => (hasSum_fintype _).summable, ?_⟩
    simp only [A.atom_stage x]
    exact h.summable
  have ht : ∑' z, A.atom x z = 1 := by
    rw [hs.tsum_prod]
    simp only [A.atom_stage x]
    exact h.tsum_eq
  exact ht ▸ hs.hasSum

end Policy

end Qatlib.Papers.BndErrSearch03.MainResults.Search
