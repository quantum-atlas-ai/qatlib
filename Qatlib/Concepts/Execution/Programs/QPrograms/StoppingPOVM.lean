/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Execution.Programs.QPrograms.CopyPadding
public import Qatlib.Concepts.Information.States.MixedFidelity.FidelityMetric.CopyOperations

@[expose] public section

/-!
# Finite measurements with an output-dependent copy count

The effect for an outcome that stops after k copies acts only on
those k registers. Resolve the identity once, after padding all
effects to the maximum length. Positivity and trace conservation
at earlier times then follow by working backwards one step at a time.

## Main statements

* `StoppingPOVM.remaining_positive` shows that the cumulative effects
  at every prefix fit under the identity.
* `StoppingPOVM.causal` realizes the stopping-time interface.

The event effects are ordinary finite measurement operators as in
[Watrous2018]. The terminal normalization is the only completeness
hypothesis on the collection of effects.

## References

* [Watrous, 2018][Watrous2018]
-/

noncomputable section
open Matrix
open scoped Classical Matrix ComplexOrder MatrixOrder
open Qatlib.Concepts.MixedFidelity.FidelityMetric.CopyBudgetPadding
namespace Qatlib.Concepts.ProgramKit
open CopyPOVM

/-- Finite readout effects, each indexed by the prefix on which it
acts. The output can include a complete transcript of earlier decisions. -/
structure StoppingPOVM (I X : Type*) [Fintype I] [DecidableEq I] [Fintype X] (Q : ℕ) where
  /-- Number of copies actually required by this branch. -/
  used : X → ℕ
  /-- Every output fits in the maximum copy budget. -/
  bound : ∀ x, used x ≤ Q
  /-- Raw effect on the physical prefix, without unused inputs. -/
  effect : (x : X) → Block I (used x)
  /-- Each effect is positive on its own prefix. -/
  positive : ∀ x, (effect x).PosSemidef
  /-- Padded effects resolve the identity on the common input. -/
  complete : ∑ x, carry (effect x) Q = 1

namespace StoppingPOVM

variable {I X : Type*} [Fintype I] [DecidableEq I] [Fintype X] {Q : ℕ}
  (P : StoppingPOVM I X Q)

/-- Event effect of outcomes stopping exactly at q. -/
def stop (q : ℕ) (s : Set X) : Block I q :=
  ∑ x, if x ∈ s then due (P.effect x) q else 0

/-- Effect of reaching some outcome at or before the given time. -/
def spent (q : ℕ) : Block I q := ∑ x, carry (P.effect x) q

/-- Effect for the event that another input copy is requested. -/
def remaining (q : ℕ) : Block I q := 1 - P.spent q

/-- Positivity of the events released at exactly q copies. -/
theorem stop_positive (q : ℕ) (s : Set X) : (P.stop q s).PosSemidef := by
  rw [← Matrix.nonneg_iff_posSemidef]
  unfold stop
  apply Finset.sum_nonneg
  intro x _
  by_cases h : P.used x = q
  · subst q
    rw [due_self]
    split
    · exact Matrix.nonneg_iff_posSemidef.mpr (P.positive x)
    exact le_rfl
  simp [due_other _ h]

/-- Add disjoint events at the same time. -/
theorem stop_add (q : ℕ) (s t : Set X) (h : Disjoint s t) :
    P.stop q (s ∪ t) = P.stop q s + P.stop q t := by
  unfold stop
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hs : x ∈ s
  · have ht : x ∉ t := fun ht => Set.disjoint_left.mp h hs ht
    simp [hs, ht]
  simp [hs]

/-- Every newly released effect is debited once. -/
theorem release (q : ℕ) :
    P.spent (q+1) = pad q 1 (P.spent q) + P.stop (q+1) Set.univ := by
  simp only [spent, carry, stop, Set.mem_univ, ↓reduceIte, Finset.sum_add_distrib, pad_sum]

/-- Prefix conservation expressed in terms of effect matrices. -/
theorem conserved (q : ℕ) :
    pad q 1 (P.remaining q) = P.stop (q+1) Set.univ + P.remaining (q+1) := by
  have h := pad_add q 1 (P.remaining q) (P.spent q)
  rw [show P.remaining q + P.spent q = 1 from sub_add_cancel _ _, pad_one] at h
  rw [show P.remaining (q+1) = 1 - P.spent (q+1) from rfl, release, h]
  abel

/-- No branch remains after the specified budget. -/
theorem terminal : P.remaining Q = 0 := by
  rw [remaining, spent, P.complete, sub_self]

/-- The residual effect is positive at every prefix. No inequalities
on intermediate effects are required when constructing the readout. -/
theorem remaining_positive [Nonempty I] {q : ℕ} (h : q ≤ Q) :
    (P.remaining q).PosSemidef := by
  induction h using Nat.decreasingInduction with
  | self => rw [terminal]; exact Matrix.PosSemidef.zero
  | of_succ q _ ih =>
    apply reflect_positive
    rw [conserved]
    exact (P.stop_positive _ _).add ih

/-- Interpret the prefix effects as a causal ordinary-copy process. -/
def causal [Nonempty I] [MeasurableSpace X] : CausalStopping I X Q where
  stop := P.stop
  stop_positive q s _ := P.stop_positive q s
  stop_empty q := by simp [stop]
  stop_add q s t _ _ h := P.stop_add q s t h
  continuation q := if q ≤ Q then P.remaining q else 0
  continuation_positive q := by
    split
    · exact P.remaining_positive (by assumption)
    exact Matrix.PosSemidef.zero
  initial := by
    rw [ite_eq_left (Nat.zero_le Q), remaining]
    have h : P.stop 0 Set.univ = P.spent 0 := by simp [stop, spent, carry]
    rw [h, add_sub_cancel]
  causal q h := by
    rw [ite_eq_left h.le, ite_eq_left (show q+1 ≤ Q from h), conserved]
  terminal := by rw [ite_eq_left le_rfl, terminal]

end StoppingPOVM
end Qatlib.Concepts.ProgramKit
