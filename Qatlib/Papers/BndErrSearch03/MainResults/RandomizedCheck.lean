/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.BndErrSearch03.MainResults.BoundedSearch
public import Qatlib.Papers.BndErrSearch03.MainResults.Substitution

@[expose] public section

/-!
# Randomized checkers with coherent access to the random tape

The abstract of [HoyerMoscaDeWolf2003] includes classical checkers.
For a finite uniform random tape we retain the tape coherently and
use one reversible Boolean evaluation. This realizes the unitary
access required in Section 3, including its inverse.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.BndErrSearch03.MainResults.Search

open Matrix Qatlib.Foundations.PureStateMath

variable {X I C : Type} [Fintype C] [DecidableEq C]
  (test : X → I → C → Bool) (c₀ : C)

/-- Coherent implementation of a randomized classical checker. The
hidden input is used only by XOR evaluation of the classical function
on the selected address and coin record. -/
def randomChecker : Verifier X I (C × Bool) where
  gate x i := writeGate (test x i) (spread c₀)
  unitary x i := (unitaryGroup _ ℂ).mul_mem
    (permMatrix_unitary (writeBit_involutive (test x i)))
    (tensorGate_unitary (spread_unitary c₀) (unitaryGroup _ ℂ).one_mem)
  blank := (c₀,false)
  answer := Prod.snd

/-- Measuring the answer bit gives exactly the fraction of random
tapes on which the classical output satisfies the event. -/
theorem randomChecker_measure (x : X) (i : I) (g : Bool → Bool) :
    mass ((randomChecker test c₀).column x i) (fun z => g z.2) =
    fraction (fun c => g (test x i c)) := by
  refine (write_measure (spread c₀) c₀ (test x i) g).trans ?_
  rw [fraction, count_eq, div_eq_mul_inv, Finset.sum_mul]
  unfold mass
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [spread_mass]
  simp [ite_mul]

/-- A pointwise two-sided error bound for classical random tapes is
precisely the reliability promise needed by the quantum search circuit. -/
theorem randomChecker_reliable (x : X) (f : I → Bool) :
    (randomChecker test c₀).Reliable x f ↔
      ∀ i, fraction (fun c => decide (test x i c ≠ f i)) ≤ 1 / 10 := by
  unfold Verifier.Reliable
  apply forall_congr'
  intro i
  rw [← randomChecker_measure test c₀ x i (fun b => decide (b ≠ f i))]
  rfl

/-- A single fixed algorithm suffices for randomized classical tests
with coherent reversible evaluation. The guarantee holds for every
valid input and includes empty marked sets. -/
theorem randomized_search [Fintype I] [DecidableEq I] (i₀ : I) :
    let P := search (randomChecker test c₀) i₀
    (P.calls : ℝ) ≤ budget * Real.sqrt (Fintype.card I) ∧
      ∀ x (f : I → Bool), (∀ i, fraction (fun c => decide (test x i c ≠ f i)) ≤ 1 / 10) →
        9 / 10 ≤ P.prob x (correct f) := by
  have h := bounded_error_search (randomChecker test c₀) i₀
  exact ⟨h.1, fun x f hf => h.2 x f ((randomChecker_reliable test c₀ x f).mpr hf)⟩

end Qatlib.Papers.BndErrSearch03.MainResults.Search
