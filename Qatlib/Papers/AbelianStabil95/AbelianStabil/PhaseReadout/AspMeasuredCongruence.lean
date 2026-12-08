/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout.AspMeasuredCanonical
public import Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout.AspCongruenceBudget

@[expose] public section

/-!
# Measured source recovery by successive modular intersections

[Kitaev1995], Section 4. The counted postprocessing can reject a
table whose modulus exceeds the register capacity. This never
removes a valid tagged result, and all executed elimination passes
then satisfy the same division budget.
-/

set_option autoImplicit false
set_option warningAsError true

open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Foundations.PureStateMath
open Qatlib.Papers.AbelianStabil95.AbelianStabil.AspAlgorithm
open scoped Classical

namespace Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout

/-- Refuse a table with a common modulus larger than the source capacity. -/
def aspBoundedCongruenceCanonical {k m : ℕ} (b : Fin m → Fin k → ℚ) (n : ℕ) :
    Option ((Fin k → AspLattice k) × ℕ) :=
  if aspRowModulus b ≤ 2^n then some (aspCongruenceCanonical b) else none

/-- Every returned basis obeys the cap-dependent division budget,
whether the input table came from a correct readout or not. -/
theorem asp_bounded_congruence_divisions {k m : ℕ} (b : Fin m → Fin k → ℚ) (n : ℕ)
    (s : (Fin k → AspLattice k) × ℕ) (hs : aspBoundedCongruenceCanonical b n = some s) :
    s.2 ≤ m*aspCongruenceDivisionBudget k n := by
  by_cases h : aspRowModulus b ≤ 2^n
  · simp only [aspBoundedCongruenceCanonical, ite_eq_left h, Option.some.injEq] at hs
    rw [← hs]
    exact asp_congruence_canonical_budget b n h
  · simp [aspBoundedCongruenceCanonical, h] at hs

/-- A correct tagged table produces the same canonical basis under
the capped successive-character program as under the Smith program. -/
theorem asp_source_bounded_congruence_eq {k m n : ℕ} {I : Type} [Fintype I]
    [AddAction (AspLattice k) I] (a : I) (e : I ↪ Reg n)
    (hs : Fin m → AspTaggedLabel (AspSourceQuotient k a)) :
    let b := fun i j => aspSourceCharacterLabel a (hs i).1 j
    (aspBoundedCongruenceCanonical b n).map Prod.fst = some (aspComputedCanonicalBasis b) := by
  let b := fun i j => aspSourceCharacterLabel a (hs i).1 j
  have h := (asp_source_modulus_le a e (fun i => (hs i).1)).2
  change aspRowModulus b ≤ 2^n at h
  change (aspBoundedCongruenceCanonical b n).map Prod.fst = some (aspComputedCanonicalBasis b)
  simp [aspBoundedCongruenceCanonical, h, asp_congruence_canonical_eq]

/-- The success event for capped row-by-row postprocessing on
the tagged source readout. -/
noncomputable def AspMeasuredCongruenceSuccess {k m : ℕ} {I : Type} [Fintype I]
    [AddAction (AspLattice k) I] (a : I) (n : ℕ)
    (hs : Fin m → AspTaggedLabel (AspSourceQuotient k a)) : Prop :=
  let b := fun i j => aspSourceCharacterLabel a (hs i).1 j
  (∀ i, (hs i).2 = 0) ∧
    ∃ S, aspBoundedCongruenceCanonical b n = some S ∧
      aspGeneratorLattice S.1 = AddAction.stabilizer (AspLattice k) a

/-- Capped successive modular intersections on the source readout
produce the canonical stabilizer basis with failure at most one third. -/
theorem asp_source_congruence_canonical_failure {k : ℕ} {I : Type} [Fintype I]
    [AddAction (AspLattice k) I] (a : I) (n : ℕ) (hn : 0 < n) (hk : 0 < k) (embed : I ↪ Reg n) :
    FinDist.probEvent (L := aspSampleCount n) (aspTaggedMeasuredLaw (k := k) a n (aspEpsilon k n))
      (fun hs => ¬ AspMeasuredCongruenceSuccess (k := k) a n hs) ≤ 1/3 := by
  have h (hs : Fin (aspSampleCount n) → AspTaggedLabel (AspSourceQuotient k a)) :
      AspMeasuredCongruenceSuccess (k := k) a n hs ↔ AspMeasuredCanonicalSuccess (k := k) a hs := by
    let b := fun i j => aspSourceCharacterLabel a (hs i).1 j
    have hD := (asp_source_modulus_le a embed (fun i => (hs i).1)).2
    change aspRowModulus b ≤ 2^n at hD
    change ( (∀ i, (hs i).2 = 0) ∧ ∃ S,
        aspBoundedCongruenceCanonical b n = some S ∧
        aspGeneratorLattice S.1 = AddAction.stabilizer (AspLattice k) a) ↔
      ( (∀ i, (hs i).2 = 0) ∧
        aspGeneratorLattice (aspComputedCanonicalBasis b) = AddAction.stabilizer (AspLattice k) a)
    simp [aspBoundedCongruenceCanonical, hD, asp_congruence_canonical_eq]
  simpa only [h] using asp_source_canonical_recovery_failure a n hn hk embed

end Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout
