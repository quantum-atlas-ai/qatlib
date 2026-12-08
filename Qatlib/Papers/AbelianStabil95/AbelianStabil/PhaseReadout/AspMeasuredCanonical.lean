/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout.AspCanonicalRecovery
public import Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout.AspMeasuredKernel

@[expose] public section

/-!
# The computed canonical basis of the measured source stabilizer

[Kitaev1995], Section 4 and Equation (1). On the actual measured
rational coordinate table, Smith kernel extraction, triangular
elimination and Euclidean remainder normalization yield the
canonical stabilizer basis with the source success guarantee.
-/

set_option autoImplicit false
set_option warningAsError true

noncomputable section

open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Foundations.PureStateMath
open Qatlib.Papers.AbelianStabil95.AbelianStabil.AspAlgorithm
open scoped BigOperators Classical

namespace Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout

/-- On valid measured outputs the program succeeds precisely when
the canonical columns generate the true action stabilizer. -/
def AspMeasuredCanonicalSuccess {k m : ℕ} {I : Type} [Fintype I]
    [AddAction (AspLattice k) I] (a : I)
    (hs : Fin m → AspTaggedLabel (AspSourceQuotient k a)) : Prop :=
  let b := fun i j => aspSourceCharacterLabel a (hs i).1 j
  (∀ i, (hs i).2 = 0) ∧
    aspGeneratorLattice (aspComputedCanonicalBasis b) = AddAction.stabilizer (AspLattice k) a

/-- Correct rational congruences ensure that the computed canonical
basis spans the actual stabilizer. -/
theorem asp_measured_canonical_of_kernel {k m : ℕ} {I : Type} [Fintype I]
    [AddAction (AspLattice k) I] (a : I)
    (hs : Fin m → AspTaggedLabel (AspSourceQuotient k a))
    (h : AspRecoveredKernel (k := k) a hs) :
    AspMeasuredCanonicalSuccess (k := k) a hs := by
  let b := fun i j => aspSourceCharacterLabel a (hs i).1 j
  refine ⟨h.1,?_⟩
  change aspGeneratorLattice (aspComputedCanonicalBasis b) = AddAction.stabilizer (AspLattice k) a
  have hc := (asp_computed_canonical_basis_correct b).2.2.2.2
  ext g
  change g ∈ aspGeneratorLattice (aspComputedCanonicalBasis b) ↔ g +ᵥ a = a
  exact (hc g).trans
    ((forall_congr' fun i => (asp_modular_row_iff b i g).symm).trans (h.2 g).symm)

/-- Running the executable canonical-basis computation on the
source samples returns the canonical basis of the actual
stabilizer with failure probability at most one third. -/
theorem asp_source_canonical_recovery_failure {k : ℕ} {I : Type} [Fintype I]
    [AddAction (AspLattice k) I] (a : I) (n : ℕ) (hn : 0 < n) (hk : 0 < k) (embed : I ↪ Reg n) :
    FinDist.probEvent (L := aspSampleCount n) (aspTaggedMeasuredLaw (k := k) a n (aspEpsilon k n))
      (fun hs => ¬ AspMeasuredCanonicalSuccess (k := k) a hs) ≤ 1/3 := by
  let E := AspSourceQuotient k a
  let p := aspTaggedMeasuredLaw (k := k) a n (aspEpsilon k n)
  let M := aspSampleCount n
  have hsub : (Finset.univ : Finset (Fin M → AspTaggedLabel E)).filter
      (fun hs => ¬ AspMeasuredCanonicalSuccess (k := k) a hs) ⊆
      Finset.univ.filter (fun hs => ¬ AspRecoveredKernel (k := k) a hs) := by
    intro hs hh
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh ⊢
    exact fun h => hh (asp_measured_canonical_of_kernel (k := k) a hs h)
  change (∑ hs ∈ Finset.univ.filter (fun hs : Fin M → AspTaggedLabel E =>
    ¬ AspMeasuredCanonicalSuccess (k := k) a hs), p.probOf hs) ≤ _
  calc
    _ ≤ ∑ hs ∈ Finset.univ.filter (fun hs : Fin M → AspTaggedLabel E =>
      ¬ AspRecoveredKernel (k := k) a hs), p.probOf hs :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun hs _ _ =>
        Finset.prod_nonneg (fun i _ => p.nonneg (hs i)))
    _ ≤ _ := asp_source_recovered_kernel_failure a n hn hk embed

end Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout
