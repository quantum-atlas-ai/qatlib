/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout.AspMeasuredKernel
public import Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout.AspSmithKernelColumns

@[expose] public section

/-!
# Computed stabilizer generators from the measured rational outputs

[Kitaev1995], Section 4. The actual measured coordinate table can
be reduced by the available integer matrix routine. Its computed
columns generate the source stabilizer with the original
probability. This statement concerns the resulting generators.
-/

set_option autoImplicit false
set_option warningAsError true

noncomputable section

open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Foundations.PureStateMath
open Qatlib.Papers.AbelianStabil95.AbelianStabil.AspAlgorithm
open scoped BigOperators Classical

namespace Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout

/-- The generator output succeeds when the records are valid and
the resulting integer columns span the true stabilizer. -/
def AspComputedRecoverySuccess {k m : ℕ} {I : Type} [Fintype I] [AddAction (AspLattice k) I]
    (a : I) (hs : Fin m → AspTaggedLabel (AspSourceQuotient k a)) : Prop :=
  let b := fun i j => aspSourceCharacterLabel a (hs i).1 j
  (∀ i, (hs i).2 = 0) ∧ ∀ g : AspLattice k, g +ᵥ a = a ↔
    ∃ f : Fin (k+m) → ℤ, ∑ j, f j • aspComputedStabilizerGenerators b j = g

/-- On every source record whose rational congruences describe
the stabilizer, the actual matrix reduction computes generators
of that stabilizer. -/
theorem asp_computed_recovery_of_kernel {k m : ℕ} {I : Type} [Fintype I] [AddAction (AspLattice k) I]
    (a : I) (hs : Fin m → AspTaggedLabel (AspSourceQuotient k a))
    (h : AspRecoveredKernel (k := k) a hs) : AspComputedRecoverySuccess (k := k) a hs := by
  let b := fun i j => aspSourceCharacterLabel a (hs i).1 j
  refine ⟨h.1, ?_⟩
  intro g
  exact (h.2 g).trans ((forall_congr' (fun i => asp_modular_row_iff b i g)).trans
    (asp_computed_modular_rows_exact b g))

/-- Running the actual integer generator computation on the
decoded (n+4) samples yields generators of the true stabilizer
except with probability at most one third. -/
theorem asp_source_computed_recovery_failure {k : ℕ} {I : Type} [Fintype I]
    [AddAction (AspLattice k) I] (a : I) (n : ℕ) (hn : 0 < n) (hk : 0 < k) (embed : I ↪ Reg n) :
    FinDist.probEvent (L := aspSampleCount n) (aspTaggedMeasuredLaw (k := k) a n (aspEpsilon k n))
      (fun hs => ¬ AspComputedRecoverySuccess (k := k) a hs) ≤ 1/3 := by
  let E := AspSourceQuotient k a
  let p := aspTaggedMeasuredLaw (k := k) a n (aspEpsilon k n)
  let M := aspSampleCount n
  have hsub : (Finset.univ : Finset (Fin M → AspTaggedLabel E)).filter
      (fun hs => ¬ AspComputedRecoverySuccess (k := k) a hs) ⊆
      Finset.univ.filter (fun hs => ¬ AspRecoveredKernel (k := k) a hs) := by
    intro hs hh
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh ⊢
    exact fun h => hh (asp_computed_recovery_of_kernel (k := k) a hs h)
  change (∑ hs ∈ Finset.univ.filter (fun hs : Fin M → AspTaggedLabel E =>
    ¬ AspComputedRecoverySuccess (k := k) a hs), p.probOf hs) ≤ _
  calc
    _ ≤ ∑ hs ∈ Finset.univ.filter (fun hs : Fin M → AspTaggedLabel E =>
      ¬ AspRecoveredKernel (k := k) a hs), p.probOf hs :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun hs _ _ =>
        Finset.prod_nonneg (fun i _ => p.nonneg (hs i)))
    _ ≤ _ := asp_source_recovered_kernel_failure a n hn hk embed

end Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout
