/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout.AspMeasuredGeneration
public import Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout.AspStabilizerKernel

@[expose] public section

/-!
# The stabilizer congruence system from the measured samples

[Kitaev1995], Section 4. The actual measured rational outputs give
a congruence system for precisely the true stabilizer with the
source probability guarantee. This is the input to canonical
integer lattice reduction.
-/

set_option autoImplicit false
set_option warningAsError true

noncomputable section

open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Foundations.PureStateMath
open Qatlib.Papers.AbelianStabil95.AbelianStabil.AspAlgorithm
open scoped BigOperators Classical

namespace Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout

/-- A successful set of decoded outputs has no failure tag and its
rational dot products describe precisely the true stabilizer. -/
def AspRecoveredKernel {k m : ℕ} {I : Type} [Fintype I] [AddAction (AspLattice k) I]
    (a : I) (hs : Fin m → AspTaggedLabel (AspSourceQuotient k a)) : Prop :=
  (∀ i, (hs i).2 = 0) ∧ ∀ g : AspLattice k, g +ᵥ a = a ↔
    ∀ i, ∃ z : ℤ, (∑ j : Fin k, (g j : ℚ)*aspSourceCharacterLabel a (hs i).1 j) = (z : ℚ)

/-- When the tagged outputs generate exactly the valid subgroup,
their untagged characters generate the whole character group. -/
private theorem asp_tagged_generation_projects {k m : ℕ} {I : Type} [Fintype I]
    [AddAction (AspLattice k) I] (a : I)
    (hs : Fin m → AspTaggedLabel (AspSourceQuotient k a))
    (hgen : AddSubgroup.closure (Set.range hs) = aspTagGroup (AspSourceQuotient k a)) :
    AddSubgroup.closure (Set.range (fun i => (hs i).1)) = ⊤ := by
  let E := AspSourceQuotient k a
  let f : AspTaggedLabel E →+ AddChar E ℂ := AddMonoidHom.fst _ _
  have hrange : Set.range (fun i => (hs i).1) = f '' Set.range hs := by
    ext χ
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨hs i, ⟨i,rfl⟩, rfl⟩
    · rintro ⟨x,⟨i,rfl⟩,rfl⟩
      exact ⟨i,rfl⟩
  rw [hrange, ← f.map_closure, hgen]
  apply top_unique
  intro χ _
  exact ⟨(χ,0), rfl, rfl⟩

/-- The source `n + 4` measured samples determine the actual
stabilizer through their decoded rational coordinates, except
with probability at most one third. -/
theorem asp_source_recovered_kernel_failure {k : ℕ} {I : Type} [Fintype I]
    [AddAction (AspLattice k) I] (a : I) (n : ℕ) (hn : 0 < n) (hk : 0 < k) (embed : I ↪ Reg n) :
    let ε := aspEpsilon k n
    FinDist.probEvent (L := aspSampleCount n) (aspTaggedMeasuredLaw (k := k) a n ε)
      (fun hs => ¬ AspRecoveredKernel (k := k) a hs) ≤ 1/3 := by
  let E := AspSourceQuotient k a
  let H := aspTagGroup E
  let μ := aspTaggedMeasuredLaw (k := k) a n (aspEpsilon k n)
  let M := aspSampleCount n
  have hsub : (Finset.univ : Finset (Fin M → AspTaggedLabel E)).filter
      (fun hs => ¬ AspRecoveredKernel (k := k) a hs) ⊆
      Finset.univ.filter (fun hs => AddSubgroup.closure (Set.range hs) ≠ H) := by
    intro hs hh
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh ⊢
    intro hgen
    apply hh
    constructor
    · intro i
      have hi : hs i ∈ AddSubgroup.closure (Set.range hs) :=
        AddSubgroup.subset_closure ⟨i,rfl⟩
      rw [hgen] at hi
      exact hi
    · exact asp_source_stabilizer_congruences (k := k) a (fun i => (hs i).1)
        (asp_tagged_generation_projects (k := k) a hs hgen)
  change (∑ hs ∈ Finset.univ.filter (fun hs : Fin M → AspTaggedLabel E =>
    ¬ AspRecoveredKernel (k := k) a hs), μ.probOf hs) ≤ _
  calc
    _ ≤ ∑ hs ∈ Finset.univ.filter (fun hs : Fin M → AspTaggedLabel E =>
      AddSubgroup.closure (Set.range hs) ≠ H), μ.probOf hs :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun hs _ _ =>
        Finset.prod_nonneg (fun i _ => μ.nonneg (hs i)))
    _ ≤ _ := asp_source_measurements_generate a n hn hk embed

end Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout
