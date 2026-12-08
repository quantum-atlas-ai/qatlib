/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout.AspModularCanonical
public import Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout.AspCongruenceElimination
public import Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout.AspMaterializedRemainder

@[expose] public section

/-!
# Row-by-row canonical recovery from measured characters

[Kitaev1995], Section 4 and Equation (1). Start from the standard
coordinate basis. Impose each decoded character by exact modular
elimination and return its normalized basis. This recursion does
not call an integral Smith form subroutine.
-/

set_option autoImplicit false
set_option warningAsError true

open scoped BigOperators

namespace Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout

/-- The identity generators span every integer coordinate vector. -/
theorem asp_identity_generators_mem {k : ℕ} (v : AspLattice k) :
    v ∈ aspGeneratorLattice (fun j : Fin k => (Pi.single j 1 : AspLattice k)) := by
  apply (asp_generator_lattice_iff _ _).mpr
  refine ⟨v, ?_⟩
  funext i
  simp only [Finset.sum_apply, Pi.smul_apply, Int.zsmul_eq_mul]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Ne.symm hj]
  · simp

/-- Every modulus multiple satisfies each modular character. -/
theorem asp_modular_form_smul_dvd {k : ℕ} (D : ℕ) (r v : AspLattice k) :
    (D : ℤ) ∣ aspModularForm r ((D : ℤ) • v) := by
  refine ⟨aspModularForm r v, ?_⟩
  simp only [aspModularForm, Pi.smul_apply, Int.zsmul_eq_mul, Finset.mul_sum, mul_assoc]

/-- One modular character update followed by triangular normalization.
The count includes the Euclidean passes and the actual active
coordinates in the final descending remainder normalization. -/
def aspCongruenceCanonicalStep {k : ℕ} (D : ℕ)
    (S : (Fin k → AspLattice k) × ℕ) (r : AspLattice k) :
    (Fin k → AspLattice k) × ℕ :=
  let K := aspCongruenceColumns D S.1 r
  let T := aspEliminateModularColumns D k k K.1
  (aspMaterializedNormalization T.1, S.2 + K.2 + T.2 + ∑ j : Fin k, j.val)

/-- One actual character update preserves the precise intersection
condition, with positive diagonal divisors and the source remainder conditions. -/
theorem asp_congruence_canonical_step_correct {k : ℕ} (D : ℕ) (hp : 0 < D)
    (S : (Fin k → AspLattice k) × ℕ) (r : AspLattice k)
    (hD : ∀ v : AspLattice k, (D : ℤ) • v ∈ aspGeneratorLattice S.1) :
    let B := (aspCongruenceCanonicalStep D S r).1
    (∀ j, 0 < B j j ∧ B j j ∣ (D : ℤ)) ∧
    (∀ j i, j < i → B j i = 0) ∧
    (∀ j i, i < j → 0 ≤ B j i ∧ B j i < B i i) ∧
    ∀ v, v ∈ aspGeneratorLattice B ↔ v ∈ aspGeneratorLattice S.1 ∧
      (D : ℤ) ∣ aspModularForm r v := by
  let K := (aspCongruenceColumns D S.1 r).1
  let T := (aspEliminateModularColumns D k k K).1
  let B := (aspCongruenceCanonicalStep D S r).1
  have hDK (v : AspLattice k) : (D : ℤ) • v ∈ aspGeneratorLattice K :=
    (asp_congruence_columns_correct D hp S.1 r _).mpr
      ⟨hD v, asp_modular_form_smul_dvd D r v⟩
  obtain ⟨hTK, hdiag, hbelow⟩ := asp_modular_elimination_correct D hp k k K hDK
  change (∀ j, 0 < T j j ∧ T j j ∣ (D : ℤ)) at hdiag
  change (∀ j i, j < i → T j i = 0) at hbelow
  obtain ⟨hD',hB,hU,hL⟩ := asp_normalized_triangular_generators T (fun j => (hdiag j).1) hbelow
  let F : Fin k → AspLattice k := fun j => aspReduceUpper T j.val (T j)
  have hBValue : B = F := asp_materialized_normalization_eq T
  change (∀ j, F j j = T j j) at hD'
  change (∀ j i, j < i → F j i = 0) at hB
  change (∀ j i, i < j → 0 ≤ F j i ∧ F j i < F i i) at hU
  change aspGeneratorLattice F = aspGeneratorLattice T at hL
  rw [← hBValue] at hD' hB hU hL
  have hpB (j : Fin k) : 0 < B j j ∧ B j j ∣ (D : ℤ) := by
    rw [hD' j]
    exact hdiag j
  refine ⟨hpB,hB,hU, ?_⟩
  intro v
  change v ∈ aspGeneratorLattice B ↔ _
  rw [hL,hTK]
  exact asp_congruence_columns_correct D hp S.1 r v

/-- The canonical fold keeps the old subgroup and adds exactly the
rows processed by the fold. The final basis remains canonical and
retains all modulus multiples at every prefix. -/
theorem asp_congruence_canonical_fold_correct {k : ℕ} (D : ℕ) (hp : 0 < D)
    (rs : List (AspLattice k)) (S : (Fin k → AspLattice k) × ℕ)
    (hD : ∀ v : AspLattice k, (D : ℤ) • v ∈ aspGeneratorLattice S.1)
    (hdiag : ∀ j, 0 < S.1 j j ∧ S.1 j j ∣ (D : ℤ))
    (hbelow : ∀ j i, j < i → S.1 j i = 0)
    (habove : ∀ j i, i < j → 0 ≤ S.1 j i ∧ S.1 j i < S.1 i i) :
    let B := (rs.foldl (aspCongruenceCanonicalStep D) S).1
    (∀ j, 0 < B j j ∧ B j j ∣ (D : ℤ)) ∧
    (∀ j i, j < i → B j i = 0) ∧
    (∀ j i, i < j → 0 ≤ B j i ∧ B j i < B i i) ∧
    ∀ v, v ∈ aspGeneratorLattice B ↔ v ∈ aspGeneratorLattice S.1 ∧
      ∀ r ∈ rs, (D : ℤ) ∣ aspModularForm r v := by
  induction rs generalizing S with
  | nil =>
    exact ⟨hdiag,hbelow,habove,fun v => by simp⟩
  | cons r rs ih =>
    let T := aspCongruenceCanonicalStep D S r
    obtain ⟨hTp,hTb,hTa,hT⟩ := asp_congruence_canonical_step_correct D hp S r hD
    have hDT (v : AspLattice k) : (D : ℤ) • v ∈ aspGeneratorLattice T.1 :=
      (hT _).mpr ⟨hD v, asp_modular_form_smul_dvd D r v⟩
    obtain ⟨hBp,hBb,hBa,hB⟩ := ih T hDT hTp hTb hTa
    refine ⟨hBp,hBb,hBa,?_⟩
    intro v
    change v ∈ aspGeneratorLattice (rs.foldl (aspCongruenceCanonicalStep D) T).1 ↔ _
    rw [hB v, hT v]
    simp only [List.forall_mem_cons, and_assoc]

/-- Process the actual finite rational table row-by-row and count the
divisions used after denominator clearing, including final normalization. -/
def aspCongruenceCanonical {k m : ℕ} (b : Fin m → Fin k → ℚ) :
    (Fin k → AspLattice k) × ℕ :=
  (List.ofFn (aspModularRow b)).foldl (aspCongruenceCanonicalStep (aspRowModulus b))
    (fun j => Pi.single j 1,0)

/-- The row-by-row program returns the same canonical basis of the
exact rational solution lattice as the Smith-based program. -/
theorem asp_congruence_canonical_eq {k m : ℕ} (b : Fin m → Fin k → ℚ) :
    (aspCongruenceCanonical b).1 = aspComputedCanonicalBasis b := by
  let D := aspRowModulus b
  let C := aspCongruenceCanonical b
  let I : Fin k → AspLattice k := fun j => Pi.single j 1
  have hIpos (j : Fin k) : 0 < I j j ∧ I j j ∣ (D : ℤ) := by simp [I]
  have hIbelow (j i : Fin k) (h : j < i) : I j i = 0 := by simp [I, h.ne']
  have hIabove (j i : Fin k) (h : i < j) : 0 ≤ I j i ∧ I j i < I i i := by
    simp [I, h.ne]
  obtain ⟨hCp,hCb,hCa,hC⟩ := asp_congruence_canonical_fold_correct D
    (asp_row_modulus_pos b) (List.ofFn (aspModularRow b)) (I,0)
    (fun v => asp_identity_generators_mem _) hIpos hIbelow hIabove
  symm
  apply asp_computed_canonical_basis_unique b C.1 (fun j => (hCp j).1) hCb hCa
  intro v
  change (∀ v, v ∈ aspGeneratorLattice C.1 ↔
    v ∈ aspGeneratorLattice I ∧ ∀ r ∈ List.ofFn (aspModularRow b), (D : ℤ) ∣
      aspModularForm r v) at hC
  rw [hC v]
  refine ⟨fun h => ?_, fun h => ⟨asp_identity_generators_mem _, ?_⟩⟩
  · intro i
    exact h.2 _ (List.mem_ofFn.mpr ⟨i,rfl⟩)
  · intro r hr
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hr
    exact h i

end Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout
