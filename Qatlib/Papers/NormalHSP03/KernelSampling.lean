/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Qatlib.Concepts.Algebraic.HiddenStructure.HspRecovery.CosetProjector.FixedSubspaces
import Mathlib.Tactic.Linarith

/-!
# Kernel intersections after weak Fourier sampling

[HallgrenRussellTaShma2003], Experiment 1.2, Algorithm 4.1, and Lemmas 4.4–4.5
([journal version](https://doi.org/10.1137/S009753970139450X)).
The hidden subgroup is normal. The regular-representation dimension identity
for the catalogue and access to independent weak Fourier trials enter as
explicit assumptions. The proofs establish the normal-case weight law, a
one-step retention bound, and reconstruction from the sampled kernels.
-/

@[expose] public section

namespace Qatlib.Papers.NormalHSP03.KernelSampling

open Qatlib.Concepts.HspRecovery.CosetProjector
open scoped Classical

variable {G ι : Type*} [Group G]

/-- Indexed irreducible complex representations as used by weak Fourier readout. -/
structure Catalogue (G : Type*) (ι : Type*) [Group G] where
  dim : ι → ℕ
  rep : ∀ i, Representation ℂ G (Fin (dim i) → ℂ)
  irreducible : ∀ i, Representation.IsIrreducible (rep i)

/-- The subgroup of elements acting trivially in a readout label. -/
def kernel (F : Catalogue G ι) (i : ι) : Subgroup G :=
  (F.rep i).ker

/-- The regular-representation dimension identity on the quotient by each
normal subgroup, using the labels which descend to that quotient. -/
def QuotientDimensions [Fintype ι] (F : Catalogue G ι) : Prop := by
  classical
  exact ∀ K : Subgroup G, K.Normal →
    (∑ i ∈ Finset.univ.filter (fun i => K ≤ kernel F i), (F.dim i) ^ 2) = K.index

/-- The squared-dimension mass of one weak label for a normal hidden subgroup. -/
noncomputable def labelWeight (F : Catalogue G ι) (H : Subgroup G) (i : ι) : ℝ := by
  classical
  exact if H ≤ kernel F i then (F.dim i : ℝ) ^ 2 / H.index else 0

/-- The fixed-space law specializes to the squared-dimension law in the normal case. -/
theorem labelWeight_eq_weak (F : Catalogue G ι) (H : Subgroup G) [H.Normal] (i : ι) :
    labelWeight F H i = weakLabelWeight H (F.rep i) := by
  classical
  have := F.irreducible i
  by_cases hi : H ≤ kernel F i
  · have hw := weakLabelWeight_of_le_ker H (F.rep i) hi
    rw [hw]
    simp [labelWeight, hi]
  · rw [weakLabelWeight_eq_zero_of_not_le_ker H (F.rep i) hi]
    simp [labelWeight, hi]

/-- The products of label weights for independently sampled labels. -/
noncomputable def transcriptWeight (F : Catalogue G ι) (H : Subgroup G) {n : ℕ}
    (labels : Fin n → ι) : ℝ :=
  ∏ j, labelWeight F H (labels j)

/-- The weak Fourier readout access used by the algorithm. Its mass law
identifies the joint distribution for fresh trials of the supplied hidden subgroup. -/
structure WeakFourierReadout (F : Catalogue G ι) (H : Subgroup G) (n : ℕ) where
  mass : (Fin n → ι) → ℝ
  sourceLaw : ∀ labels, mass labels = transcriptWeight F H labels

/-- The algorithm returns the intersection of the kernels in the measured transcript. -/
def recoveredSubgroup (F : Catalogue G ι) {n : ℕ} (labels : Fin n → ι) : Subgroup G :=
  ⨅ j, kernel F (labels j)

/-- A sample of positive mass cannot remove an element of the hidden subgroup. -/
theorem le_kernel_of_labelWeight_ne_zero (F : Catalogue G ι) (H : Subgroup G) (i : ι)
    (hi : labelWeight F H i ≠ 0) : H ≤ kernel F i := by
  classical
  by_contra h
  exact hi (by simp [labelWeight, h])

/-- If every observed label has positive mass and every outside element is
separated by a sampled kernel, the output equals the hidden subgroup. -/
theorem recoveredSubgroup_eq_of_separates (F : Catalogue G ι) (H : Subgroup G)
    {n : ℕ} (labels : Fin n → ι)
    (hsupport : ∀ j, labelWeight F H (labels j) ≠ 0)
    (hseparates : ∀ g ∉ H, ∃ j, g ∉ kernel F (labels j)) :
    recoveredSubgroup F labels = H := by
  apply le_antisymm
  · intro g hg
    by_contra h
    obtain ⟨j, hj⟩ := hseparates g h
    exact hj ((Subgroup.mem_iInf.mp hg) j)
  · exact le_iInf fun j => le_kernel_of_labelWeight_ne_zero F H (labels j) (hsupport j)

/-- Every label weight is nonnegative. -/
theorem labelWeight_nonneg (F : Catalogue G ι) (H : Subgroup G) (i : ι) :
    0 ≤ labelWeight F H i := by
  classical
  unfold labelWeight
  split
  · exact div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
  · exact le_rfl

/-- The total mass of labels retaining a normal overgroup is the ratio
of its index to the hidden subgroup's index. -/
theorem labelWeight_sum_overgroup [Fintype ι]
    (F : Catalogue G ι) (hF : QuotientDimensions F) (H K : Subgroup G) [K.Normal]
    (hHK : H ≤ K) :
    (∑ i ∈ Finset.univ.filter (fun i => K ≤ kernel F i), labelWeight F H i) =
      (K.index : ℝ) / H.index := by
  classical
  have hdim : (∑ i ∈ Finset.univ.filter (fun i => K ≤ kernel F i),
      (F.dim i : ℝ) ^ 2) = (K.index : ℝ) := by
    exact_mod_cast hF K inferInstance
  rw [← hdim, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i hi
  have hKi := (Finset.mem_filter.mp hi).2
  simp only [labelWeight, ite_eq_left (hHK.trans hKi)]

/-- The weak label weights for a normal hidden subgroup sum to one. -/
theorem labelWeight_sum [Finite G] [Fintype ι]
    (F : Catalogue G ι) (hF : QuotientDimensions F) (H : Subgroup G) [H.Normal] :
    ∑ i : ι, labelWeight F H i = 1 := by
  have h := labelWeight_sum_overgroup F hF H H le_rfl
  rw [Finset.sum_filter] at h
  have hpos : (H.index : ℝ) ≠ 0 := by exact_mod_cast H.index_ne_zero_of_finite
  rw [div_self hpos] at h
  convert h using 1
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : H ≤ kernel F i
  · simp [hi]
  · simp [labelWeight, hi]

/-- When the current normal candidate properly contains the hidden subgroup,
the probability of retaining it in one more trial is at most one half. -/
theorem retention_le_half [Finite G] [Fintype ι]
    (F : Catalogue G ι) (hF : QuotientDimensions F) (H K : Subgroup G) [K.Normal]
    (hHK : H < K) :
    (∑ i ∈ Finset.univ.filter (fun i => K ≤ kernel F i), labelWeight F H i) ≤ 1 / 2 := by
  classical
  rw [labelWeight_sum_overgroup F hF H K hHK.le]
  have hpos : 0 < (H.index : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero H.index_ne_zero_of_finite
  have htwo : 2 ≤ H.relIndex K := by
    have hz : H.relIndex K ≠ 0 := (H.subgroupOf K).index_ne_zero_of_finite
    have ho : H.relIndex K ≠ 1 := fun h => hHK.not_ge (Subgroup.relIndex_eq_one.mp h)
    omega
  have hmul : 2 * K.index ≤ H.index := by
    rw [← Subgroup.relIndex_mul_index hHK.le]
    exact Nat.mul_le_mul_right _ htwo
  have hmul' : 2 * (K.index : ℝ) ≤ H.index := by exact_mod_cast hmul
  apply (div_le_iff₀ hpos).mpr
  linarith only [hmul']

/-- An element outside a normal hidden subgroup survives a single draw
with mass at most one half. Retaining it also retains its normal closure. -/
theorem label_survival_le_half [Finite G] [Fintype ι]
    (F : Catalogue G ι) (hF : QuotientDimensions F) (H : Subgroup G) [H.Normal]
    (g : G) (hg : g ∉ H) :
    (∑ i ∈ Finset.univ.filter (fun i => g ∈ kernel F i), labelWeight F H i) ≤ 1 / 2 := by
  classical
  let K := H ⊔ Subgroup.normalClosure ({g} : Set G)
  have hgK : g ∈ K :=
    (show Subgroup.normalClosure ({g} : Set G) ≤ K from le_sup_right)
      (Subgroup.subset_normalClosure rfl)
  have hproper : H < K := lt_of_le_of_ne le_sup_left (fun he => hg (he.symm ▸ hgK))
  have heq :
      (∑ i ∈ Finset.univ.filter (fun i => g ∈ kernel F i), labelWeight F H i) =
        ∑ i ∈ Finset.univ.filter (fun i => K ≤ kernel F i), labelWeight F H i := by
    simp only [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : H ≤ kernel F i
    · have : (kernel F i).Normal := by unfold kernel; infer_instance
      have hiff : (g ∈ kernel F i) ↔ K ≤ kernel F i :=
        ⟨fun h => sup_le hi (Subgroup.normalClosure_le_normal (Set.singleton_subset_iff.mpr h)),
          fun h => h hgK⟩
      simp only [hiff]
    · simp [labelWeight, hi]
  rw [heq]
  exact retention_le_half F hF H K hproper

/-- The probability that an outside element survives all independent trials is
bounded by an inverse power of two. -/
theorem transcript_survival_le [Finite G] [Fintype ι]
    (F : Catalogue G ι) (hF : QuotientDimensions F) (H : Subgroup G) [H.Normal]
    (g : G) (hg : g ∉ H) (n : ℕ) :
    (∑ labels : Fin n → ι, if g ∈ recoveredSubgroup F labels then
      transcriptWeight F H labels else 0) ≤ (1 / 2 : ℝ) ^ n := by
  classical
  let keep := Finset.univ.filter (fun i => g ∈ kernel F i)
  have hfilter : (Finset.univ.filter (fun labels : Fin n → ι =>
      g ∈ recoveredSubgroup F labels)) =
      Fintype.piFinset (fun _ : Fin n => keep) := by
    ext labels
    simp [keep, recoveredSubgroup, Fintype.mem_piFinset, Subgroup.mem_iInf]
  rw [← Finset.sum_filter, hfilter]
  simp only [transcriptWeight, ← Finset.sum_pow']
  exact pow_le_pow_left₀ (Finset.sum_nonneg (fun i _ => labelWeight_nonneg F H i))
    (label_survival_le_half F hF H g hg) n

/-- Total weight of transcripts on which the output differs from the hidden subgroup. -/
noncomputable def failureMass [Fintype ι] (F : Catalogue G ι) (H : Subgroup G)
    {n : ℕ} (readout : WeakFourierReadout F H n) : ℝ := by
  classical
  exact ∑ labels, if recoveredSubgroup F labels = H then 0 else readout.mass labels

/-- For independent weak Fourier labels the kernel intersection fails with
mass at most `|G| / 2^n` in the normal case. -/
theorem failureMass_le [Fintype G] [Fintype ι]
    (F : Catalogue G ι) (hF : QuotientDimensions F) (H : Subgroup G) [H.Normal]
    {n : ℕ} (readout : WeakFourierReadout F H n) :
    failureMass F H readout ≤ Fintype.card G * (1 / 2 : ℝ) ^ n := by
  classical
  let outside := Finset.univ.filter (fun g : G => g ∉ H)
  have hnonneg (labels : Fin n → ι) : 0 ≤ transcriptWeight F H labels :=
    Finset.prod_nonneg fun j _ => labelWeight_nonneg F H (labels j)
  have hle (labels : Fin n → ι) :
      (if recoveredSubgroup F labels = H then 0 else transcriptWeight F H labels) ≤
      ∑ g ∈ outside, if g ∈ recoveredSubgroup F labels then
        transcriptWeight F H labels else 0 := by
    let w (g : G) : ℝ :=
      if g ∈ recoveredSubgroup F labels then transcriptWeight F H labels else 0
    have hw (g : G) : 0 ≤ w g := by
      unfold w
      split
      · exact hnonneg labels
      · exact le_rfl
    change _ ≤ ∑ g ∈ outside, w g
    have hsum : 0 ≤ ∑ g ∈ outside, w g := Finset.sum_nonneg fun g _ => hw g
    by_cases hzero : transcriptWeight F H labels = 0
    · simpa [hzero] using hsum
    by_cases he : recoveredSubgroup F labels = H
    · simpa [he] using hsum
    rw [ite_eq_right he]
    have hsub : H ≤ recoveredSubgroup F labels := by
      apply le_iInf
      intro j
      apply le_kernel_of_labelWeight_ne_zero
      intro hz
      exact hzero (Finset.prod_eq_zero (Finset.mem_univ j) hz)
    have hnot : ¬ recoveredSubgroup F labels ≤ H := fun h => he (le_antisymm h hsub)
    have hex : ∃ g ∈ recoveredSubgroup F labels, g ∉ H := by
      by_contra! hc
      exact hnot hc
    obtain ⟨g, hg, hgH⟩ := hex
    have hout : g ∈ outside := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgH⟩
    have hs := Finset.single_le_sum (f := w) (fun g _ => hw g) hout
    simpa only [w, ite_eq_left hg] using hs
  simp only [failureMass, readout.sourceLaw]
  calc
    _ ≤ ∑ labels : Fin n → ι, ∑ g ∈ outside, if g ∈ recoveredSubgroup F labels then
        transcriptWeight F H labels else 0 :=
      Finset.sum_le_sum fun labels _ => hle labels
    _ = ∑ g ∈ outside, ∑ labels : Fin n → ι, if g ∈ recoveredSubgroup F labels then
        transcriptWeight F H labels else 0 := Finset.sum_comm
    _ ≤ ∑ _g ∈ outside, (1 / 2 : ℝ) ^ n :=
      Finset.sum_le_sum fun g hg => transcript_survival_le F hF H g (Finset.mem_filter.mp hg).2 n
    _ = (outside.card : ℝ) * (1 / 2 : ℝ) ^ n := by simp [nsmul_eq_mul]
    _ ≤ Fintype.card G * (1 / 2 : ℝ) ^ n := by
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg (by norm_num) _)
      exact_mod_cast (Finset.card_filter_le (s := (Finset.univ : Finset G)) (fun g => g ∉ H))

end Qatlib.Papers.NormalHSP03.KernelSampling
