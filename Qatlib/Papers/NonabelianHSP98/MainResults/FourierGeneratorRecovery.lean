/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.NonabelianHSP98.MainResults.VectorModel.Orthogonal
public import Qatlib.Papers.NonabelianHSP98.MainResults.Lemma41
public import Qatlib.Papers.NonabelianHSP98.MainResults.VectorModel.Counting
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Qatlib.Concepts.Search.Amplitude.MonteCarloMean.FinDistBounds.Estimator

@[expose] public section

/-!
# Generator recovery from wreath Fourier samples

[RoettelerBeth1998], Algorithm 7.1, combines the base-subgroup result with a second binary
linear system. This module identifies the kernel of the Fourier sample equations, derives a
generator family from a basis of that kernel, and counts how often a false candidate passes one
test under the two uniform Fourier supports. The two supports are subspaces in the binary
coordinates even when their underlying sets are not subgroups of the wreath product.
-/

namespace Qatlib.Papers.NonabelianHSP98.MainResults

open Qatlib.Papers.NonabelianHSP98.MainResults.WreathGroup
open Qatlib.Papers.NonabelianHSP98.MainResults.WreathGroup.Wreath
open Qatlib.Papers.NonabelianHSP98.MainResults.Pairing
open Qatlib.Papers.NonabelianHSP98.MainResults.VectorModel
open Qatlib.Papers.NonabelianHSP98.MainResults.VectorModel.Orthogonal
open Qatlib.Papers.NonabelianHSP98.MainResults.VectorModel.Counting
open Qatlib.Papers.NonabelianHSP98.MainResults.Lemma41
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open scoped Classical BigOperators

variable {n : ℕ}

/-- The binary span of a transcript of Fourier frequencies. -/
def frequencySpan (samples : Set (Wreath n)) : Submodule (ZMod 2) (Vec n) :=
  Submodule.span (ZMod 2) (phi '' samples)

/-- The side of the Fourier mixture indexed by the final coordinate of the coset representative. -/
def fourierSupport (U : Subgroup (Wreath n)) (swapped : Bool) :
    Submodule (ZMod 2) (Vec n) :=
  (blin (n := n)).orthogonal (phiSub (if swapped then conjSub U else U))

/-- The linear equations imposed by the observed frequencies. -/
def sampleKernel (samples : Set (Wreath n)) : Submodule (ZMod 2) (Vec n) :=
  (blin (n := n)).orthogonal (frequencySpan samples)

/-- A sample equation vanishes on the span exactly when it vanishes on each observed row. -/
theorem mem_sample_kernel (samples : Set (Wreath n)) (g : Wreath n) :
    phi g ∈ sampleKernel samples ↔ g ∈ perp samples := by
  rw [phi_preimage_orth]
  change phi g ∈ ((blin (n := n)).orthogonal (frequencySpan samples) : Set (Vec n)) ↔
    phi g ∈ orthV (phi '' samples)
  rw [← orthV_eq_orthogonal]
  constructor
  · intro h _ hs
    exact h _ (Submodule.subset_span hs)
  · intro h v hv
    exact Submodule.span_induction
      (p := fun w _ => dot (phi g) w = 0)
      (fun w hw => h w hw) (by simp [dot])
      (fun x y _ _ hx hy => by rw [Orthogonal.dot_add_right, hx, hy, add_zero])
      (fun a x _ hx => by
        rcases zmod2_eq_zero_or_one a with ha | ha
        · simp [ha, dot]
        · simpa [ha] using hx) hv

/-- The binary Fourier support is precisely the image of the corresponding wreath frequencies. -/
theorem fourier_support_eq_image (U : Subgroup (Wreath n)) (s : Bool) :
    (fourierSupport U s : Set (Vec n)) =
      phi '' perpSub (if s then conjSub U else U) := by
  rw [fourierSupport, ← orthV_eq_orthogonal]
  exact (phi_image_perp _).symm

/-- If the observed vectors span both Fourier supports, their equations cut out the common
subgroup. This criterion concerns linear spans and does not require generation in the ambient
wreath group. -/
theorem sample_kernel_eq_inter (U : Subgroup (Wreath n)) (samples : Set (Wreath n))
    (hspan : frequencySpan samples = fourierSupport U false ⊔ fourierSupport U true) :
    sampleKernel samples = phiSub (U ⊓ conjSub U) := by
  apply SetLike.ext
  intro v
  obtain ⟨g, rfl⟩ := (phiEquiv n).surjective v
  change phi g ∈ sampleKernel samples ↔ phi g ∈ phiSub (U ⊓ conjSub U)
  rw [mem_phiSub]
  let S := perpSub U ∪ perpSub (conjSub U)
  have hS : frequencySpan S = fourierSupport U false ⊔ fourierSupport U true := by
    rw [frequencySpan, Set.image_union, ← show (fourierSupport U false : Set (Vec n)) =
      phi '' perpSub U from fourier_support_eq_image U false,
      ← show (fourierSupport U true : Set (Vec n)) =
        phi '' perpSub (conjSub U) from fourier_support_eq_image U true,
      Submodule.span_union, Submodule.span_eq, Submodule.span_eq]
  rw [show sampleKernel samples = sampleKernel S by
    unfold sampleKernel; rw [hspan, hS], mem_sample_kernel]
  change (∀ y ∈ S, mu g y = 0) ↔ _
  constructor
  · intro h
    have hleft : g ∈ perp (perpSub U) := fun y hy => h y (Or.inl hy)
    have hright : g ∈ perp (perpSub (conjSub U)) := fun y hy => h y (Or.inr hy)
    rw [perpSub_perpSub] at hleft hright
    exact ⟨hleft, hright⟩
  · intro hg y hy
    rcases hy with hy | hy
    · exact (mu_comm g y).trans (hy g hg.1)
    · exact (mu_comm g y).trans (hy g hg.2)

/-- Converting any binary basis of a subgroup to wreath coordinates gives group generators. -/
theorem closure_basis_eq_subgroup (U : Subgroup (Wreath n)) {ι : Type}
    (b : Module.Basis ι (ZMod 2) (phiSub U)) :
    Subgroup.closure (Set.range fun i => phiInv (b i : Vec n)) = U := by
  let K := Subgroup.closure (Set.range fun i => phiInv (b i : Vec n))
  apply le_antisymm
  · rw [Subgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    exact mem_phiSub.mp (by simpa only [phiInv_phi] using (b i).2)
  · intro g hg
    have hspan : Submodule.span (ZMod 2) (Set.range b) ≤
        (phiSub K).comap (phiSub U).subtype := by
      apply Submodule.span_le.2
      rintro _ ⟨i, rfl⟩
      change (b i : Vec n) ∈ phiSub K
      rw [← phiInv_phi (b i : Vec n), mem_phiSub]
      exact Subgroup.subset_closure ⟨i, rfl⟩
    rw [b.span_eq] at hspan
    exact mem_phiSub.mp (hspan (x := ⟨phi g, mem_phiSub.mpr hg⟩) Submodule.mem_top)

/-- Join the already recovered base-subgroup generators with a basis of the observed kernel.
The result generates the original hidden subgroup when the two Fourier supports are spanned. -/
theorem recover_wreath_generators (U : Subgroup (Wreath n)) (samples baseGenerators : Set (Wreath n))
    {ι : Type} (b : Module.Basis ι (ZMod 2) (sampleKernel samples))
    (hbase : Subgroup.closure baseGenerators = U ⊓ base n)
    (hspan : frequencySpan samples = fourierSupport U false ⊔ fourierSupport U true) :
    Subgroup.closure (baseGenerators ∪ Set.range (fun i => phiInv (b i : Vec n))) = U := by
  have hkernel := sample_kernel_eq_inter U samples hspan
  revert b
  rw [hkernel]
  intro b
  rw [Subgroup.closure_union, hbase, closure_basis_eq_subgroup]
  exact (lemma_4_1 U).symm

/-- Fraction of a uniform support that satisfies the equation for a proposed vector. -/
noncomputable def uniformConstraintMass (W : Submodule (ZMod 2) (Vec n)) (v : Vec n) : ℝ :=
  ((Finset.univ.filter (fun w : W => dot v w = 0)).card : ℝ) / Fintype.card W

/-- A uniform binary row accepts a candidate with probability one if the equation vanishes on the
support, and with probability one half otherwise. -/
theorem uniform_constraint_mass (W : Submodule (ZMod 2) (Vec n)) (v : Vec n) :
    uniformConstraintMass W v = if v ∈ orthV W then 1 else 1 / 2 := by
  have hcard : (0 : ℝ) < Fintype.card W := by exact_mod_cast Fintype.card_pos
  by_cases h : v ∈ orthV W
  · have hfilter : (Finset.univ.filter (fun w : W => dot v w = 0)) = Finset.univ := by
      ext w
      simp [h w w.2]
    simp [uniformConstraintMass, hfilter, h, ne_of_gt hcard]
  · have hw : ∃ w ∈ W, dot v w ≠ 0 := by
      by_contra! hall
      exact h fun w hw => hall w hw
    obtain ⟨w, hwW, hdot⟩ := exists_dot_one W v hw
    have hhalf := card_dot_zero_eq_one W v w hwW hdot
    have hpartition := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset W)) (p := fun w : W => dot v w = 0)
    have hcomplement : (Finset.univ.filter (fun w : W => ¬ dot v w = 0)) =
        Finset.univ.filter (fun w : W => dot v w = 1) := by
      ext u
      rcases zmod2_eq_zero_or_one (dot v u) with hzero | hone
      · simp [hzero]
      · simp [hone]
    rw [hcomplement, ← hhalf, Finset.card_univ] at hpartition
    have hsum := congrArg (fun m : ℕ => (m : ℝ)) hpartition
    push_cast at hsum
    rw [uniformConstraintMass, ite_eq_right h]
    apply (div_eq_iff (ne_of_gt hcard)).2
    linarith

/-- An incorrect candidate is missed by at least a quarter of the uniform mixture of the two
Fourier supports. A value passing every equation on both supports belongs to the common subgroup. -/
theorem mixed_fourier_false_acceptance (U : Subgroup (Wreath n)) (g : Wreath n)
    (hg : g ∉ U ⊓ conjSub U) :
    (uniformConstraintMass (fourierSupport U false) (phi g) +
      uniformConstraintMass (fourierSupport U true) (phi g)) / 2 ≤ 3 / 4 := by
  rw [uniform_constraint_mass, uniform_constraint_mass]
  have htest (s : Bool) :
      phi g ∈ orthV (fourierSupport U s) ↔ g ∈ (if s then conjSub U else U) := by
    rw [fourier_support_eq_image, ← Set.mem_preimage, ← phi_preimage_orth, perpSub_perpSub]
    rfl
  rw [htest false, htest true]
  change (ite (g ∈ U) (1 : ℝ) (1 / 2) +
    ite (g ∈ conjSub U) (1 : ℝ) (1 / 2)) / 2 ≤ 3 / 4
  by_cases hU : g ∈ U <;> by_cases hC : g ∈ conjSub U
  · exact (hg ⟨hU, hC⟩).elim
  · norm_num [hU, hC]
  · norm_num [hU, hC]
  · norm_num [hU, hC]

/-- A tagged Fourier draw chooses a side and then a vector on that side. The tag is ignored by
the kernel tests. -/
abbrev FourierDraw (U : Subgroup (Wreath n)) :=
  (fourierSupport U false) ⊕ (fourierSupport U true)

/-- The equally weighted mixture of the two uniform support laws. -/
noncomputable def mixedFourierLaw (U : Subgroup (Wreath n)) : FinDist (FourierDraw U) where
  prob := Sum.elim (fun _ => (1 / 2 : ℝ) / Fintype.card (fourierSupport U false))
    (fun _ => (1 / 2 : ℝ) / Fintype.card (fourierSupport U true))
  nonneg := by intro x; cases x <;> dsimp <;> positivity
  sum_one := by
    have h₀ : (Fintype.card (fourierSupport U false) : ℝ) ≠ 0 := by positivity
    have h₁ : (Fintype.card (fourierSupport U true) : ℝ) ≠ 0 := by positivity
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp
    ring

/-- The Fourier vector used by the postprocessor. -/
abbrev readFourierDraw (U : Subgroup (Wreath n)) (x : FourierDraw U) : Vec n :=
  x.elim Subtype.val Subtype.val

/-- The acceptance mass for one equation is the average of its acceptance on the two sides. -/
theorem mixed_fourier_constraint_mass (U : Subgroup (Wreath n)) (g : Wreath n) :
    (∑ x : FourierDraw U,
      if dot (phi g) (readFourierDraw U x) = 0 then (mixedFourierLaw U).prob x else 0) =
    (uniformConstraintMass (fourierSupport U false) (phi g) +
      uniformConstraintMass (fourierSupport U true) (phi g)) / 2 := by
  have side (W : Submodule (ZMod 2) (Vec n)) :
      (∑ w : W, if dot (phi g) w = 0 then (1 / 2 : ℝ) / Fintype.card W else 0) =
        uniformConstraintMass W (phi g) / 2 := by
    rw [← Finset.sum_filter]
    simp only [Finset.sum_const, nsmul_eq_mul, uniformConstraintMass]
    ring
  rw [Fintype.sum_sum_type]
  change (∑ w : fourierSupport U false, if dot (phi g) w = 0 then
      (1 / 2 : ℝ) / Fintype.card (fourierSupport U false) else 0) +
    (∑ w : fourierSupport U true, if dot (phi g) w = 0 then
      (1 / 2 : ℝ) / Fintype.card (fourierSupport U true) else 0) = _
  rw [side, side]
  ring

set_option maxHeartbeats 1000000 in
/-- With independent draws, the probability that some false group element passes all rows is at
most `|W_n| (3/4)^k`. This bound uses candidates in the ambient group and needs no maximal
subgroup count. -/
theorem mixed_fourier_failure_bound (U : Subgroup (Wreath n)) (k : ℕ) :
    (mixedFourierLaw U).probEvent (L := k)
      (fun xs => ∃ g : Wreath n, g ∉ U ⊓ conjSub U ∧
        ∀ i, dot (phi g) (readFourierDraw U (xs i)) = 0) ≤
    (2 : ℝ) ^ (2 * n + 1) * (3 / 4 : ℝ) ^ k := by
  let law := mixedFourierLaw U
  let E (g : Wreath n) (xs : Fin k → FourierDraw U) :=
    ∀ i, dot (phi g) (readFourierDraw U (xs i)) = 0
  have hm (g : Wreath n) (hg : g ∉ U ⊓ conjSub U) :
      law.probEvent (E g) ≤ (3 / 4 : ℝ) ^ k := by
    have heq : law.probEvent (E g) =
        (∑ x : FourierDraw U, if dot (phi g) (readFourierDraw U x) = 0
          then law.prob x else 0) ^ k := by
      have hx := law.expect_prod (L := k)
        (fun _ x => if dot (phi g) (readFourierDraw U x) = 0 then (1 : ℝ) else 0)
      simpa only [E, Fintype.prod_ite_zero, Finset.prod_const_one, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin, mul_ite, mul_one, mul_zero,
        FinDist.probEvent, Finset.sum_filter] using hx
    rw [heq]
    apply pow_le_pow_left₀
    · exact Finset.sum_nonneg fun x _ => ite_nonneg (law.nonneg x) (le_refl 0)
    · exact (mixed_fourier_constraint_mass U g).le.trans (mixed_fourier_false_acceptance U g hg)
  let S := Finset.univ.filter (fun g : Wreath n => g ∉ U ⊓ conjSub U)
  calc
    _ = law.probEvent (fun xs => ∃ g ∈ S, E g xs) := by
      congr 1
      funext xs
      simp [S, E]
    _ ≤ ∑ g ∈ S, law.probEvent (E g) := by
      simp only [FinDist.probEvent, Finset.sum_filter]
      rw [Finset.sum_comm]
      apply Finset.sum_le_sum
      intro xs _
      have hnn : 0 ≤ law.probOf xs := Finset.prod_nonneg fun i _ => law.nonneg (xs i)
      by_cases h : ∃ g ∈ S, E g xs
      · obtain ⟨g, hg, htest⟩ := h
        rw [ite_eq_left ⟨g, hg, htest⟩]
        calc
          law.probOf xs = (if E g xs then law.probOf xs else 0) := (ite_eq_left htest).symm
          _ ≤ ∑ y ∈ S, if E y xs then law.probOf xs else 0 :=
            Finset.single_le_sum
              (f := fun y => if E y xs then law.probOf xs else 0)
              (fun _ _ => ite_nonneg hnn (le_refl 0)) hg
      · rw [ite_eq_right h]
        exact Finset.sum_nonneg fun _ _ => ite_nonneg hnn (le_refl 0)
    _ ≤ ∑ _g ∈ S, (3 / 4 : ℝ) ^ k :=
      Finset.sum_le_sum fun g hg => hm g (Finset.mem_filter.mp hg).2
    _ ≤ _ := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      have hc : (S.card : ℝ) ≤ (2 : ℝ) ^ (2 * n + 1) := by
        exact_mod_cast ((Finset.card_le_univ S).trans_eq (card_wreath n))
      exact mul_le_mul_of_nonneg_right hc (by positivity)

/-- If the transcript has no false survivor, adjoining a basis of its kernel to the base
generators produces generators for the hidden subgroup. -/
theorem recover_wreath_generators_of_no_false_survivor
    (U : Subgroup (Wreath n)) {k : ℕ} (xs : Fin k → FourierDraw U)
    (baseGenerators : Set (Wreath n)) {ι : Type}
    (b : Module.Basis ι (ZMod 2)
      (sampleKernel (Set.range (fun i => phiInv (readFourierDraw U (xs i))))))
    (hbase : Subgroup.closure baseGenerators = U ⊓ base n)
    (hgood : ¬ ∃ g : Wreath n, g ∉ U ⊓ conjSub U ∧
      ∀ i, dot (phi g) (readFourierDraw U (xs i)) = 0) :
    Subgroup.closure (baseGenerators ∪ Set.range (fun i => phiInv (b i : Vec n))) = U := by
  let S := Set.range (fun i => phiInv (readFourierDraw U (xs i)))
  have hkernel : sampleKernel S = phiSub (U ⊓ conjSub U) := by
    apply SetLike.ext
    intro v
    obtain ⟨g, rfl⟩ := (phiEquiv n).surjective v
    change phi g ∈ sampleKernel S ↔ phi g ∈ phiSub (U ⊓ conjSub U)
    rw [mem_sample_kernel, mem_phiSub]
    constructor
    · intro h
      by_contra hg
      apply hgood
      refine ⟨g, hg, fun i => ?_⟩
      simpa only [phi_mu, phiInv_phi] using h _ ⟨i, rfl⟩
    · intro hg _ hy
      obtain ⟨i, rfl⟩ := hy
      rw [phi_mu, phiInv_phi]
      cases xs i with
      | inl w =>
        change dot (phi g) (w : Vec n) = 0
        have hw := w.2
        change (w : Vec n) ∈ (fourierSupport U false : Set (Vec n)) at hw
        rw [fourier_support_eq_image] at hw
        obtain ⟨y, hy, hyw⟩ := hw
        exact (congrArg (dot (phi g)) hyw).symm.trans
          ((phi_mu g y).symm.trans ((mu_comm g y).trans (hy g hg.1)))
      | inr w =>
        change dot (phi g) (w : Vec n) = 0
        have hw := w.2
        change (w : Vec n) ∈ (fourierSupport U true : Set (Vec n)) at hw
        rw [fourier_support_eq_image] at hw
        obtain ⟨y, hy, hyw⟩ := hw
        exact (congrArg (dot (phi g)) hyw).symm.trans
          ((phi_mu g y).symm.trans ((mu_comm g y).trans (hy g hg.2)))
  change Module.Basis ι (ZMod 2) (sampleKernel S) at b
  revert b
  rw [hkernel]
  intro b
  rw [Subgroup.closure_union, hbase, closure_basis_eq_subgroup]
  exact (lemma_4_1 U).symm

end Qatlib.Papers.NonabelianHSP98.MainResults
