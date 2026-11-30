/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.Instantaneous08.MainResults.FibreAverage
public import Qatlib.Papers.Instantaneous08.MainResults.ConstantAction.Codes
public import Qatlib.Papers.Instantaneous08.MainResults.ConstantAction.CodeWeight

/-! # Binary matroid representation invariance of directional bias

A representation may have redundant generator columns. Uniform coefficient vectors
induce the uniform law on the distinct codewords, and a row permutation preserves weights.
-/

@[expose] public section

open scoped BigOperators Matrix Classical

namespace Qatlib.Papers.Instantaneous08

open Qatlib.Papers.Instantaneous08.MainResults
open Qatlib.Papers.Instantaneous08.MainResults.ConstantAction
open Qatlib.Papers.Instantaneous08.MainResults.XProgram

/-- Distinct binary codewords in the column span of the representation. -/
noncomputable def codewords {n k : ℕ} (p : Fin k → F2Vec n) : Finset (F2Vec k) :=
  Finset.univ.image (rowDots p)

/-- Uniform random coefficients give uniform weight to every distinct codeword. -/
theorem uniform_code_average {n k : ℕ} (p : Fin k → F2Vec n) (f : F2Vec k → ℝ) :
    ((Fintype.card (F2Vec n) : ℝ))⁻¹ * ∑ a, f (rowDots p a) =
      ((codewords p).card : ℝ)⁻¹ * ∑ c ∈ codewords p, f c := by
  let K := (Finset.univ.filter (fun a : F2Vec n => rowDots p a = 0)).card
  have hf (c : F2Vec k) (hc : c ∈ codewords p) :
      (Finset.univ.filter (fun a : F2Vec n => rowDots p a = c)).card = K := by
    exact fibre_card_eq_of_mem_image p (by simpa [codewords] using hc)
  have hmap (a : F2Vec n) (_ : a ∈ Finset.univ) : rowDots p a ∈ codewords p :=
    Finset.mem_image_of_mem _ (Finset.mem_univ a)
  have hsum : (∑ a, f (rowDots p a)) = (K : ℝ) * ∑ c ∈ codewords p, f c := by
    rw [← Finset.sum_fiberwise_of_maps_to' hmap f, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro c hc
    rw [Finset.sum_const, nsmul_eq_mul, hf c hc]
  have hcard : Fintype.card (F2Vec n) = (codewords p).card * K := by
    calc
      _ = ∑ c ∈ codewords p, (Finset.univ.filter (fun a : F2Vec n => rowDots p a = c)).card := by
        simpa only [codewords, Finset.card_univ] using
          Finset.card_eq_sum_card_image (rowDots p) Finset.univ
      _ = _ := Finset.sum_const_nat hf
  have hKr : (K : ℝ) ≠ 0 := by
    have hK : 0 < K := Finset.card_pos.mpr ⟨0, by simp⟩
    exact_mod_cast hK.ne'
  have hCr : ((codewords p).card : ℝ) ≠ 0 := by
    have hC : 0 < (codewords p).card := Finset.card_pos.mpr ⟨rowDots p 0, hmap 0 (by simp)⟩
    exact_mod_cast hC.ne'
  rw [hsum, hcard, Nat.cast_mul]
  field_simp

/-- Enumerate the rows whose product with the direction equals one. -/
noncomputable def activeIndex {n k : ℕ} (p : Fin k → F2Vec n) (s : F2Vec n) :
    Fin (nSub p s) ≃ ↥(subRowSet p s) :=
  Fintype.equivOfCardEq (by rw [Fintype.card_fin, Fintype.card_coe]; rfl)

/-- The representation of the active submatroid of a constant-action program. -/
noncomputable def activeRows {n k : ℕ} (p : Fin k → F2Vec n) (s : F2Vec n) :
    Fin (nSub p s) → F2Vec n := fun i => p (activeIndex p s i).val

/-- The selected-row count is the Hamming weight in the active code. -/
theorem activeWeight_eq {n k : ℕ} (p : Fin k → F2Vec n) (s a : F2Vec n) :
    hw (rowDots (activeRows p s) a) = codeWeight p s a := by
  unfold hw codeWeight
  refine Finset.card_bij (fun i _ => (activeIndex p s i).val) ?_ ?_ ?_
  · intro i hi
    exact Finset.mem_filter.mpr ⟨(activeIndex p s i).prop, (Finset.mem_filter.mp hi).2⟩
  · intro i _ j _ h
    exact (activeIndex p s).injective (Subtype.ext h)
  · intro j hj
    obtain ⟨hm, hv⟩ := Finset.mem_filter.mp hj
    let i := (activeIndex p s).symm ⟨j, hm⟩
    have hi : activeIndex p s i = ⟨j, hm⟩ := (activeIndex p s).apply_symm_apply _
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, by
      simpa only [rowDots, activeRows, hi] using hv⟩, congrArg Subtype.val hi⟩

/-- Theorem 1 averaged over distinct active codewords, including rank-deficient generators. -/
theorem bias_eq_active_code_average {n k : ℕ} (p : Fin k → F2Vec n) (s : F2Vec n) (θ : ℝ) :
    (∑ x : F2Vec n, if dot x s = 0 then prob p (fun _ => θ) x else 0) =
      ((codewords (activeRows p s)).card : ℝ)⁻¹ * ∑ c ∈ codewords (activeRows p s),
        Real.cos (θ * ((nSub p s : ℝ) - 2 * (hw c : ℝ))) ^ 2 := by
  rw [bias_eq_codeWeight]
  simp_rw [← activeWeight_eq p s]
  exact uniform_code_average (activeRows p s)
    (fun c => Real.cos (θ * ((nSub p s : ℝ) - 2 * (hw c : ℝ))) ^ 2)

/-- Relabel the rows, and hence the coordinates, by a bijection. -/
def relabelWord {k l : ℕ} (e : Fin l ≃ Fin k) : F2Vec k ≃ F2Vec l where
  toFun c i := c (e i)
  invFun c i := c (e.symm i)
  left_inv c := by funext i; simp
  right_inv c := by funext i; simp

/-- Row relabeling preserves the Hamming weight. -/
theorem relabelWord_hw {k l : ℕ} (e : Fin l ≃ Fin k) (c : F2Vec k) :
    hw (relabelWord e c) = hw c := by
  unfold hw
  refine Finset.card_bij (fun i _ => e i) ?_ (fun _ _ _ _ h => e.injective h) ?_
  · intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
  · intro j hj
    refine ⟨e.symm j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.apply_symm_apply j⟩
    change c (e (e.symm j)) = 1
    rw [e.apply_symm_apply]
    exact (Finset.mem_filter.mp hj).2

/-- The column span changes only by the matching coordinate permutation. -/
theorem codewords_relabel {n k l : ℕ} (p : Fin k → F2Vec n) (e : Fin l ≃ Fin k) :
    codewords (p ∘ e) = (codewords p).map (relabelWord e).toEmbedding := by
  ext c
  simp only [codewords, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_map]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨rowDots p a, ⟨a, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
    exact ⟨a, rfl⟩

/-- Columns that are linear combinations of another representation produce a subcode. -/
theorem codewords_mul_subset {n m k : ℕ} (P : Matrix (Fin k) (Fin n) (ZMod 2))
    (C : Matrix (Fin n) (Fin m) (ZMod 2)) : codewords (P * C) ⊆ codewords P := by
  intro c hc
  obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hc
  refine Finset.mem_image.mpr ⟨C *ᵥ a, Finset.mem_univ _, ?_⟩
  change P *ᵥ (C *ᵥ a) = (P * C) *ᵥ a
  exact Matrix.mulVec_mulVec a P C

/-- Definition 3 expressed via row relabeling and mutual column generation. -/
def sameMatroid {n m k l : ℕ} (P : Matrix (Fin k) (Fin n) (ZMod 2))
    (Q : Matrix (Fin l) (Fin m) (ZMod 2)) : Prop :=
  ∃ (e : Fin l ≃ Fin k) (C : Matrix (Fin n) (Fin m) (ZMod 2))
    (D : Matrix (Fin m) (Fin n) (ZMod 2)),
    Q = Matrix.of (P ∘ e) * C ∧ Matrix.of (P ∘ e) = Q * D

/-- Equivalent representations give the same code up to their row relabeling. -/
theorem sameMatroid_codewords {n m k l : ℕ} (P : Fin k → F2Vec n) (Q : Fin l → F2Vec m)
    (h : sameMatroid P Q) : ∃ e : Fin l ≃ Fin k,
      codewords Q = (codewords P).map (relabelWord e).toEmbedding := by
  obtain ⟨e, C, D, hQ, hP⟩ := h
  refine ⟨e, ?_⟩
  rw [← codewords_relabel P e]
  apply Finset.Subset.antisymm
  · have hsub := codewords_mul_subset (Matrix.of (P ∘ e)) C
    rw [← hQ] at hsub
    exact hsub
  · have hsub := codewords_mul_subset Q D
    rw [← hP] at hsub
    exact hsub

private theorem matrixFactor_of_codewords_subset {n m k : ℕ}
    (P : Matrix (Fin k) (Fin n) (ZMod 2)) (Q : Matrix (Fin k) (Fin m) (ZMod 2))
    (h : codewords Q ⊆ codewords P) : ∃ C : Matrix (Fin n) (Fin m) (ZMod 2), Q = P * C := by
  have hcol (j : Fin m) : (fun i => Q i j) ∈ codewords Q := by
    refine Finset.mem_image.mpr ⟨Pi.single j 1, Finset.mem_univ _, ?_⟩
    funext i
    simp [rowDots, dot, dotProduct, Pi.single_apply, mul_ite]
  have hcoef (j : Fin m) : ∃ a : F2Vec n, rowDots P a = fun i => Q i j := by
    simpa [codewords] using h (hcol j)
  choose a ha using hcoef
  refine ⟨fun i j => a j i, ?_⟩
  ext i j
  exact (congrFun (ha j) i).symm

/-- Equality of relabeled column spans is equivalent to mutual column generation. -/
theorem sameMatroid_iff_codewords_relabel {n m k l : ℕ}
    (P : Fin k → F2Vec n) (Q : Fin l → F2Vec m) :
    sameMatroid P Q ↔ ∃ e : Fin l ≃ Fin k,
      codewords Q = (codewords P).map (relabelWord e).toEmbedding := by
  refine ⟨sameMatroid_codewords P Q, ?_⟩
  rintro ⟨e, he⟩
  rw [← codewords_relabel P e] at he
  obtain ⟨C, hC⟩ := matrixFactor_of_codewords_subset (Matrix.of (P ∘ e)) Q he.le
  obtain ⟨D, hD⟩ := matrixFactor_of_codewords_subset Q (Matrix.of (P ∘ e)) he.symm.le
  exact ⟨e, C, D, hC, hD⟩

/-- The bivariate weight enumerator, evaluated in an arbitrary commutative semiring. -/
noncomputable def codeWEP {R : Type*} [CommSemiring R] {n k : ℕ} (P : Fin k → F2Vec n)
    (x y : R) : R := ∑ c ∈ codewords P, x ^ hw c * y ^ (k - hw c)

/-- The weight enumerator of Definition 4 depends only on the binary matroid. -/
theorem codeWEP_matroid_invariant {R : Type*} [CommSemiring R] {n m k l : ℕ}
    (P : Fin k → F2Vec n) (Q : Fin l → F2Vec m) (h : sameMatroid P Q) (x y : R) :
    codeWEP P x y = codeWEP Q x y := by
  obtain ⟨e, he⟩ := sameMatroid_codewords P Q h
  have hk : l = k := by simpa using Fintype.card_congr e
  unfold codeWEP
  rw [he, Finset.sum_map]
  apply Finset.sum_congr rfl
  intro c _
  rw [show (relabelWord e).toEmbedding c = relabelWord e c from rfl, relabelWord_hw, hk]

/-- Constant-action directional bias is invariant under changing the active matroid representation. -/
theorem directional_bias_matroid_invariant {n m k l : ℕ} (p : Fin k → F2Vec n) (s : F2Vec n)
    (q : Fin l → F2Vec m) (t : F2Vec m) (θ : ℝ)
    (h : sameMatroid (activeRows p s) (activeRows q t)) :
    (∑ x : F2Vec n, if dot x s = 0 then prob p (fun _ => θ) x else 0) =
      (∑ x : F2Vec m, if dot x t = 0 then prob q (fun _ => θ) x else 0) := by
  rw [bias_eq_active_code_average, bias_eq_active_code_average]
  obtain ⟨e, he⟩ := sameMatroid_codewords (activeRows p s) (activeRows q t) h
  have hk : nSub q t = nSub p s := by simpa using Fintype.card_congr e
  rw [he, Finset.card_map, Finset.sum_map]
  congr 1
  apply Finset.sum_congr rfl
  intro c _
  rw [show (relabelWord e).toEmbedding c = relabelWord e c from rfl, relabelWord_hw, hk]

end Qatlib.Papers.Instantaneous08
