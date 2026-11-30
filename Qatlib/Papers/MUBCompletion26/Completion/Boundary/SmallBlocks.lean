/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.MUBCompletion26.SchemeFinite.BoundaryIsolation.BoundaryEquations
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

@[expose] public section

set_option backward.isDefEq.respectTransparency false

/-!
# Small blocks and the support bound of Lemma 3.2

Source: Hao-Yu Sun, *Mutually unbiased bases: common states, completion, and extension
obstructions*, fixed arXiv:2610.12180v1, Lemma 3.2, pp. 11–12
(<https://arxiv.org/abs/2610.12180v1>).

Under the middle-minor hypothesis, the two columns of every positional
`3 × 2` block and the two rows of every `2 × 3` block are independent.
For nonzero `x = C y` the support sizes sum to at least six, with equality
restricted to the ordered pairs `(4, 2)` and `(2, 4)`.

## Main statements

* `three_two_column_independent`, `two_three_row_independent`: the rank statement
  for positional `3 × 2` and `2 × 3` blocks.
* `support_card_add_ge`: `|supp (C y)| + |supp y| ≥ 6` for `y ≠ 0` with `C y ≠ 0`.
* `support_eq_cases`: in the equality case the support sizes are `(4, 2)` or `(2, 4)`.

The proof adjoins a third row or column (invertible by the middle-minor hypothesis)
and runs four support cases; the case `|supp x| = 1` uses `y = Cᴴ x` together
with `Cᴴ C = 1` from flat unitarity.
-/

open Matrix
open scoped Matrix BigOperators

set_option autoImplicit false

namespace Qatlib.Papers.MUBCompletion26.Completion.Boundary

open Qatlib.Papers.MUBCompletion26.SchemeFinite.BoundaryIsolation

noncomputable section

/-! ## Enumerating a finite index set -/

/-- The indexing equivalence of a `Finset (Fin 6)` of cardinality `n` with `Fin n`. -/
def enumEquiv (s : Finset (Fin 6)) {n : ℕ} (h : s.card = n) : ↥s ≃ Fin n :=
  (Fintype.equivFin ↥s).trans (finCongr (by rw [Fintype.card_coe]; exact h))

/-- Enumerate a `Finset (Fin 6)` of cardinality `n` by `Fin n`. -/
def enum (s : Finset (Fin 6)) {n : ℕ} (h : s.card = n) (k : Fin n) : ↥s :=
  (enumEquiv s h).symm k

/-- The enumeration of a finite index set is injective. -/
theorem enum_injective (s : Finset (Fin 6)) {n : ℕ} (h : s.card = n) :
    Function.Injective (enum s h) := fun _ _ hab => (enumEquiv s h).symm.injective hab

/-- The `k`-th point of `s` lies in `s`. -/
theorem enum_mem (s : Finset (Fin 6)) {n : ℕ} (h : s.card = n) (k : Fin n) :
    ((enum s h k : ↥s) : Fin 6) ∈ s := (enum s h k).2

/-- Every point of `s` occurs in its enumeration. -/
theorem exists_enum_eq (s : Finset (Fin 6)) {n : ℕ} (h : s.card = n) {l : Fin 6}
    (hl : l ∈ s) : ∃ k : Fin n, ((enum s h k : ↥s) : Fin 6) = l := by
  refine ⟨(enumEquiv s h) ⟨l, hl⟩, ?_⟩
  simp [enum]

/-- If `f : Fin n → Fin 6` enumerates the support of `y`, a sum only sees the
indexed terms. -/
theorem sum_eq_of_support {y g : Fin 6 → ℂ} {n : ℕ} {f : Fin n → Fin 6}
    (hf : Function.Injective f) (hcover : ∀ l, y l ≠ 0 → ∃ k, f k = l) :
    (∑ l, g l * y l) = ∑ k : Fin n, g (f k) * y (f k) := by
  classical
  have hsplit := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin 6)))
    (p := fun l => l ∈ Finset.univ.image f) (f := fun l => g l * y l)
  have hzero : Finset.sum (Finset.univ.filter (fun l => l ∉ Finset.univ.image f))
      (fun l => g l * y l) = 0 := by
    apply Finset.sum_eq_zero
    intro l hl
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
    have hy : y l = 0 := by
      by_contra hne
      obtain ⟨k, hk⟩ := hcover l hne
      exact hl (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, hk⟩)
    simp [hy]
  have himg : Finset.sum (Finset.univ.filter (fun l => l ∈ Finset.univ.image f))
      (fun l => g l * y l) = ∑ k : Fin n, g (f k) * y (f k) := by
    have hset : Finset.univ.filter (fun l => l ∈ Finset.univ.image f) = Finset.univ.image f := by
      ext l; simp
    rw [hset, Finset.sum_image]
    intro a _ b _ hab
    exact hf hab
  rw [← hsplit, hzero, himg, add_zero]

/-! ## Column/row rank of `3 × 2` and `2 × 3` blocks -/

/-- Lemma 3.2, first sentence (column part): every `3 × 2` positional submatrix
has linearly independent columns. -/
theorem three_two_column_independent (C : Matrix (Fin 6) (Fin 6) ℂ)
    (h3 : MiddleMinorsNonzero C) (e : Fin 3 → Fin 6) (he : Function.Injective e)
    {j₁ j₂ : Fin 6} (hj : j₁ ≠ j₂) (a b : ℂ)
    (h : ∀ k : Fin 3, a * C (e k) j₁ + b * C (e k) j₂ = 0) : a = 0 ∧ b = 0 := by
  classical
  obtain ⟨j₃, hj₁, hj₂⟩ : ∃ j₃ : Fin 6, j₃ ≠ j₁ ∧ j₃ ≠ j₂ := by
    have hc : ({j₁, j₂} : Finset (Fin 6)).card < (Finset.univ : Finset (Fin 6)).card := by
      rw [Finset.card_pair hj, Finset.card_univ, Fintype.card_fin]; norm_num
    obtain ⟨j₃, -, hj₃⟩ := Finset.exists_mem_notMem_of_card_lt_card hc
    exact ⟨j₃, fun hh => hj₃ (by simp [hh]), fun hh => hj₃ (by simp [hh])⟩
  let f : Fin 3 → Fin 6 := fun l => if l = 0 then j₁ else if l = 1 then j₂ else j₃
  have hf : Function.Injective f := by
    intro x y hxy
    fin_cases x <;> fin_cases y <;> simp_all [f]
  have hdet : (block3 C e f).det ≠ 0 := h3 e f he hf
  let v : Fin 3 → ℂ := fun l => if l = 0 then a else if l = 1 then b else 0
  have hv : block3 C e f *ᵥ v = 0 := by
    funext k
    fin_cases k
    · simpa [block3, Matrix.mulVec, dotProduct, Fin.sum_univ_three, f, v, mul_comm] using h 0
    · simpa [block3, Matrix.mulVec, dotProduct, Fin.sum_univ_three, f, v, mul_comm] using h 1
    · simpa [block3, Matrix.mulVec, dotProduct, Fin.sum_univ_three, f, v, mul_comm] using h 2
  have hzero := Matrix.eq_zero_of_mulVec_eq_zero hdet hv
  exact ⟨by simpa [v] using congrFun hzero 0, by simpa [v] using congrFun hzero 1⟩

/-- Lemma 3.2, first sentence (row part): every `2 × 3` positional submatrix has
linearly independent rows. -/
theorem two_three_row_independent (C : Matrix (Fin 6) (Fin 6) ℂ)
    (h3 : MiddleMinorsNonzero C) (f : Fin 3 → Fin 6) (hf : Function.Injective f)
    {i₁ i₂ : Fin 6} (hi : i₁ ≠ i₂) (a b : ℂ)
    (h : ∀ k : Fin 3, a * C i₁ (f k) + b * C i₂ (f k) = 0) : a = 0 ∧ b = 0 := by
  classical
  obtain ⟨i₃, hi₁, hi₂⟩ : ∃ i₃ : Fin 6, i₃ ≠ i₁ ∧ i₃ ≠ i₂ := by
    have hc : ({i₁, i₂} : Finset (Fin 6)).card < (Finset.univ : Finset (Fin 6)).card := by
      rw [Finset.card_pair hi, Finset.card_univ, Fintype.card_fin]; norm_num
    obtain ⟨i₃, -, hi₃⟩ := Finset.exists_mem_notMem_of_card_lt_card hc
    exact ⟨i₃, fun hh => hi₃ (by simp [hh]), fun hh => hi₃ (by simp [hh])⟩
  let e : Fin 3 → Fin 6 := fun l => if l = 0 then i₁ else if l = 1 then i₂ else i₃
  have he : Function.Injective e := by
    intro x y hxy
    fin_cases x <;> fin_cases y <;> simp_all [e]
  have hdet : (block3 C e f).det ≠ 0 := h3 e f he hf
  have hdetT : ((block3 C e f)ᵀ).det ≠ 0 := by rwa [Matrix.det_transpose]
  let v : Fin 3 → ℂ := fun l => if l = 0 then a else if l = 1 then b else 0
  have hv : (block3 C e f)ᵀ *ᵥ v = 0 := by
    funext k
    fin_cases k
    · simpa [block3, Matrix.mulVec, dotProduct, Fin.sum_univ_three, e, v, mul_comm] using h 0
    · simpa [block3, Matrix.mulVec, dotProduct, Fin.sum_univ_three, e, v, mul_comm] using h 1
    · simpa [block3, Matrix.mulVec, dotProduct, Fin.sum_univ_three, e, v, mul_comm] using h 2
  have hzero := Matrix.eq_zero_of_mulVec_eq_zero hdetT hv
  exact ⟨by simpa [v] using congrFun hzero 0, by simpa [v] using congrFun hzero 1⟩

/-! ## The support bound -/

/-- Support of a vector: the set of indices with a nonzero coordinate. -/
def support (v : Vec) : Finset (Fin 6) := Finset.univ.filter (fun i => v i ≠ 0)

/-- Membership in the support is equivalent to a nonzero coordinate. -/
theorem mem_support {v : Vec} {i : Fin 6} : i ∈ support v ↔ v i ≠ 0 := by
  simp [support]

/-- `C` has no zero entries when it is flat unitary. -/
theorem entry_ne_zero (C : Matrix (Fin 6) (Fin 6) ℂ) (hflat : FlatUnitary C)
    (i j : Fin 6) : C i j ≠ 0 := by
  have h := hflat.1 i j
  intro hz
  rw [hz, norm_zero] at h
  norm_num at h

/-- The zero set of `x` has cardinality `6 - #(supp x)`. -/
theorem card_zeroSet (x : Vec) :
    (Finset.univ.filter (fun i : Fin 6 => x i = 0)).card = 6 - (support x).card := by
  have hsupp : Finset.univ.filter (fun i : Fin 6 => x i = 0) = Finset.univ \ support x := by
    ext i
    simp [support]
  rw [hsupp, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
    Fintype.card_fin]

/-! The four support cases of the paper's proof. -/

/-- If `y` is supported at one coordinate, then `x = C y` is supported everywhere
(every entry of `C` is nonzero). -/
private theorem support_d_one (C : Matrix (Fin 6) (Fin 6) ℂ) (hflat : FlatUnitary C)
    {y x : Vec} (hxy : x = C *ᵥ y) (hd : (support y).card = 1) :
    (support x).card = 6 := by
  classical
  have hCne := entry_ne_zero C hflat
  obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hd
  have hyj : y j ≠ 0 := by
    have : j ∈ support y := by rw [hj]; exact Finset.mem_singleton_self j
    simpa [support] using this
  have hall : ∀ i, x i ≠ 0 := by
    intro i
    rw [hxy, Matrix.mulVec, dotProduct]
    have hsingle : (∑ l, C i l * y l) = C i j * y j := by
      refine Finset.sum_eq_single j ?_ ?_
      · intro l _ hl
        have : l ∉ support y := by rw [hj]; simp [hl]
        simp [support] at this
        simp [this]
      · intro hnot
        simp at hnot
    rw [hsingle]
    exact mul_ne_zero (hCne i j) hyj
  have hxuniv : support x = Finset.univ := Finset.eq_univ_of_forall (fun i => by
    simpa [support] using hall i)
  rw [hxuniv, Finset.card_univ, Fintype.card_fin]

/-- If `#(supp y) = 2` and `#(supp x) ≤ 3`, then three zero rows and the two support
columns form a singular `3 × 2` block. -/
private theorem support_d_two (C : Matrix (Fin 6) (Fin 6) ℂ) (h3 : MiddleMinorsNonzero C)
    {y x : Vec} (hxy : x = C *ᵥ y) (hd : (support y).card = 2) :
    4 ≤ (support x).card := by
  classical
  by_contra hlt
  have hlt3 : (support x).card ≤ 3 := by omega
  have hcard : 3 ≤ (Finset.univ.filter (fun i : Fin 6 => x i = 0)).card := by
    rw [card_zeroSet]; omega
  obtain ⟨t, ht_sub, ht_card⟩ := Finset.exists_subset_card_eq hcard
  set e : Fin 3 → Fin 6 := fun k => ((enum t ht_card k : ↥t) : Fin 6) with hedef
  have het : Function.Injective e := by
    intro p q hpq
    exact enum_injective t ht_card (Subtype.ext hpq)
  set f : Fin 2 → Fin 6 := fun k => ((enum (support y) hd k : ↥(support y)) : Fin 6) with hfdef
  have hf : Function.Injective f := by
    intro p q hpq
    exact enum_injective (support y) hd (Subtype.ext hpq)
  have hcover : ∀ l, y l ≠ 0 → ∃ k : Fin 2, f k = l := by
    intro l hl
    have hmem : l ∈ support y := by simpa [support] using hl
    obtain ⟨k, hk⟩ := exists_enum_eq (support y) hd hmem
    exact ⟨k, by simpa [f] using hk⟩
  have hkey : ∀ k : Fin 3, y (f 0) * C (e k) (f 0) + y (f 1) * C (e k) (f 1) = 0 := by
    intro k
    have hk1 : e k ∈ t := by simp [e]
    have hk2 : x (e k) = 0 := by
      have := ht_sub hk1
      simpa using this
    have hsum : (∑ l, C (e k) l * y l)
        = C (e k) (f 0) * y (f 0) + C (e k) (f 1) * y (f 1) := by
      have h := sum_eq_of_support (n := 2) (y := y) (g := fun l => C (e k) l) hf hcover
      simpa [Fin.sum_univ_two] using h
    rw [hxy, Matrix.mulVec, dotProduct] at hk2
    rw [hsum] at hk2
    linear_combination hk2
  have hff : f 0 ≠ f 1 := fun hff => absurd (hf hff) (by decide)
  have hcol := three_two_column_independent C h3 e het (j₁ := f 0) (j₂ := f 1) hff
    (y (f 0)) (y (f 1)) (by intro k; linear_combination hkey k)
  have h0ne : y (f 0) ≠ 0 := by
    have hmem : f 0 ∈ support y := by
      have := enum_mem (support y) hd 0
      exact this
    exact mem_support.mp hmem
  exact h0ne hcol.1

/-- If `#(supp y) = 3` and `#(supp x) ≤ 3`, then three zero rows and the three
support columns form a singular `3 × 3` block. -/
private theorem support_d_three (C : Matrix (Fin 6) (Fin 6) ℂ) (h3 : MiddleMinorsNonzero C)
    {y x : Vec} (hxy : x = C *ᵥ y) (hd : (support y).card = 3) :
    4 ≤ (support x).card := by
  classical
  by_contra hlt
  have hlt3 : (support x).card ≤ 3 := by omega
  have hcard : 3 ≤ (Finset.univ.filter (fun i : Fin 6 => x i = 0)).card := by
    rw [card_zeroSet]; omega
  obtain ⟨t, ht_sub, ht_card⟩ := Finset.exists_subset_card_eq hcard
  set e : Fin 3 → Fin 6 := fun k => ((enum t ht_card k : ↥t) : Fin 6) with hedef
  have he : Function.Injective e := by
    intro p q hpq
    exact enum_injective t ht_card (Subtype.ext hpq)
  set f : Fin 3 → Fin 6 := fun k => ((enum (support y) hd k : ↥(support y)) : Fin 6) with hfdef
  have hf : Function.Injective f := by
    intro p q hpq
    exact enum_injective (support y) hd (Subtype.ext hpq)
  have hcover : ∀ l, y l ≠ 0 → ∃ k : Fin 3, f k = l := by
    intro l hl
    have hmem : l ∈ support y := by simpa [support] using hl
    obtain ⟨k, hk⟩ := exists_enum_eq (support y) hd hmem
    exact ⟨k, by simpa [f] using hk⟩
  let w : Fin 3 → ℂ := fun k => y (f k)
  have hw : w ≠ 0 := by
    intro hw0
    have hz : y (f 0) = 0 := by simpa [w] using congrFun hw0 0
    have hmem : y (f 0) ≠ 0 := by
      have hmem' : f 0 ∈ support y := by
        have := enum_mem (support y) hd 0
        exact this
      exact mem_support.mp hmem'
    exact hmem hz
  have hkill : block3 C e f *ᵥ w = 0 := by
    funext k
    have hk1 : e k ∈ t := by simp [e]
    have hk2 : x (e k) = 0 := by
      have := ht_sub hk1
      simpa using this
    have hsum : (∑ l, C (e k) l * y l) = ∑ q : Fin 3, C (e k) (f q) * y (f q) :=
      sum_eq_of_support (y := y) (g := fun l => C (e k) l) hf hcover
    rw [hxy, Matrix.mulVec, dotProduct] at hk2
    rw [hsum] at hk2
    rw [Matrix.mulVec, dotProduct]
    simpa [block3, w] using hk2
  have hdet : (block3 C e f).det ≠ 0 := h3 e f he hf
  exact hw (Matrix.eq_zero_of_mulVec_eq_zero hdet hkill)

/-- If `x` is supported at one coordinate, then `y = C* x` is supported
everywhere, using `C* C = 1`. -/
private theorem support_a_one (C : Matrix (Fin 6) (Fin 6) ℂ) (hflat : FlatUnitary C)
    {y x : Vec} (hxy : x = C *ᵥ y) (ha : (support x).card = 1) :
    (support y).card = 6 := by
  classical
  have hCne := entry_ne_zero C hflat
  obtain ⟨i, hi⟩ := Finset.card_eq_one.mp ha
  have hxi : x i ≠ 0 := by
    have : i ∈ support x := by rw [hi]; exact Finset.mem_singleton_self i
    simpa [support] using this
  have hyx : y = Cᴴ *ᵥ x := by
    rw [hxy, Matrix.mulVec_mulVec, hflat.2, Matrix.one_mulVec]
  have hyall : ∀ l, y l ≠ 0 := by
    intro l
    rw [hyx, Matrix.mulVec, dotProduct]
    have hsingle : (∑ m, (Cᴴ) l m * x m) = (Cᴴ) l i * x i := by
      refine Finset.sum_eq_single i ?_ ?_
      · intro m _ hm
        have hz : x m = 0 := by
          have : m ∉ support x := by rw [hi]; simp [hm]
          simpa [support] using this
        simp [hz]
      · intro hnot
        simp at hnot
    rw [hsingle]
    refine mul_ne_zero ?_ hxi
    simp only [Matrix.conjTranspose_apply]
    exact star_ne_zero.mpr (hCne i l)
  have hyuniv : support y = Finset.univ := Finset.eq_univ_of_forall (fun l => by
    simpa [support] using hyall l)
  rw [hyuniv, Finset.card_univ, Fintype.card_fin]

/-! ## The two conclusions -/

/-- Lemma 3.2, support inequality: for `x = C y ≠ 0` the supports satisfy
`#(supp x) + #(supp y) ≥ 6` (arXiv:2610.12180v1, p. 12). -/
theorem support_card_add_ge (C : Matrix (Fin 6) (Fin 6) ℂ) (hflat : FlatUnitary C)
    (h3 : MiddleMinorsNonzero C) (y : Vec) (hy : y ≠ 0) (hx : C *ᵥ y ≠ 0) :
    6 ≤ (support (C *ᵥ y)).card + (support y).card := by
  classical
  have hdpos : 0 < (support y).card := Finset.card_pos.mpr (by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    apply hy
    funext i
    have : i ∉ support y := by rw [hemp]; exact Finset.notMem_empty i
    simpa [support] using this)
  by_cases hd1 : (support y).card = 1
  · have h := support_d_one C hflat (y := y) (x := C *ᵥ y) rfl hd1
    omega
  · have hd2le : 2 ≤ (support y).card := by omega
    by_cases hd2 : (support y).card = 2
    · have h := support_d_two C h3 (y := y) (x := C *ᵥ y) rfl hd2
      omega
    · have hd3le : 3 ≤ (support y).card := by omega
      by_cases hd3 : (support y).card = 3
      · have h := support_d_three C h3 (y := y) (x := C *ᵥ y) rfl hd3
        omega
      · have hd4le : 4 ≤ (support y).card := by omega
        by_cases ha1 : (support (C *ᵥ y)).card = 1
        · have h := support_a_one C hflat (y := y) (x := C *ᵥ y) rfl ha1
          omega
        · have ha2le : 2 ≤ (support (C *ᵥ y)).card := by
            have hpos : 0 < (support (C *ᵥ y)).card := Finset.card_pos.mpr (by
              rw [Finset.nonempty_iff_ne_empty]
              intro hemp
              apply hx
              funext i
              have : i ∉ support (C *ᵥ y) := by rw [hemp]; exact Finset.notMem_empty i
              simpa [support] using this)
            omega
          omega

/-- Lemma 3.2, equality case: if `#(supp x) + #(supp y) = 6` for `x = C y ≠ 0`,
then the support sizes are `(4, 2)` or `(2, 4)` (arXiv:2610.12180v1, p. 12). -/
theorem support_eq_cases (C : Matrix (Fin 6) (Fin 6) ℂ) (hflat : FlatUnitary C)
    (h3 : MiddleMinorsNonzero C) (y : Vec) (hy : y ≠ 0) (hx : C *ᵥ y ≠ 0)
    (hsum : (support (C *ᵥ y)).card + (support y).card = 6) :
    ((support (C *ᵥ y)).card = 4 ∧ (support y).card = 2) ∨
      ((support (C *ᵥ y)).card = 2 ∧ (support y).card = 4) := by
  classical
  have hdpos : 0 < (support y).card := Finset.card_pos.mpr (by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    apply hy
    funext i
    have : i ∉ support y := by rw [hemp]; exact Finset.notMem_empty i
    simpa [support] using this)
  have hapos : 0 < (support (C *ᵥ y)).card := Finset.card_pos.mpr (by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    apply hx
    funext i
    have : i ∉ support (C *ᵥ y) := by rw [hemp]; exact Finset.notMem_empty i
    simpa [support] using this)
  by_cases hd1 : (support y).card = 1
  · have h := support_d_one C hflat (y := y) (x := C *ᵥ y) rfl hd1
    omega
  · have hd2le : 2 ≤ (support y).card := by omega
    by_cases hd2 : (support y).card = 2
    · left
      exact ⟨by omega, hd2⟩
    · have hd3le : 3 ≤ (support y).card := by omega
      by_cases hd3 : (support y).card = 3
      · have h := support_d_three C h3 (y := y) (x := C *ᵥ y) rfl hd3
        omega
      · have hd4le : 4 ≤ (support y).card := by omega
        by_cases ha1 : (support (C *ᵥ y)).card = 1
        · have h := support_a_one C hflat (y := y) (x := C *ᵥ y) rfl ha1
          omega
        · have ha2le : 2 ≤ (support (C *ᵥ y)).card := by omega
          right
          exact ⟨by omega, by omega⟩

end

end Qatlib.Papers.MUBCompletion26.Completion.Boundary
