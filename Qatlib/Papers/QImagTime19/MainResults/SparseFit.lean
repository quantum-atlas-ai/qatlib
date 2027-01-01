/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.PauliProducts
public import Qatlib.Papers.QImagTime19.MainResults.FitDirection

/-!
# Tomography for p-local candidate generators

The cost discussion on p. 2 of arXiv:1901.07653v3 restricts the
generator in Eq. (4) to words of weight at most p. We count actual
Pauli observables sufficient for Eq. (5), retaining all pair products
and the cost of the local Hamiltonian expansion. No independence,
geometric incidence, grouped settings or shot budget is assumed.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.SparseFit

open Matrix PauliWords PauliProducts RealFit FitDirection

variable {d p : ℕ}

/-- Positions with a nonidentity letter in a Pauli word. -/
def support (w : Word d) : Finset (Fin d) := Finset.univ.filter fun i => w i ≠ 0

/-- A candidate family of weight at most p per word. -/
def Sparse (p : ℕ) (W : Finset (Word d)) : Prop := ∀ w ∈ W, (support w).card ≤ p

private theorem pack {w : Word d} (h : (support w).card ≤ p) :
    ∃ s : Fin p → Option (Fin d × Fin 4),
      ∀ i x, (∃ j, s j = some (i,x)) ↔ w i ≠ 0 ∧ w i = x := by
  let f : ↥(support w) ↪ Fin p := (Fintype.equivFin _).toEmbedding.trans
    (Fin.castLEEmb (by simpa using h))
  let g : ↥(support w) → Option (Fin d × Fin 4) := fun i => some (i.val,w i.val)
  let s := Function.extend f g (fun _ => none)
  have he (i : ↥(support w)) : s (f i) = some (i.val,w i.val) :=
    f.injective.extend_apply _ _ _
  refine ⟨s, ?_⟩
  intro i x
  constructor
  · rintro ⟨j,hj⟩
    by_cases hr : ∃ a, f a = j
    · obtain ⟨a,rfl⟩ := hr
      rw [he] at hj
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj hj)
      exact ⟨(Finset.mem_filter.mp a.property).2,rfl⟩
    · rw [show s j = none from Function.extend_apply' _ _ _ hr] at hj
      contradiction
  · rintro ⟨hi,rfl⟩
    let a : ↥(support w) := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
    exact ⟨f a,he a⟩

/-- Padding unused slots gives a polynomial count even for sparse
families with no specified ordering of their supports. -/
theorem choices {W : Finset (Word d)} (h : Sparse p W) : W.card ≤ (d * 4 + 1)^p := by
  choose s hs using fun w : ↥W => pack (h w w.property)
  have hi : Function.Injective s := by
    intro u v he
    apply Subtype.ext
    funext i
    have ha (x : Fin 4) : (u.val i ≠ 0 ∧ u.val i = x) ↔ (v.val i ≠ 0 ∧ v.val i = x) := by
      rw [← hs u, ← hs v, he]
    by_cases hu : u.val i = 0
    · by_contra hn
      have hv : v.val i ≠ 0 := fun hz => hn (hu.trans hz.symm)
      exact ((ha _).mpr ⟨hv,rfl⟩).1 hu
    · exact ((ha _).mp ⟨hu,rfl⟩).2.symm
  simpa [Fintype.card_fun] using Fintype.card_le_of_injective s hi

/-- Actual request labels for the Gram and Hamiltonian products.
Repeated words and phase factors do not require new observables. -/
def requests (W B : Finset (Word d)) : Finset (Word d) :=
  ((insert 0 W) ×ˢ (W ∪ B)).image fun e => combine e.1 e.2

/-- All pair products and the Hamiltonian expectation are covered.
The second factor includes B, the supplied expansion of the term. -/
theorem request_count (W B : Finset (Word d)) :
    (requests W B).card ≤ (W.card + 1) * (W.card + B.card) := by
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_product]
  exact Nat.mul_le_mul (Finset.card_insert_le _ _) (Finset.card_union_le _ _)

/-- At fixed p and bounded Hamiltonian support this grows polynomially in
the domain size. The worst-case Gram product count is quadratic in the
candidate count. -/
theorem polynomial {W : Finset (Word d)} (h : Sparse p W) (B : Finset (Word d)) :
    (requests W B).card ≤ ((d * 4 + 1)^p + 1) * ((d * 4 + 1)^p + B.card) :=
  (request_count W B).trans (Nat.mul_le_mul (Nat.add_le_add_right (choices h) _)
    (Nat.add_le_add_right (choices h) _))

/-- A Pauli expectation on the indicated domain. -/
def value (ψ : State (Basis d)) (w : Word d) : ℂ := inner ℂ ψ (act (op w) ψ)

/-- Products can be evaluated using a single requested observable and the
known phase of the ordered product. -/
theorem gram_value (ψ : State (Basis d)) (v w : Word d) :
    gram op ψ v w = Complex.I ^ angle v w * value ψ (combine v w) := by
  rw [gram_entry, (hermitian v).eq, word_mul]
  have he (z : ℂ) (A : Matrix (Basis d) (Basis d) ℂ) :
      act (z • A) ψ = z • act A ψ := by simp [act, Matrix.smul_mulVec]
  rw [he, inner_smul_right, value]

/-- A local term with the supplied Pauli coefficients. -/
def term (B : Finset (Word d)) (b : Word d → ℂ) : Matrix (Basis d) (Basis d) ℂ :=
  ∑ w ∈ B, b w • op w

/-- The expectation against a local Hamiltonian is a sum of the same
Gram entries, now indexed by the terms of its expansion. -/
theorem hamiltonian (ψ : State (Basis d)) (B : Finset (Word d)) (b : Word d → ℂ)
    (v : Word d) :
    inner ℂ ψ (act ((op v)ᴴ * term B b) ψ) = ∑ w ∈ B, b w * gram op ψ v w := by
  rw [term, Matrix.mul_sum]
  simp only [gram_entry, Matrix.mul_smul, act, Matrix.sum_mulVec, Matrix.smul_mulVec,
    map_sum, map_smul, inner_sum, inner_smul_right]

/-- Agreement on the requested labels determines the energy in Eq. (3),
the selected Gram block, and every selected right side of Eq. (5) at the
same normalization. This is an exact-expectation statement. -/
theorem recover (W B : Finset (Word d)) (b : Word d → ℂ)
    {ψ φ : State (Basis d)} (hv : ∀ w ∈ requests W B, value ψ w = value φ w) :
    inner ℂ ψ (act (term B b) ψ) = inner ℂ φ (act (term B b) φ) ∧
    (∀ u ∈ W, ∀ v ∈ W, gram op ψ u v = gram op φ u v) ∧
    ∀ c, ∀ u ∈ W, mainRhs op ψ (term B b) c u = mainRhs op φ (term B b) c u := by
  have hg (u : Word d) (hu : u ∈ insert 0 W) (v : Word d) (h : v ∈ W ∪ B) :
      gram op ψ u v = gram op φ u v := by
    have hm : combine u v ∈ requests W B :=
      Finset.mem_image.mpr ⟨(u,v), Finset.mem_product.mpr ⟨hu,h⟩, rfl⟩
    rw [gram_value, gram_value, hv _ hm]
  have hh (u : Word d) (hu : u ∈ insert 0 W) :
      inner ℂ ψ (act ((op u)ᴴ * term B b) ψ) =
        inner ℂ φ (act ((op u)ᴴ * term B b) φ) := by
    rw [hamiltonian, hamiltonian]
    exact Finset.sum_congr rfl fun v hv => congrArg (b v * ·)
      (hg u hu v (Finset.mem_union_right _ hv))
  refine ⟨?_, fun u hu v hv => hg u (Finset.mem_insert_of_mem hu) v
    (Finset.mem_union_left _ hv), ?_⟩
  · simpa only [zero_word, Matrix.conjTranspose_one, Matrix.one_mul] using
      hh 0 (Finset.mem_insert_self _ _)
  · intro c u hu
    rw [mainRhs, mainRhs, hh _ (Finset.mem_insert_of_mem hu)]

end Qatlib.Papers.QImagTime19.MainResults.SparseFit
