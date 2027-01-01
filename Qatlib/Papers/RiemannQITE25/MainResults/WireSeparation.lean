/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RiemannQITE25.MainResults.FlagLayers
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Separation of matrix entries across a cut of physical wires

For the flag construction on pp. 5–6 of arXiv:2504.01065v1, only a
two-wire interaction across a cut can break the exchange identity below.
Local linear maps may have arbitrary norms, so the same identity applies
to a fixed measurement record with local projectors or resets.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RiemannQITE25.MainResults.WireSeparation

open Matrix FlagObstruction

/-- A computational basis label on an arbitrary finite set of wires. -/
abbrev Bits (W : Type) := W → Bool

/-- A matrix on the physical register. -/
abbrev Map (W : Type) := Matrix (Bits W) (Bits W) ℂ

variable {W : Type} [DecidableEq W]

/-- Keep the first assignment on S and take the second elsewhere. -/
def take (S : Finset W) (x y : Bits W) : Bits W :=
  fun i => if i ∈ S then x i else y i

/-- Exchanging both input and output coordinates preserves an entry product. -/
def Separate (S : Finset W) (M : Map W) : Prop :=
  ∀ a b x y, M a x * M b y =
    M (take S a b) (take S x y) * M (take S b a) (take S y x)

private def swapOn (S : Finset W) : Bits W × Bits W ≃ Bits W × Bits W where
  toFun z := (take S z.1 z.2,take S z.2 z.1)
  invFun z := (take S z.1 z.2,take S z.2 z.1)
  left_inv z := by
    apply Prod.ext <;> funext i <;> by_cases h : i ∈ S <;> simp [take,h]
  right_inv z := by
    apply Prod.ext <;> funext i <;> by_cases h : i ∈ S <;> simp [take,h]

variable [Fintype W]

/-- Composition preserves the exchange identity. -/
theorem mul {S : Finset W} {M N : Map W} (hm : Separate S M) (hn : Separate S N) :
    Separate S (M * N) := by
  intro a b x y
  let f (u v w z : Bits W) (p : Bits W × Bits W) :=
    (M u p.1 * N p.1 w) * (M v p.2 * N p.2 z)
  have h (u v w z : Bits W) :
      (M * N) u w * (M * N) v z = ∑ p, f u v w z p := by
    simp only [Matrix.mul_apply,Fintype.sum_prod_type,f,Finset.sum_mul,Finset.mul_sum]
    exact Finset.sum_comm
  rw [h,h]
  apply Fintype.sum_equiv (swapOn S)
  rintro ⟨i,j⟩
  change (M a i * N i x) * (M b j * N j y) =
    (M (take S a b) (take S i j) * N (take S i j) (take S x y)) *
    (M (take S b a) (take S j i) * N (take S j i) (take S y x))
  rw [mul_mul_mul_comm, hm a b i j, hn i j x y, mul_mul_mul_comm]

/-- Tensor product of arbitrary one-wire maps, restricted to the indicated sites. -/
def factors (T : Finset W) (A : W → Matrix Bool Bool ℂ) : Map W :=
  Matrix.of fun y x => ∏ i ∈ T, A i (y i) (x i)

omit [Fintype W] in
/-- Independent one-wire maps satisfy the exchange identity at every cut. -/
theorem factors_separate (T S : Finset W) (A : W → Matrix Bool Bool ℂ) :
    Separate S (factors T A) := by
  intro a b x y
  simp only [factors, of_apply, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  by_cases h : i ∈ S <;> simp [take,h,mul_comm]

/-- A two-wire operation with independent one-wire operations on all other wires. -/
def contact (i j : W) (U : Matrix Pair Pair ℂ) (A : W → Matrix Bool Bool ℂ) : Map W :=
  Matrix.of fun y x => U (y i,y j) (x i,x j) *
    factors ((Finset.univ.erase i).erase j) A y x

/-- A contact with both endpoints on one side is separated across the cut. -/
theorem contact_separate {S : Finset W} {i j : W} (h : i ∈ S ↔ j ∈ S)
    (U : Matrix Pair Pair ℂ) (A : W → Matrix Bool Bool ℂ) :
    Separate S (contact i j U A) := by
  intro a b x y
  simp only [contact,of_apply]
  rw [mul_mul_mul_comm, factors_separate _ S A a b x y,
    mul_mul_mul_comm (U _ _) (factors _ _ _ _) (U _ _) (factors _ _ _ _)]
  by_cases hj : j ∈ S
  · simp [take,h.mpr hj,hj]
  · simp [take,mt h.mp hj,hj,mul_comm]

omit [Fintype W] in
/-- A separated operation acts independently on opposite sides. If the input
agrees on S and both columns are nonzero, any observed value inside S can be
transferred between columns. -/
theorem transfer {S : Finset W} {M : Map W} (hm : Separate S M) {x y a b : Bits W}
    (hx : M a x ≠ 0) (hy : M b y ≠ 0) (he : ∀ i ∈ S, x i = y i) :
    ∃ c, M c y ≠ 0 ∧ ∀ i ∈ S, c i = a i := by
  have ht : take S x y = y := by
    funext i
    by_cases h : i ∈ S
    · simp [take,h,he i h]
    · simp [take,h]
  have hz := mul_ne_zero hx hy
  rw [hm a b x y,ht] at hz
  exact ⟨_,left_ne_zero_of_mul hz,fun i hi => by simp [take,hi]⟩

end Qatlib.Papers.RiemannQITE25.MainResults.WireSeparation
