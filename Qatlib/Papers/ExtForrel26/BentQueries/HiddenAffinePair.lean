/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Basic.Real.Basic
public import Qatlib.Papers.NonlinBool08.MainResults.MaioranaMcFarland.Lemma4
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# The hidden affine bent pair

[ExtForrel26], Definition 12 and Lemma 13
([ITCS 2026](https://doi.org/10.4230/LIPIcs.ITCS.2026.72)).
The two halves of the binary vector space are represented as a product. The
inverse-transpose coordinates are characterized by their dot-product identity.
For every auxiliary Boolean function, the normalized Walsh overlap with the
constructed dual has either extremal value according to its output sign.
-/

@[expose] public section

open Qatlib.Papers.NonlinBool08.MainResults.BentCore
open Qatlib.Papers.NonlinBool08.MainResults.MaioranaMcFarland
open scoped BigOperators Matrix

namespace Qatlib.Papers.ExtForrel26.BentQueries

/-- The dot product on the two halves of a binary input. -/
def pairDot {n : ℕ} (x y : BVec n × BVec n) : ZMod 2 :=
  dot x.1 y.1 + dot x.2 y.2

/-- The first oracle in Definition 12 in the hidden linear coordinates. -/
def hiddenPrimal {n : ℕ} (A : (BVec n × BVec n) ≃ (BVec n × BVec n))
    (a : BVec n × BVec n) (h : BVec n → ZMod 2) (x : BVec n × BVec n) : ZMod 2 :=
  mm (Equiv.refl _) h (A x) + pairDot a x

/-- The second oracle in Definition 12, with its affine constant inside the
Boolean exponent. -/
def hiddenDual {n : ℕ} (B : (BVec n × BVec n) → (BVec n × BVec n))
    (a : BVec n × BVec n) (h : BVec n → ZMod 2) (y : BVec n × BVec n) : ZMod 2 :=
  mmDual (Equiv.refl _) h (B (y + a)).1 (B (y + a)).2

/-- A shift of the input frequency adds the corresponding dot products. -/
private theorem pair_dot_add {n : ℕ} (x y z : BVec n × BVec n) :
    pairDot (x + y) z = pairDot x z + pairDot y z := by
  change dotProduct (x.1 + y.1) z.1 + dotProduct (x.2 + y.2) z.2 = _
  rw [add_dotProduct, add_dotProduct]
  unfold pairDot
  abel

/-- The exact signed Walsh formula of Eq. (7), before division by the cube
size. The pairing hypothesis is the action of the inverse transpose. -/
theorem hidden_primal_walsh {n : ℕ}
    (A : (BVec n × BVec n) ≃ (BVec n × BVec n))
    (B : (BVec n × BVec n) → (BVec n × BVec n))
    (hB : ∀ x y, pairDot (B y) (A x) = pairDot y x)
    (a : BVec n × BVec n) (h : BVec n → ZMod 2) (y : BVec n × BVec n) :
    pwalsh (hiddenPrimal A a h) y.1 y.2 = (2 : ℤ) ^ n * eps (hiddenDual B a h y) := by
  have as_sum (F : BVec n × BVec n → ZMod 2) (z : BVec n × BVec n) :
      pwalsh F z.1 z.2 = ∑ x, eps (pairDot z x) * eps (F x) := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    rfl
  rw [as_sum]
  calc
    _ = ∑ x, eps (pairDot (B (y + a)) (A x)) * eps (mm (Equiv.refl _) h (A x)) := by
      apply Finset.sum_congr rfl
      intro x _
      rw [hB, pair_dot_add, hiddenPrimal, eps_add, eps_add]
      ring
    _ = ∑ x, eps (pairDot (B (y + a)) x) * eps (mm (Equiv.refl _) h x) :=
      A.sum_comp (fun x => eps (pairDot (B (y + a)) x) * eps (mm (Equiv.refl _) h x))
    _ = _ := by
      rw [← as_sum, (lemma4_maiorana_mcfarland (Equiv.refl _) h).2]
      rfl

/-- Normalized two-function Forrelation on two binary halves of size
`2 ^ n` each. -/
noncomputable def normalizedForrelation {n : ℕ}
    (f g : BVec n × BVec n → ZMod 2) : ℝ :=
  (∑ y : BVec n × BVec n, ((pwalsh f y.1 y.2 * eps (g y) : ℤ) : ℝ)) /
    (2 : ℝ) ^ (n + n + n)

/-- Both sign choices in Lemma 13 yield exactly the promised Forrelation,
pointwise for every permitted choice of hidden coordinates and function. -/
theorem hidden_pair_forrelation {n : ℕ}
    (A : (BVec n × BVec n) ≃ (BVec n × BVec n))
    (B : (BVec n × BVec n) → (BVec n × BVec n))
    (hB : ∀ x y, pairDot (B y) (A x) = pairDot y x)
    (a : BVec n × BVec n) (h : BVec n → ZMod 2) (s : ZMod 2) :
    normalizedForrelation (hiddenPrimal A a h) (fun y => hiddenDual B a h y + s) =
      (eps s : ℝ) := by
  unfold normalizedForrelation
  have hterm (y : BVec n × BVec n) :
      pwalsh (hiddenPrimal A a h) y.1 y.2 * eps (hiddenDual B a h y + s) =
        (2 : ℤ) ^ n * eps s := by
    rw [hidden_primal_walsh A B hB, eps_add]
    calc
      _ = (2 : ℤ) ^ n * eps (hiddenDual B a h y) ^ 2 * eps s := by ring
      _ = _ := by rw [eps_sq, mul_one]
  simp only [hterm, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, Fintype.card_prod, card_bvec_nat, Nat.cast_mul,
    Nat.cast_pow, Nat.cast_ofNat, pow_add]
  field_simp

/-- The two halves of a vector indexed by the disjoint union of two
equal coordinate sets. -/
def binaryHalves (n : ℕ) :
    (Fin n ⊕ Fin n → ZMod 2) ≃ (BVec n × BVec n) :=
  Equiv.sumPiEquivProdPi (fun _ => ZMod 2)

/-- Splitting the coordinates preserves the binary dot product. -/
private theorem pair_dot_halves {n : ℕ} (x y : Fin n ⊕ Fin n → ZMod 2) :
    pairDot (binaryHalves n x) (binaryHalves n y) = dotProduct x y := by
  change _ = ∑ i, x i * y i
  rw [Fintype.sum_sum_type]
  rfl

/-- The hidden coordinate map induced by a nonsingular binary matrix. -/
noncomputable def hiddenCoordinates {n : ℕ}
    (A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (ZMod 2)) (ha : IsUnit A.det) :
    (BVec n × BVec n) ≃ (BVec n × BVec n) := by
  have hinj : Function.Injective A.mulVec := by
    apply Function.LeftInverse.injective (g := A⁻¹.mulVec)
    intro x
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ ha, Matrix.one_mulVec]
  exact (binaryHalves n).symm.trans
    ((Equiv.ofBijective A.mulVec hinj.bijective_of_finite).trans (binaryHalves n))

/-- Dual coordinates given by the inverse transpose in Definition 11. -/
noncomputable def inverseTransposeCoordinates {n : ℕ}
    (A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (ZMod 2))
    (y : BVec n × BVec n) : BVec n × BVec n :=
  binaryHalves n ((Aᵀ)⁻¹.mulVec ((binaryHalves n).symm y))

/-- The inverse transpose exactly transports the pairing for every
nonsingular binary matrix. -/
theorem inverse_transpose_pairing {n : ℕ}
    (A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (ZMod 2)) (ha : IsUnit A.det)
    (x y : BVec n × BVec n) :
    pairDot (inverseTransposeCoordinates A y) (hiddenCoordinates A ha x) = pairDot y x := by
  let e := binaryHalves n
  have hat : IsUnit Aᵀ.det := by simpa using ha
  change pairDot (e ((Aᵀ)⁻¹.mulVec (e.symm y))) (e (A.mulVec (e.symm x))) = _
  rw [pair_dot_halves, ← Matrix.dotProduct_transpose_mulVec A, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ hat, Matrix.one_mulVec]
  rw [← pair_dot_halves, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  change dotProduct x.1 y.1 + dotProduct x.2 y.2 =
    dotProduct y.1 x.1 + dotProduct y.2 x.2
  rw [dotProduct_comm x.1 y.1, dotProduct_comm x.2 y.2]

/-- Every matrix-defined primal oracle is bent. Its Walsh spectrum has
constant squared magnitude over the full binary register. -/
theorem matrix_hidden_primal_bent {n : ℕ}
    (A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (ZMod 2)) (ha : IsUnit A.det)
    (a : BVec n × BVec n) (h : BVec n → ZMod 2) :
    Bent2 (hiddenPrimal (hiddenCoordinates A ha) a h) := by
  intro u v
  have he := hidden_primal_walsh (hiddenCoordinates A ha) (inverseTransposeCoordinates A)
    (inverse_transpose_pairing A ha) a h (u, v)
  change pwalsh (hiddenPrimal (hiddenCoordinates A ha) a h) (u, v).1 (u, v).2 ^ 2 = _
  rw [he, mul_pow, eps_sq, mul_one, ← pow_mul, Nat.mul_comm]

/-- Lemma 13 for the matrix-defined hard pair and either output sign. -/
theorem matrix_hidden_pair_forrelation {n : ℕ}
    (A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (ZMod 2)) (ha : IsUnit A.det)
    (a : BVec n × BVec n) (h : BVec n → ZMod 2) (s : ZMod 2) :
    normalizedForrelation (hiddenPrimal (hiddenCoordinates A ha) a h)
      (fun y => hiddenDual (inverseTransposeCoordinates A) a h y + s) = (eps s : ℝ) :=
  hidden_pair_forrelation (hiddenCoordinates A ha) (inverseTransposeCoordinates A)
    (inverse_transpose_pairing A ha) a h s

end Qatlib.Papers.ExtForrel26.BentQueries
