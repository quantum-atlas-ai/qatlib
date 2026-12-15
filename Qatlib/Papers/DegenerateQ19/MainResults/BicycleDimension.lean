/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.DegenerateQ19.MainResults.BicycleSyndrome
public import Qatlib.Concepts.Coding.Decoding.CodingDecoding.CssTesters.CssCode
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section

/-!
# Check ranks of the generalized bicycle construction

[DegenerateQ19], Eqs. (12)–(14) and Proposition 1, use the multiplication
matrices of the cyclic polynomial quotient in its ordered power basis.
The two check blocks satisfy CSS orthogonality. Each has the rank of the
matrix of the common divisor, and the CSS dimension is twice its degree.
-/

set_option autoImplicit false
set_option warningAsError true

open Polynomial
open scoped Matrix
open Qatlib.Concepts.CodingDecoding.CssTesters.CssCode (CssData)

namespace Qatlib.Papers.DegenerateQ19.MainResults

/-- Multiplication in the quotient written in the power basis
`1, x, …, x^(degree f - 1)`. -/
noncomputable def bicycleMatrix (f : BinaryPolynomial) (hf : f ≠ 0) :
    AdjoinRoot f →+* Matrix (Fin f.natDegree) (Fin f.natDegree) (ZMod 2) :=
  (Algebra.leftMulMatrix (AdjoinRoot.powerBasisAux hf)).toRingHom

/-- Multiplying by the matrix gives the same output as multiplying the
input residue by its multiplier in the polynomial quotient. -/
theorem bicycle_matrix_action (f : BinaryPolynomial) (hf : f ≠ 0) (a x : AdjoinRoot f) :
    (bicycleMatrix f hf a).mulVec ((AdjoinRoot.powerBasisAux hf).equivFun x) =
      (AdjoinRoot.powerBasisAux hf).equivFun (a * x) :=
  Algebra.leftMulMatrix_mulVec_repr _ _ _

/-- The X-check block row consists of the two binary multiplication matrices. -/
noncomputable def bicycleX (f a b : BinaryPolynomial) (hf : f ≠ 0) :=
  Matrix.fromCols (bicycleMatrix f hf (AdjoinRoot.mk f a)) (bicycleMatrix f hf (AdjoinRoot.mk f b))

/-- The Z-check block row reverses and transposes the two multiplication matrices. -/
noncomputable def bicycleZ (f a b : BinaryPolynomial) (hf : f ≠ 0) :=
  Matrix.fromCols (bicycleMatrix f hf (AdjoinRoot.mk f b))ᵀ (bicycleMatrix f hf (AdjoinRoot.mk f a))ᵀ

/-- The commutativity of polynomial multiplication gives the CSS orthogonality. -/
theorem bicycle_css (f a b : BinaryPolynomial) (hf : f ≠ 0) :
    bicycleX f a b hf * (bicycleZ f a b hf)ᵀ = 0 := by
  rw [bicycleX, bicycleZ, Matrix.transpose_fromCols, Matrix.transpose_transpose,
    Matrix.transpose_transpose, Matrix.fromCols_mul_fromRows]
  let k := bicycleMatrix f hf
  let x := AdjoinRoot.mk f a
  let y := AdjoinRoot.mk f b
  have htwo : (2 : AdjoinRoot f) = 0 := by
    change (Nat.cast 2 : AdjoinRoot f) = 0
    rw [← map_natCast (AdjoinRoot.of f) 2, show ((2 : ℕ) : ZMod 2) = 0 by decide, map_zero]
  change k x * k y + k y * k x = 0
  calc
    _ = k (x * y + y * x) := by simp only [map_add, map_mul]
    _ = 0 := by rw [mul_comm y x, ← two_mul, htwo, zero_mul, map_zero]

variable {I : Type*} [Fintype I] [DecidableEq I]

private theorem block_range_eq_divisor (f a b : BinaryPolynomial)
    (Φ : AdjoinRoot f →+* Matrix I I (ZMod 2)) :
    LinearMap.range (Matrix.fromCols (Φ (AdjoinRoot.mk f a)) (Φ (AdjoinRoot.mk f b))).mulVecLin =
      LinearMap.range (Φ (AdjoinRoot.mk f (bicycleDivisor f a b))).mulVecLin := by
  let G := Φ (AdjoinRoot.mk f (bicycleDivisor f a b))
  change LinearMap.range (Matrix.fromCols (Φ (AdjoinRoot.mk f a)) (Φ (AdjoinRoot.mk f b))).mulVecLin =
    LinearMap.range G.mulVecLin
  ext x
  constructor
  · rintro ⟨c, rfl⟩
    obtain ⟨u, h⟩ := (bicycle_divisor_dvd f a b).2.1
    obtain ⟨v, hv⟩ := (bicycle_divisor_dvd f a b).2.2
    have ha : Φ (AdjoinRoot.mk f a) = G * Φ (AdjoinRoot.mk f u) := by
      simpa only [map_mul, G] using congrArg (fun p => Φ (AdjoinRoot.mk f p)) h
    have hb : Φ (AdjoinRoot.mk f b) = G * Φ (AdjoinRoot.mk f v) := by
      simpa only [map_mul, G] using congrArg (fun p => Φ (AdjoinRoot.mk f p)) hv
    refine ⟨(Φ (AdjoinRoot.mk f u)).mulVec (c ∘ Sum.inl) +
      (Φ (AdjoinRoot.mk f v)).mulVec (c ∘ Sum.inr), ?_⟩
    simp only [Matrix.mulVecLin_apply, Matrix.fromCols_mulVec, ha, hb,
      Matrix.mulVec_add, Matrix.mulVec_mulVec]
  · rintro ⟨c, rfl⟩
    obtain ⟨u, v, hv⟩ := bicycle_divisor_combination f a b
    have hG : G = Φ (AdjoinRoot.mk f a) * Φ u + Φ (AdjoinRoot.mk f b) * Φ v := by
      simpa only [map_add, map_mul, G] using congrArg Φ hv
    refine ⟨Sum.elim ((Φ u).mulVec c) ((Φ v).mulVec c), ?_⟩
    simp only [Matrix.mulVecLin_apply, Matrix.fromCols_mulVec_sumElim,
      Matrix.mulVec_mulVec, hG, Matrix.add_mulVec]

omit [DecidableEq I] in
/-- Swapping the two blocks of a check matrix preserves its rank. -/
private theorem rank_swap_blocks (A B : Matrix I I (ZMod 2)) :
    (Matrix.fromCols A B).rank = (Matrix.fromCols B A).rank := by
  have h (A B : Matrix I I (ZMod 2)) :
      LinearMap.range (Matrix.fromCols A B).mulVecLin ≤
        LinearMap.range (Matrix.fromCols B A).mulVecLin := by
    rintro x ⟨c, rfl⟩
    refine ⟨Sum.elim (c ∘ Sum.inr) (c ∘ Sum.inl), ?_⟩
    simp [add_comm]
  rw [Matrix.rank, Matrix.rank, le_antisymm (h A B) (h B A)]

private def transposeBicycleHom {f : BinaryPolynomial}
    (Φ : AdjoinRoot f →+* Matrix I I (ZMod 2)) : AdjoinRoot f →+* Matrix I I (ZMod 2) where
  toFun x := (Φ x)ᵀ
  map_zero' := by simp
  map_one' := by simp
  map_add' x y := by simp
  map_mul' x y := by rw [mul_comm x y, map_mul, Matrix.transpose_mul]

private theorem bicycle_x_rank (f a b : BinaryPolynomial) (hf : f ≠ 0) :
    (bicycleX f a b hf).rank = f.natDegree - (bicycleDivisor f a b).natDegree := by
  let rep := (AdjoinRoot.powerBasisAux hf).equivFun
  have he : (LinearMap.range (bicycleSyndrome f a b)).map rep.toLinearMap =
      LinearMap.range (bicycleX f a b hf).mulVecLin := by
    ext x
    constructor
    · rintro ⟨_, ⟨⟨u, v⟩, rfl⟩, rfl⟩
      refine ⟨Sum.elim (rep u) (rep v), ?_⟩
      rw [Matrix.mulVecLin_apply, bicycleX, Matrix.fromCols_mulVec_sumElim]
      change (bicycleMatrix f hf (AdjoinRoot.mk f a)).mulVec (rep u) +
        (bicycleMatrix f hf (AdjoinRoot.mk f b)).mulVec (rep v) =
        rep (AdjoinRoot.mk f a * u + AdjoinRoot.mk f b * v)
      rw [map_add, bicycle_matrix_action, bicycle_matrix_action]
    · rintro ⟨c, rfl⟩
      let u := rep.symm (c ∘ Sum.inl)
      let v := rep.symm (c ∘ Sum.inr)
      refine ⟨_, ⟨(u, v), rfl⟩, ?_⟩
      rw [Matrix.mulVecLin_apply, bicycleX, Matrix.fromCols_mulVec]
      change rep (AdjoinRoot.mk f a * u + AdjoinRoot.mk f b * v) = _
      rw [map_add, ← bicycle_matrix_action, ← bicycle_matrix_action]
      have hu : (AdjoinRoot.powerBasisAux hf).equivFun u = c ∘ Sum.inl := rep.apply_symm_apply _
      have hv : (AdjoinRoot.powerBasisAux hf).equivFun v = c ∘ Sum.inr := rep.apply_symm_apply _
      rw [hu, hv]
  rw [Matrix.rank, ← he, LinearEquiv.finrank_map_eq, bicycle_syndrome_finrank f a b hf]

/-- Both generalized bicycle check ranks are the degree difference
corresponding to the cyclic syndrome ideal. -/
theorem bicycle_check_ranks (f a b : BinaryPolynomial) (hf : f ≠ 0) :
    (bicycleX f a b hf).rank = f.natDegree - (bicycleDivisor f a b).natDegree ∧
      (bicycleZ f a b hf).rank = f.natDegree - (bicycleDivisor f a b).natDegree := by
  have hx := bicycle_x_rank f a b hf
  refine ⟨hx, ?_⟩
  let G := bicycleMatrix f hf (AdjoinRoot.mk f (bicycleDivisor f a b))
  have hxg : (bicycleX f a b hf).rank = G.rank := by
    exact congrArg (fun S : Submodule (ZMod 2) (Fin f.natDegree → ZMod 2) =>
      Module.finrank (ZMod 2) S) (block_range_eq_divisor f a b (bicycleMatrix f hf))
  let Φ := transposeBicycleHom (bicycleMatrix f hf)
  have hzg : (Matrix.fromCols (Φ (AdjoinRoot.mk f a)) (Φ (AdjoinRoot.mk f b))).rank = Gᵀ.rank := by
    change (Matrix.fromCols (Φ (AdjoinRoot.mk f a)) (Φ (AdjoinRoot.mk f b))).rank =
      (Φ (AdjoinRoot.mk f (bicycleDivisor f a b))).rank
    exact congrArg (fun S : Submodule (ZMod 2) (Fin f.natDegree → ZMod 2) =>
      Module.finrank (ZMod 2) S) (block_range_eq_divisor f a b Φ)
  calc
    _ = (Matrix.fromCols (Φ (AdjoinRoot.mk f a)) (Φ (AdjoinRoot.mk f b))).rank :=
      rank_swap_blocks _ _
    _ = Gᵀ.rank := hzg
    _ = (bicycleX f a b hf).rank := (Matrix.rank_transpose G).trans hxg.symm
    _ = _ := hx

/-- The cyclic modulus for a circulant of length `n`. -/
noncomputable def bicycleModulus (n : ℕ) : BinaryPolynomial := X ^ n - 1

/-- The generalized bicycle code as a CSS check pair on two cyclic blocks. -/
noncomputable def bicycleCode (n : ℕ) (hn : n ≠ 0) (a b : BinaryPolynomial) :
    let J := Fin (bicycleModulus n).natDegree
    CssData (J ⊕ J) J J :=
  let f := bicycleModulus n
  let hf : f ≠ 0 := (monic_X_pow_sub_one (R := ZMod 2) hn).ne_zero
  ⟨bicycleX f a b hf, bicycleZ f a b hf, bicycle_css f a b hf⟩

/-- The generalized bicycle CSS code has `2n` physical positions and
its encoded dimension is twice the degree of the common divisor. -/
theorem bicycle_css_dimension (n : ℕ) (hn : n ≠ 0) (a b : BinaryPolynomial) :
    (bicycleCode n hn a b).numQubits = 2 * n ∧
      (bicycleCode n hn a b).encodedQubits = 2 * (bicycleDivisor (bicycleModulus n) a b).natDegree := by
  have hd : (bicycleModulus n).natDegree = n := by
    rw [bicycleModulus, ← Polynomial.C_1, natDegree_X_pow_sub_C]
  have hf : bicycleModulus n ≠ 0 := (monic_X_pow_sub_one (R := ZMod 2) hn).ne_zero
  have hr := bicycle_check_ranks (bicycleModulus n) a b hf
  have hle := natDegree_le_of_dvd (bicycle_divisor_dvd (bicycleModulus n) a b).1 hf
  let k := Fintype.card (Fin (bicycleModulus n).natDegree ⊕ Fin (bicycleModulus n).natDegree)
  have hk : k = 2 * n := by simp [k, hd, two_mul]
  change k = 2 * n ∧
    k - (bicycleX (bicycleModulus n) a b hf).rank - (bicycleZ (bicycleModulus n) a b hf).rank = _
  refine ⟨hk, ?_⟩
  rw [hk, hr.1, hr.2, hd]
  rw [hd] at hle
  omega

end Qatlib.Papers.DegenerateQ19.MainResults
