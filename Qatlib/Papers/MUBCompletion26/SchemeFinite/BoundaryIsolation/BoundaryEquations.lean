/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section

set_option backward.isDefEq.respectTransparency false

/-!
# The specified variety `Z_C`, its conjugation-fixed points and common-unbiased rays

Source: Hao-Yu Sun, *Mutually unbiased bases: common states, completion, and extension
obstructions*, fixed arXiv:2610.12180v1, §3.1–3.4
(<https://arxiv.org/abs/2610.12180v1>).

This module fixes the paper-level vocabulary of Section 3:

* `FlatUnitary C`: `C ∈ U(6)` is flat (every entry has squared modulus `1/6`);
* `MiddleMinorsNonzero C`: all `400` positional `3 × 3` minors of `C` are nonzero;
* `ZEq C z w`: the ten displayed equations (3.1) of `Z_C ⊂ P^5 × P^5`, with
  `v = Cᴴ z`, `u = Cᵀ w` and `t = z₀ w₀`;
* `IsConjFixed C z w`: a conjugation-fixed complex point of `Z_C` for the
  antiholomorphic involution `τ([z], [w]) = ([w̄], [z̄])` of (3.5);
* `CommonUnbiasedRay C q`: a unit vector unbiased to both the coordinate basis
  `I` and `C`.

The conclusions proved on this vocabulary live in
`Qatlib.Papers.MUBCompletion26.Completion.Boundary.SmallBlocks` (Lemma 3.2) and
`Qatlib.Papers.MUBCompletion26.Completion.Boundary.PhysicalPoints` (Proposition 3.5).
The scheme-theoretic statements of Theorem 3.1 (reducedness, zero-dimensionality, the
affine coordinate algebra) are not modelled here.

In the source normalization, divide a phase Hadamard matrix `H` by `√6`.
Its unit-modulus entries and `H Hᴴ = 6 I₆` then give squared modulus
`1/6` and `Cᴴ C = I₆`. The public theorem `appendix_a_c13` proves
existence of an `H` with the required nonzero minors using Tao's matrix.
-/

open Matrix
open scoped Matrix BigOperators

set_option autoImplicit false

namespace Qatlib.Papers.MUBCompletion26.SchemeFinite.BoundaryIsolation

noncomputable section

/-- Column vectors of `C^6` indexed by `Fin 6`. -/
abbrev Vec := Fin 6 → ℂ

/-! ## Hypotheses on the matrix `C` -/

/-- `C` is a flat unitary: every entry has squared modulus `1/6`, and `C* C = 1`
(arXiv:2610.12180v1, §3.1: `C ∈ U(6)` flat, i.e. `C = H / √6` for a phase Hadamard
matrix `H`). -/
def FlatUnitary (C : Matrix (Fin 6) (Fin 6) ℂ) : Prop :=
  (∀ i j, ‖C i j‖ ^ 2 = (1 : ℝ) / 6) ∧ Cᴴ * C = 1

/-- The positional `3 × 3` submatrix of `C` selected by rows `e` and columns `f`. -/
def block3 (C : Matrix (Fin 6) (Fin 6) ℂ) (e f : Fin 3 → Fin 6) :
    Matrix (Fin 3) (Fin 3) ℂ :=
  fun a b => C (e a) (f b)

/-- All `C(6,3)² = 400` positional three-by-three minors are nonzero
(Theorem 3.1 hypothesis, §3.1). -/
def MiddleMinorsNonzero (C : Matrix (Fin 6) (Fin 6) ℂ) : Prop :=
  ∀ e f : Fin 3 → Fin 6, Function.Injective e → Function.Injective f →
    (block3 C e f).det ≠ 0

/-! ## The ten equations (3.1), the involution `τ`, and physical rays -/

/-- The ten displayed equations (3.1) of `Z_C` at the nonzero indices.
The native equation at index zero is reflexive. Identity (3.2) gives
the transformed equation at index zero, see
`Qatlib.Papers.MUBCompletion26.Completion.Boundary.eq_zero_case`. -/
def ZEq (C : Matrix (Fin 6) (Fin 6) ℂ) (z w : Vec) : Prop :=
  (∀ i : Fin 6, i ≠ 0 → z i * w i = z 0 * w 0) ∧
  (∀ j : Fin 6, j ≠ 0 →
    (Cᴴ *ᵥ z) j * (Cᵀ *ᵥ w) j = z 0 * w 0)

/-- Entrywise complex conjugation of a vector. -/
def starVec (z : Vec) : Vec := fun i => star (z i)

/-- A conjugation-fixed complex point of `Z_C`: a representative with `z ≠ 0` of a
point fixed by the antiholomorphic involution `τ([z],[w]) = ([w̄],[z̄])` of (3.5),
i.e. `w = λ • conj z` with `λ ≠ 0`.  (The nonvanishing of `z` is part of being a
projective point; `w ≠ 0` then follows from `λ ≠ 0`.) -/
def IsConjFixed (C : Matrix (Fin 6) (Fin 6) ℂ) (z w : Vec) : Prop :=
  z ≠ 0 ∧ ZEq C z w ∧ ∃ lam : ℂ, lam ≠ 0 ∧ w = lam • starVec z

/-- A unit vector unbiased to both the coordinate basis `I` and `C`:
`‖q i‖² = 1/6` and `‖(Cᴴ q) j‖² = 1/6` for all `i, j`
(§3.4, proof of Proposition 3.5). -/
def CommonUnbiasedRay (C : Matrix (Fin 6) (Fin 6) ℂ) (q : Vec) : Prop :=
  (∀ i : Fin 6, ‖q i‖ ^ 2 = (1 : ℝ) / 6) ∧
  (∀ j : Fin 6, ‖(Cᴴ *ᵥ q) j‖ ^ 2 = (1 : ℝ) / 6)

/-! ## Projective equivalence -/

/-- Projective equivalence: `z' = c • z` for some `c ≠ 0`. -/
def projRel (z z' : Vec) : Prop := ∃ c : ℂ, c ≠ 0 ∧ z' = c • z

/-- Projective equivalence is reflexive. -/
theorem projRel_refl (z : Vec) : projRel z z := ⟨1, one_ne_zero, by simp⟩

/-- Projective equivalence is symmetric. -/
theorem projRel_symm {z z' : Vec} (h : projRel z z') : projRel z' z := by
  obtain ⟨c, hc, rfl⟩ := h
  exact ⟨c⁻¹, inv_ne_zero hc, by simp [smul_smul, inv_mul_cancel₀ hc]⟩

/-- Projective equivalence is transitive. -/
theorem projRel_trans {z z' z'' : Vec} (h₁ : projRel z z') (h₂ : projRel z' z'') :
    projRel z z'' := by
  obtain ⟨c, hc, rfl⟩ := h₁
  obtain ⟨d, hd, rfl⟩ := h₂
  exact ⟨d * c, mul_ne_zero hd hc, by simp [smul_smul, mul_comm]⟩

end

end Qatlib.Papers.MUBCompletion26.SchemeFinite.BoundaryIsolation
