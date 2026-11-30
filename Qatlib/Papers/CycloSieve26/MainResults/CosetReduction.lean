/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.CycloSieve26.MainResults.CharacterDuality

@[expose] public section

set_option backward.isDefEq.respectTransparency false

/-!
# Product characters and the algebraic core of the sieve step

[BoucherFouqueShen2026], §§3.3 and 4.2, Lemmas 5–6
(<https://arxiv.org/abs/2609.34996v1>).

This module extends the coordinate characters of `CharacterDuality` to the
elementary abelian product `RLn n p L = (Fin n → Fin L → ZMod p)`.
It proves the analogue of the phase factorisation in Lemma 5 and the
algebraic linearisation used in the proof of Lemma 6.

## Main definitions

* `chiProd`: the product character `χ_y(x) = ∏ i, χ_{yᵢ}(xᵢ)` of `RLn n p L`.
* `chiProdHom`: the label-to-character map `y ↦ χ_y` as an additive homomorphism.

## Main statements

* `chiProdHom_injective`: `y ↦ χ_y` is injective on the `p^{Ln}` coordinate labels.
* `chiProd_orthogonality`: `∑_y χ_y(x)` equals `p^{Ln}` at `x = 0` and `0` otherwise.
* `ccp_phase_factor`: `χ_y(x + s) = χ_y(x) · χ_y(s)`, the phase factorisation behind Lemma 5.
* `chiProd_sum_normalize`: `p^{-Ln} ∑_y χ_y(x) = δ_{x,0}`.
* `lambda_cocycle`, `lambda_zero`: `λ_{a+b} = λ_a + ζ^a λ_b` and `λ_0 = 0` for an abstract
  `LambdaSystem` over an integral domain.
* `sieve_sum_identity`: the linearisation `∑ᵢ yᵢ λ_{xᵢ+j} = ∑ᵢ yᵢ λ_{xᵢ} + (∑ᵢ yᵢ ζ^{xᵢ}) λ_j`
  used in Lemma 6.

## Boundary

The coordinate group is killed by `p`. In §2.1 the additive group of the
paper's top-level cyclotomic quotient is `(ℤ/p^t)^(p−1)`, of exponent `p^t`.
The character results here concern the coordinate group. The cocycle and
linearisation are stated over an abstract integral domain. The cyclotomic
quotient maps, QFT circuit, quantum registers and measurement laws remain
outside these results.
-/

set_option autoImplicit false

namespace Qatlib.Papers.CycloSieve26.MainResults

open Qatlib.Papers.CycloSieve26.MainResults
open Finset
open scoped BigOperators

/-! ## Product characters on the elementary abelian coordinate group -/

/-- The coordinate product character `χ_y(x) = ∏ i, χ_{yᵢ}(xᵢ)`. -/
noncomputable def chiProd (n p L : ℕ) [Fact p.Prime] (y : RLn n p L) :
    AddChar (RLn n p L) ℂ where
  toFun x := ∏ i, chiCoord p L (y i) (x i)
  map_zero_eq_one' := by
    simp
  map_add_eq_mul' x x' := by
    simp only [Pi.add_apply, AddChar.map_add_eq_mul, Finset.prod_mul_distrib]

/-- `chiProd` applied is the coordinate product, by definition. -/
theorem chiProd_apply {n p L : ℕ} [Fact p.Prime] (y x : RLn n p L) :
    chiProd n p L y x = ∏ i, chiCoord p L (y i) (x i) := rfl

/-- The map `y ↦ χ_y` is an additive homomorphism from coordinate labels
to complex characters on the coordinate group. -/
noncomputable def chiProdHom (n p L : ℕ) [Fact p.Prime] :
    RLn n p L →+ AddChar (RLn n p L) ℂ where
  toFun := chiProd n p L
  map_zero' := by
    ext x
    simp [chiProd_apply]
  map_add' y y' := by
    ext x
    simp only [chiProd_apply, Pi.add_apply, chiCoord_add, AddChar.add_apply,
      Finset.prod_mul_distrib]

/-- Evaluating the product character at a vector supported on one coordinate
recovers the one-coordinate character. -/
theorem chiProd_single {n p L : ℕ} [Fact p.Prime] (i : Fin n) (y : RLn n p L)
    (v : RL p L) :
    chiProd n p L y (Pi.single i v) = chiCoord p L (y i) v := by
  rw [chiProd_apply]
  rw [Finset.prod_eq_single i]
  · simp
  · intro k _ hk
    simp [hk]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- A label whose product character is trivial is zero. -/
theorem chiProdHom_eq_zero {n p L : ℕ} [Fact p.Prime] (z : RLn n p L)
    (h : chiProdHom n p L z = 0) : z = 0 := by
  funext i j
  have hs := DFunLike.congr_fun h (Pi.single i (Pi.single j 1))
  have h1 : chiProd n p L z (Pi.single i (Pi.single j 1)) = 1 := by
    simpa [chiProdHom, chiProd_apply, AddChar.zero_apply] using hs
  rw [chiProd_single, chiCoord_single] at h1
  exact (zmodC_one_eq_one (z i j)).mp h1

/-- The product character map is injective. -/
theorem chiProdHom_injective {n p L : ℕ} [Fact p.Prime] :
    Function.Injective (chiProdHom n p L) := by
  intro y y' h
  have h' : chiProdHom n p L (y - y') = 0 := by
    rw [map_sub, h, sub_self]
  have hy : y - y' = 0 := chiProdHom_eq_zero (y - y') h'
  exact sub_eq_zero.mp hy

/-- The characters of `RLn n p L` are orthogonal:
`∑_y χ_y(x) = p^{Ln}` if `x = 0` and `0` otherwise. -/
theorem chiProd_orthogonality {n p L : ℕ} [Fact p.Prime] (x : RLn n p L) :
    (∑ y : RLn n p L, chiProd n p L y x) =
      if x = 0 then ((p ^ (L * n) : ℕ) : ℂ) else 0 := by
  have hbij : Function.Bijective (chiProdHom n p L) := by
    rw [Fintype.bijective_iff_injective_and_card, AddChar.card_eq]
    exact ⟨chiProdHom_injective, rfl⟩
  let Φ : RLn n p L ≃+ AddChar (RLn n p L) ℂ := AddEquiv.ofBijective _ hbij
  have hsum : (∑ y : RLn n p L, chiProd n p L y x) =
      ∑ ψ : AddChar (RLn n p L) ℂ, ψ x := by
    rw [Fintype.sum_equiv Φ.toEquiv (fun y => chiProd n p L y x) (fun ψ => ψ x)
      (fun y => rfl)]
  rw [hsum, AddChar.sum_apply_eq_ite]
  have hcard : Fintype.card (RLn n p L) = p ^ (L * n) := by
    simp [RLn, RL, pow_mul]
  rw [hcard]

/-! ## Lemma 5: phase factorisation and the normalised character sum -/

/-- The coordinate character satisfies the phase factorisation used in
Lemma 5, §3.3, with `s` representing the additive shift. -/
theorem ccp_phase_factor {n p L : ℕ} [Fact p.Prime] (y x s : RLn n p L) :
    chiProd n p L y (x + s) = chiProd n p L y x * chiProd n p L y s :=
  AddChar.map_add_eq_mul _ _ _

/-- The normalised character sum on the coordinate group is the delta at zero.
It expresses Fourier orthogonality on that group. -/
theorem chiProd_sum_normalize {n p L : ℕ} [Fact p.Prime] (x : RLn n p L) :
    ((p ^ (L * n) : ℕ) : ℂ)⁻¹ * (∑ y : RLn n p L, chiProd n p L y x) =
      if x = 0 then 1 else 0 := by
  rw [chiProd_orthogonality]
  have hp : ((p : ℂ)) ≠ 0 := by
    exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hpow : ((p ^ (L * n) : ℕ) : ℂ) ≠ 0 := by
    rw [Nat.cast_pow]; exact pow_ne_zero _ hp
  by_cases hx : x = 0
  · subst hx
    simp only [↓reduceIte]
    exact inv_mul_cancel₀ hpow
  · simp [hx]

/-! ## Lemma 6: the `λ`-cocycle and the sieving linearisation -/

/-- The `λ`-cocycle identity `λ_{a+b} = λ_a + ζ^a λ_b` of §1.1, derived from
`π λ_j = ζ^j − 1` by cancelling the nonzero `π` in an integral domain. -/
theorem lambda_cocycle {A : Type*} [CommRing A] [IsDomain A]
    (Λ : LambdaSystem A) (hπ : Λ.π ≠ 0) (a b : ℕ) :
    Λ.lam (a + b) = Λ.lam a + Λ.ζ ^ a * Λ.lam b := by
  have h : Λ.π * Λ.lam (a + b) =
      Λ.π * (Λ.lam a + Λ.ζ ^ a * Λ.lam b) := by
    calc Λ.π * Λ.lam (a + b) = Λ.ζ ^ (a + b) - 1 := Λ.hlam (a + b)
      _ = Λ.ζ ^ a * Λ.ζ ^ b - 1 := by rw [pow_add]
      _ = (Λ.ζ ^ a - 1) + Λ.ζ ^ a * (Λ.ζ ^ b - 1) := by ring
      _ = Λ.π * Λ.lam a + Λ.ζ ^ a * (Λ.π * Λ.lam b) := by
            rw [Λ.hlam a, Λ.hlam b]
      _ = Λ.π * (Λ.lam a + Λ.ζ ^ a * Λ.lam b) := by ring
  exact mul_left_cancel₀ hπ h

/-- `λ_0 = 0`, the base case of the cocycle. -/
theorem lambda_zero {A : Type*} [CommRing A] [IsDomain A]
    (Λ : LambdaSystem A) (hπ : Λ.π ≠ 0) : Λ.lam 0 = 0 := by
  have h : Λ.π * Λ.lam 0 = Λ.π * 0 := by
    rw [Λ.hlam 0, pow_zero, sub_self, mul_zero]
  exact mul_left_cancel₀ hπ h

/-- **Lemma 6, sieving linearisation**: using `λ_{xᵢ+j} = λ_{xᵢ} + ζ^{xᵢ} λ_j`,
a sum of phases `∑ᵢ yᵢ λ_{xᵢ+j}` splits into a term independent of `j` plus the
coefficient `∑ᵢ yᵢ ζ^{xᵢ}` times `λ_j`.  This is the step where the paper rewrites
the post-measurement state as `χ_s(∑ᵢ yᵢ ζ^{xᵢ} λ_j)` (paper p. 17). -/
theorem sieve_sum_identity {A : Type*} [CommRing A] [IsDomain A]
    (Λ : LambdaSystem A) (hπ : Λ.π ≠ 0) {ι : Type*} (s : Finset ι)
    (y : ι → A) (x : ι → ℕ) (j : ℕ) :
    (∑ i ∈ s, y i * Λ.lam (x i + j)) =
      (∑ i ∈ s, y i * Λ.lam (x i)) +
        (∑ i ∈ s, y i * Λ.ζ ^ (x i)) * Λ.lam j := by
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [lambda_cocycle Λ hπ (x i) j]
  ring

end Qatlib.Papers.CycloSieve26.MainResults
