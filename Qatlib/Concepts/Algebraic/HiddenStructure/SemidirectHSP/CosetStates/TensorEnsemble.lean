/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Qatlib.Concepts.Algebraic.HiddenStructure.SemidirectHSP.CosetStates.BicharacterPairing

/-!
# Tensor ensembles of coset states

Constructs tensor-power matrices for a two-component ensemble. The success
formula is reduced to a normalized sum of square roots of fiber counts.
-/

@[expose] public section

set_option autoImplicit false

open ComplexOrder ComplexConjugate Complex Matrix Finset Qatlib.Concepts.SemidirectHSP.DihedralEnsemble Qatlib.Concepts.SemidirectHSP.BicharacterPairing
  Qatlib.Concepts.SemidirectHSP.DihedralCosets

noncomputable section

namespace Qatlib.Concepts.SemidirectHSP.TensorEnsemble

/-- Nat cast identity of real. -/
lemma natCast_eq_ofReal (n : ℕ) : ((n : ℕ) : ℂ) = Complex.ofReal ((n : ℕ) : ℝ) := rfl

/-- Qp mr. -/
abbrev qpMr (q1 q2 k : ℕ) : ℝ := (((((q1 * q2) ^ k : ℕ) : ℝ))⁻¹)

/-- Qp mc. -/
abbrev qpMc (q1 q2 k : ℕ) : ℂ := Complex.ofReal (((((q1 * q2) ^ k : ℕ) : ℝ))⁻¹)

/-- N mc. -/
abbrev nMc (m k : ℕ) : ℂ := Complex.ofReal ((((m ^ k : ℕ) : ℝ))⁻¹)

/-- Square mc. -/
abbrev sqMc (m k : ℕ) : ℂ := Complex.ofReal (Real.sqrt (((m ^ k : ℕ) : ℝ)))⁻¹

/-- Qmc. -/
abbrev qmc (q1 q2 : ℕ) : ℂ := (((q1 * q2 : ℕ) : ℂ))

/-- Coef k. -/
abbrev coefK (q1 q2 m k : ℕ) : ℂ :=
  (((q1 * q2 : ℕ) : ℂ)) / Complex.ofReal ((((q1 * q2) ^ k * m ^ k : ℕ) : ℝ))

/-- Coeff k identity. -/
lemma coeffK_eq {q1 q2 m k : ℕ} [NeZero q1] [NeZero q2] [NeZero m] :
    qpMc q1 q2 k * nMc m k * qmc q1 q2 = coefK q1 q2 m k := by
  show ((((((q1 * q2) ^ k : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) *
      ((((((m ^ k : ℕ) : ℝ))⁻¹ : ℝ) : ℂ)) * (((q1 * q2 : ℕ) : ℂ))
      = (((q1 * q2 : ℕ) : ℂ)) /
        (((((((q1 * q2) ^ k * m ^ k : ℕ) : ℝ) : ℂ))))
  push_cast
  field_simp

/-- Thm coef. -/
abbrev thmCoef (q1 q2 m k : ℕ) : ℝ :=
  (((((q1 * q2) ^ (k + 1) * m ^ k : ℕ) : ℝ))⁻¹)

/-- N6idx. -/
abbrev TensorBasisIndex (q1 q2 m k : ℕ) : Type :=
  (Fin k → ZMod q1 × ZMod q2) × (Fin k → Fin m)

/-- S of. -/
def sOf {q1 q2 m : ℕ} (M1 : Fin m → ZMod q1) (M2 : Fin m → ZMod q2)
    {k : ℕ} (x : Fin k → ZMod q1 × ZMod q2) (B : Fin k → Fin m) : ZMod q1 × ZMod q2 :=
  ∑ r : Fin k, wOf M1 M2 (x r) (B r)

/-- S of apply. -/
lemma sOf_apply {q1 q2 m : ℕ} (M1 : Fin m → ZMod q1) (M2 : Fin m → ZMod q2)
    {k : ℕ} (x : Fin k → ZMod q1 × ZMod q2) (B : Fin k → Fin m) :
    sOf M1 M2 x B = ∑ r : Fin k, wOf M1 M2 (x r) (B r) := rfl

/-- Eta k. -/
def etaK {q1 q2 m : ℕ} (M1 : Fin m → ZMod q1) (M2 : Fin m → ZMod q2)
    {k : ℕ} (x : Fin k → ZMod q1 × ZMod q2) (s : ZMod q1 × ZMod q2) : ℕ :=
  (Finset.univ.filter (fun B : Fin k → Fin m => sOf M1 M2 x B = s)).card

/-- Eta k positivity. -/
lemma etaK_pos {q1 q2 m : ℕ} (M1 : Fin m → ZMod q1) (M2 : Fin m → ZMod q2)
    {k : ℕ} (x : Fin k → ZMod q1 × ZMod q2) (s : ZMod q1 × ZMod q2) {B : Fin k → Fin m}
    (hb : sOf M1 M2 x B = s) :
    0 < etaK M1 M2 x s :=
  Finset.card_pos.mpr ⟨B, by simp [hb]⟩

/-- Coset ket k. -/
def cosetKetK {q1 q2 m : ℕ} (c1 : Bichar q1) (c2 : Bichar q2)
    (M1 : Fin m → ZMod q1) (M2 : Fin m → ZMod q2) {k : ℕ}
    (x : Fin k → ZMod q1 × ZMod q2) (d : ZMod q1 × ZMod q2) : TensorBasisIndex q1 q2 m k → ℂ :=
  fun i => if i.1 = x
    then sqMc m k * pairing c1 c2 d (sOf M1 M2 x i.2)
    else 0

/-- Coset ket k apply. -/
lemma cosetKetK_apply {q1 q2 m : ℕ} (c1 : Bichar q1) (c2 : Bichar q2)
    (M1 : Fin m → ZMod q1) (M2 : Fin m → ZMod q2) {k : ℕ}
    (x : Fin k → ZMod q1 × ZMod q2) (d : ZMod q1 × ZMod q2)
    (i : TensorBasisIndex q1 q2 m k) :
    cosetKetK c1 c2 M1 M2 x d i
      = if i.1 = x
        then sqMc m k * pairing c1 c2 d (sOf M1 M2 x i.2)
        else 0 := rfl

/-- Ket bra coset ket k apply. -/
lemma ketBra_cosetKetK_apply {q1 q2 m : ℕ} (c1 : Bichar q1) (c2 : Bichar q2)
    (M1 : Fin m → ZMod q1) (M2 : Fin m → ZMod q2) {k : ℕ}
    (x : Fin k → ZMod q1 × ZMod q2) (d : ZMod q1 × ZMod q2)
    (i j : TensorBasisIndex q1 q2 m k) :
    ketBra (cosetKetK c1 c2 M1 M2 x d) i j
      = if i.1 = x ∧ j.1 = x then
          sqMc m k * pairing c1 c2 d (sOf M1 M2 x i.2) *
          conj (sqMc m k) *
          conj (pairing c1 c2 d (sOf M1 M2 x j.2))
        else 0 := by
  simp only [ketBra_apply, cosetKetK_apply]
  by_cases h1 : i.1 = x
  · by_cases h2 : j.1 = x
    · rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left (And.intro h1 h2), conj_mulD, conj_ofReal]; ring
    · rw [ite_eq_left h1, ite_eq_right h2,
        ite_eq_right (fun hc : i.1 = x ∧ j.1 = x => h2 hc.2),
        map_zero (starRingEnd ℂ), mul_zero]
  · rw [ite_eq_right h1, ite_eq_right (fun hc : i.1 = x ∧ j.1 = x => h1 hc.1), zero_mul]

/-- Rho state k. -/
def rhoStateK {q1 q2 m : ℕ} [NeZero q1] [NeZero q2] (c1 : Bichar q1) (c2 : Bichar q2)
    (M1 : Fin m → ZMod q1) (M2 : Fin m → ZMod q2) (k : ℕ)
    (d : ZMod q1 × ZMod q2) :
    Matrix (TensorBasisIndex q1 q2 m k) (TensorBasisIndex q1 q2 m k) ℂ :=
  qpMc q1 q2 k •
    ∑ x : Fin k → ZMod q1 × ZMod q2, ketBra (cosetKetK c1 c2 M1 M2 x d)

/-- Rho state k apply. -/
lemma rhoStateK_apply {q1 q2 m : ℕ} [NeZero q1] [NeZero q2] (c1 : Bichar q1) (c2 : Bichar q2)
    (M1 : Fin m → ZMod q1) (M2 : Fin m → ZMod q2) (k : ℕ)
    (d : ZMod q1 × ZMod q2) (i j : TensorBasisIndex q1 q2 m k) :
    rhoStateK c1 c2 M1 M2 k d i j
      = if i.1 = j.1 then
          qpMc q1 q2 k * sqMc m k * pairing c1 c2 d (sOf M1 M2 i.1 i.2) *
          conj (sqMc m k) *
          conj (pairing c1 c2 d (sOf M1 M2 j.1 j.2))
        else 0 := by
  rw [rhoStateK, Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply,
    Finset.sum_congr (M := ℂ) rfl
      (fun (x : Fin k → ZMod q1 × ZMod q2) (_ : x ∈ Finset.univ) =>
        ketBra_cosetKetK_apply c1 c2 M1 M2 x d i j),
    sum_if_pair]
  by_cases h : i.1 = j.1
  · split
    · simp only [h]; ring
    · exact absurd h (by assumption)
  · simp only [ite_eq_right h, mul_zero]

/-- Rho state k conjugate transpose identity. -/
lemma rhoStateK_conjTranspose_eq {q1 q2 m : ℕ} [NeZero q1] [NeZero q2]
    (c1 : Bichar q1) (c2 : Bichar q2) (M1 : Fin m → ZMod q1) (M2 : Fin m → ZMod q2)
    (k : ℕ) (d : ZMod q1 × ZMod q2) :
    (rhoStateK c1 c2 M1 M2 k d)ᴴ = rhoStateK c1 c2 M1 M2 k d := by
  rw [rhoStateK, Matrix.conjTranspose_smul, star_eq_conj, conj_ofReal,
    Matrix.conjTranspose_sum,
    Finset.sum_congr rfl
      (fun (x : Fin k → ZMod q1 × ZMod q2) (_ : x ∈ Finset.univ) =>
        ketBra_conjTranspose_eq (cosetKetK c1 c2 M1 M2 x d))]

/-- Rho state k is hermitian. -/
lemma rhoStateK_isHermitian {q1 q2 m : ℕ} [NeZero q1] [NeZero q2]
    (c1 : Bichar q1) (c2 : Bichar q2) (M1 : Fin m → ZMod q1) (M2 : Fin m → ZMod q2)
    (k : ℕ) (d : ZMod q1 × ZMod q2) :
    (rhoStateK c1 c2 M1 M2 k d).IsHermitian :=
  rhoStateK_conjTranspose_eq c1 c2 M1 M2 k d

/-- Rho state k positivity semidef. -/
lemma rhoStateK_posSemidef {q1 q2 m : ℕ} [NeZero q1] [NeZero q2]
    (c1 : Bichar q1) (c2 : Bichar q2) (M1 : Fin m → ZMod q1) (M2 : Fin m → ZMod q2)
    (k : ℕ) (d : ZMod q1 × ZMod q2) :
    (rhoStateK c1 c2 M1 M2 k d).PosSemidef := by
  rw [rhoStateK]
  exact PosSemidef_smulR _
    (Matrix.posSemidef_sum Finset.univ
      (fun (x : Fin k → ZMod q1 × ZMod q2) (_ : x ∈ Finset.univ) =>
        ketBra_posSemidef (cosetKetK c1 c2 M1 M2 x d)))
    (qpMr q1 q2 k) (by positivity)

/-- Rho state k trace. -/
lemma rhoStateK_trace {q1 q2 m : ℕ} [NeZero q1] [NeZero q2] [NeZero m]
    (c1 : Bichar q1) (c2 : Bichar q2) (M1 : Fin m → ZMod q1) (M2 : Fin m → ZMod q2)
    (k : ℕ) (d : ZMod q1 × ZMod q2) :
    (rhoStateK c1 c2 M1 M2 k d).trace = 1 := by
  have hm : (((m ^ k : ℕ) : ℝ)) ≠ 0 :=
    Nat.cast_ne_zero.mpr (pow_ne_zero k (NeZero.ne m))
  have hcq : (((((q1 * q2) ^ k : ℕ) : ℝ))) ≠ 0 :=
    Nat.cast_ne_zero.mpr (pow_ne_zero k
      (mul_ne_zero (NeZero.ne q1) (NeZero.ne q2)))
  have hket : ∀ x : Fin k → ZMod q1 × ZMod q2,
      (ketBra (cosetKetK c1 c2 M1 M2 x d)).trace = (1 : ℂ) := by
    intro x
    show (∑ i : TensorBasisIndex q1 q2 m k, ketBra (cosetKetK c1 c2 M1 M2 x d) i i) = 1
    have hbv : ∀ B : Fin k → Fin m,
        ketBra (cosetKetK c1 c2 M1 M2 x d) (x, B) (x, B) = nMc m k := by
      intro B
      rw [ketBra_apply, cosetKetK_apply, ite_eq_left rfl, mul_conj_mul_conj,
        sqrt_inv_mul_sqrt_inv' (m ^ k), pairing_mul_conj_self, mul_one]
    rw [Fintype.sum_prod_type, Finset.sum_eq_single (M := ℂ) x
      (fun x' _ hx' => ?_) (fun hn => absurd (Finset.mem_univ x) hn)]
    · rw [Finset.sum_congr (M := ℂ) rfl
          (fun (B : Fin k → Fin m) (_ : B ∈ Finset.univ) => hbv B),
        Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_pi,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin (k : ℕ),
        Fintype.card_fin (m : ℕ), natCast_eq_ofReal, ← Complex.ofReal_mul,
        Complex.ofReal_eq_one]
      exact mul_inv_cancel₀ hm
    · simp [ketBra_apply, cosetKetK_apply, ite_eq_right hx']
  rw [rhoStateK, Matrix.trace_smul, smul_eq_mul, Matrix.trace_sum,
    Finset.sum_congr (M := ℂ) rfl
      (fun (x : Fin k → ZMod q1 × ZMod q2) (_ : x ∈ Finset.univ) => hket x),
    Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ, Fintype.card_pi,
    Fintype.card_prod, ZMod.card, ZMod.card, Finset.prod_const, Finset.card_fin,
    natCast_eq_ofReal, ← Complex.ofReal_mul, Complex.ofReal_eq_one]
  exact inv_mul_cancel₀ hcq

/-- Avg state k. -/
def avgStateK {q1 q2 m : ℕ} [NeZero q1] [NeZero q2] (c1 : Bichar q1) (c2 : Bichar q2)
    (M1 : Fin m → ZMod q1) (M2 : Fin m → ZMod q2) (k : ℕ) :
    Matrix (TensorBasisIndex q1 q2 m k) (TensorBasisIndex q1 q2 m k) ℂ :=
  ∑ d : ZMod q1 × ZMod q2, rhoStateK c1 c2 M1 M2 k d

/-- Avg state k apply. -/
lemma avgStateK_apply {q1 q2 m k : ℕ} [NeZero q1] [NeZero q2] [NeZero m]
    (c1 : Bichar q1) (c2 : Bichar q2) (M1 : Fin m → ZMod q1) (M2 : Fin m → ZMod q2)
    (i j : TensorBasisIndex q1 q2 m k) :
    avgStateK c1 c2 M1 M2 k i j
      = if i.1 = j.1 ∧ sOf M1 M2 i.1 i.2 = sOf M1 M2 j.1 j.2
        then coefK q1 q2 m k else 0 := by
  show (∑ d : ZMod q1 × ZMod q2, rhoStateK c1 c2 M1 M2 k d) i j = _
  rw [Matrix.sum_apply, Finset.sum_congr rfl
    (fun (d : ZMod q1 × ZMod q2) (_ : d ∈ Finset.univ) =>
      rhoStateK_apply c1 c2 M1 M2 k d i j)]
  by_cases hxy : i.1 = j.1
  · simp only [ite_eq_left hxy]
    have hm : (0:ℝ) < (((m ^ k : ℕ) : ℝ)) :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero (pow_ne_zero k (NeZero.ne m)))
    have hcoef : conj (sqMc m k) * sqMc m k = nMc m k := by
      rw [conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_inj]
      field_simp [Real.mul_self_sqrt hm.le, Real.sqrt_ne_zero'.mpr hm]
      rw [pow_two, Real.mul_self_sqrt hm.le]
    have hterm : ∀ d : ZMod q1 × ZMod q2,
        qpMc q1 q2 k * sqMc m k * pairing c1 c2 d (sOf M1 M2 i.1 i.2) *
          conj (sqMc m k) *
          conj (pairing c1 c2 d (sOf M1 M2 j.1 j.2))
        = qpMc q1 q2 k * nMc m k *
          (pairing c1 c2 d (sOf M1 M2 i.1 i.2) *
            conj (pairing c1 c2 d (sOf M1 M2 j.1 j.2))) := by
      intro d
      rw [← hcoef]; ring
    have hstep1 : (∑ d : ZMod q1 × ZMod q2,
        qpMc q1 q2 k * sqMc m k * pairing c1 c2 d (sOf M1 M2 i.1 i.2) *
          conj (sqMc m k) *
          conj (pairing c1 c2 d (sOf M1 M2 j.1 j.2))
      = (∑ d : ZMod q1 × ZMod q2,
        qpMc q1 q2 k * nMc m k *
          (pairing c1 c2 d (sOf M1 M2 i.1 i.2) *
            conj (pairing c1 c2 d (sOf M1 M2 j.1 j.2))))) :=
      Finset.sum_congr (M := ℂ) rfl
        (fun (d : ZMod q1 × ZMod q2) (_ : d ∈ Finset.univ) => hterm d)
    have hfact : (∑ d : ZMod q1 × ZMod q2,
        qpMc q1 q2 k * nMc m k *
          (pairing c1 c2 d (sOf M1 M2 i.1 i.2) *
            conj (pairing c1 c2 d (sOf M1 M2 j.1 j.2))))
      = qpMc q1 q2 k * nMc m k *
        (∑ d : ZMod q1 × ZMod q2,
          (pairing c1 c2 d (sOf M1 M2 i.1 i.2) *
            conj (pairing c1 c2 d (sOf M1 M2 j.1 j.2)))) :=
      (Finset.mul_sum _ _ _).symm
    refine Eq.trans hstep1 ?_
    rw [hfact, sum_pairing]
    rcases eq_or_ne (sOf M1 M2 i.1 i.2) (sOf M1 M2 j.1 j.2) with hw | hw
    · rw [ite_eq_left hw, ite_eq_left (And.intro hxy hw), coeffK_eq]
    · rw [ite_eq_right hw, mul_zero,
        ite_eq_right (fun hc : i.1 = j.1 ∧ sOf M1 M2 i.1 i.2 = sOf M1 M2 j.1 j.2 => hw hc.2)]
  · simp only [ite_eq_right hxy]
    rw [Finset.sum_eq_zero (fun (d : ZMod q1 × ZMod q2) (_ : d ∈ Finset.univ) => rfl),
      ite_eq_right (fun hc : i.1 = j.1 ∧ sOf M1 M2 i.1 i.2 = sOf M1 M2 j.1 j.2 => hxy hc.1)]

/-- Avg state k trace. -/
lemma avgStateK_trace {q1 q2 m k : ℕ} [NeZero q1] [NeZero q2] [NeZero m]
    (c1 : Bichar q1) (c2 : Bichar q2) (M1 : Fin m → ZMod q1) (M2 : Fin m → ZMod q2) :
    (avgStateK c1 c2 M1 M2 k).trace = qmc q1 q2 := by
  show (∑ d : ZMod q1 × ZMod q2, rhoStateK c1 c2 M1 M2 k d).trace = _
  rw [Matrix.trace_sum,
    Finset.sum_congr (M := ℂ) rfl
      (fun (d : ZMod q1 × ZMod q2) (_ : d ∈ Finset.univ) =>
        rhoStateK_trace c1 c2 M1 M2 k d),
    Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ, Fintype.card_prod,
    ZMod.card, ZMod.card]

/-- Swket k. -/
def SWketK {q1 q2 m : ℕ} (M1 : Fin m → ZMod q1) (M2 : Fin m → ZMod q2)
    {k : ℕ} (x : Fin k → ZMod q1 × ZMod q2) (s : ZMod q1 × ZMod q2) : TensorBasisIndex q1 q2 m k → ℂ :=
  fun i => if i.1 = x ∧
      i.2 ∈ Finset.univ.filter (fun B : Fin k → Fin m => sOf M1 M2 x B = s)
    then (((((etaK M1 M2 x s : ℕ) : ℝ).sqrt)⁻¹ : ℝ) : ℂ)
    else 0

/-- Ket bra swket k apply. -/
lemma ketBra_SWketK_apply {q1 q2 m : ℕ} (M1 : Fin m → ZMod q1) (M2 : Fin m → ZMod q2)
    {k : ℕ} (x : Fin k → ZMod q1 × ZMod q2) (s : ZMod q1 × ZMod q2) (i j : TensorBasisIndex q1 q2 m k) :
    ketBra (SWketK M1 M2 x s) i j
      = if i.1 = x ∧ j.1 = x ∧ sOf M1 M2 x i.2 = s ∧ sOf M1 M2 x j.2 = s
        then ((((etaK M1 M2 x s : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) else 0 := by
  simp only [ketBra_apply, SWketK, Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases h1 : i.1 = x ∧ sOf M1 M2 x i.2 = s
  · by_cases h2 : j.1 = x ∧ sOf M1 M2 x j.2 = s
    · rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left ⟨h1.1, h2.1, h1.2, h2.2⟩,
        sqrt_inv_mul_sqrt_inv' (etaK M1 M2 x s)]
    · rw [ite_eq_left h1, ite_eq_right h2,
        ite_eq_right (fun hc : i.1 = x ∧ j.1 = x ∧ sOf M1 M2 x i.2 = s ∧
          sOf M1 M2 x j.2 = s => h2 ⟨hc.2.1, hc.2.2.2⟩),
        map_zero (starRingEnd ℂ), mul_zero]
  · rw [ite_eq_right h1,
      ite_eq_right (fun hc : i.1 = x ∧ j.1 = x ∧ sOf M1 M2 x i.2 = s ∧
        sOf M1 M2 x j.2 = s => h1 ⟨hc.1, hc.2.2.1⟩), zero_mul]

/-- Avg state k identity diag. -/
lemma avgStateK_eq_diag {q1 q2 m k : ℕ} [NeZero q1] [NeZero q2] [NeZero m]
    (c1 : Bichar q1) (c2 : Bichar q2) (M1 : Fin m → ZMod q1) (M2 : Fin m → ZMod q2) :
    avgStateK c1 c2 M1 M2 k
      = coefK q1 q2 m k •
        ∑ x : Fin k → ZMod q1 × ZMod q2, ∑ s : ZMod q1 × ZMod q2,
          (((etaK M1 M2 x s : ℕ) : ℂ)) • ketBra (SWketK M1 M2 x s) := by
  funext i j
  have hentry : ∀ x : Fin k → ZMod q1 × ZMod q2, ∀ s : ZMod q1 × ZMod q2,
      ((((etaK M1 M2 x s : ℕ) : ℂ)) • ketBra (SWketK M1 M2 x s)) i j
        = if i.1 = x ∧ j.1 = x ∧ sOf M1 M2 x i.2 = s ∧ sOf M1 M2 x j.2 = s
          then (1 : ℂ) else 0 := by
    intro x s
    rw [Matrix.smul_apply, smul_eq_mul, ketBra_SWketK_apply]
    by_cases h1 : i.1 = x ∧ sOf M1 M2 x i.2 = s
    · by_cases h2 : j.1 = x ∧ sOf M1 M2 x j.2 = s
      · have hwpos : 0 < etaK M1 M2 x s := etaK_pos M1 M2 x s h1.2
        rw [ite_eq_left ⟨h1.1, h2.1, h1.2, h2.2⟩, ite_eq_left ⟨h1.1, h2.1, h1.2, h2.2⟩]
        exact cast_mul_cast_inv (etaK M1 M2 x s) (Nat.ne_of_gt hwpos)
      · rw [ite_eq_right (fun hc : i.1 = x ∧ j.1 = x ∧ sOf M1 M2 x i.2 = s ∧
          sOf M1 M2 x j.2 = s => h2 ⟨hc.2.1, hc.2.2.2⟩),
          ite_eq_right (fun hc : i.1 = x ∧ j.1 = x ∧ sOf M1 M2 x i.2 = s ∧
          sOf M1 M2 x j.2 = s => h2 ⟨hc.2.1, hc.2.2.2⟩), mul_zero]
    · rw [ite_eq_right (fun hc : i.1 = x ∧ j.1 = x ∧ sOf M1 M2 x i.2 = s ∧
        sOf M1 M2 x j.2 = s => h1 ⟨hc.1, hc.2.2.1⟩),
        ite_eq_right (fun hc : i.1 = x ∧ j.1 = x ∧ sOf M1 M2 x i.2 = s ∧
        sOf M1 M2 x j.2 = s => h1 ⟨hc.1, hc.2.2.1⟩), mul_zero]
  rw [avgStateK_apply, Matrix.smul_apply, smul_eq_mul]
  simp only [Matrix.sum_apply, hentry]
  by_cases hij : i.1 = j.1
  · rcases eq_or_ne (sOf M1 M2 i.1 i.2) (sOf M1 M2 j.1 j.2) with hw | hw
    · have hC : i.1 = i.1 ∧ sOf M1 M2 i.1 i.2 = sOf M1 M2 i.1 j.2 :=
        ⟨rfl, hw.trans (congrArg (fun x => sOf M1 M2 x j.2) hij).symm⟩
      rw [quad_indicator_sum_dep i.1 j.1 (fun x => sOf M1 M2 x i.2)
          (fun x => sOf M1 M2 x j.2),
        ← hij, ite_eq_left hC, ite_eq_left hC, mul_one]
    · rw [quad_indicator_sum_dep i.1 j.1 (fun x => sOf M1 M2 x i.2)
        (fun x => sOf M1 M2 x j.2),
        ite_eq_right (fun hc : i.1 = j.1 ∧ sOf M1 M2 i.1 i.2 = sOf M1 M2 j.1 j.2 => hw hc.2),
        ite_eq_right (by
          intro hc
          exact hw (hc.2.trans (congrArg (fun x => sOf M1 M2 x j.2) hij))),
        mul_zero]
  · rw [quad_indicator_sum_dep i.1 j.1 (fun x => sOf M1 M2 x i.2)
      (fun x => sOf M1 M2 x j.2),
      ite_eq_right (fun hc : i.1 = j.1 ∧ sOf M1 M2 i.1 i.2 = sOf M1 M2 j.1 j.2 => hij hc.1),
      ite_eq_right (fun hc : i.1 = j.1 ∧ sOf M1 M2 i.1 i.2 = sOf M1 M2 i.1 j.2 => hij hc.1),
      mul_zero]

/-- Sum eta k identity cardinality. -/
lemma sum_etaK_eq_card {q1 q2 m : ℕ} [NeZero q1] [NeZero q2]
    (M1 : Fin m → ZMod q1) (M2 : Fin m → ZMod q2)
    {k : ℕ} (x : Fin k → ZMod q1 × ZMod q2) :
    (∑ s : ZMod q1 × ZMod q2, etaK M1 M2 x s) = m ^ k := by
  have h := Finset.sum_card_fiberwise_eq_card_filter
    (s := (Finset.univ : Finset (Fin k → Fin m)))
    (t := (Finset.univ : Finset (ZMod q1 × ZMod q2))) (g := sOf M1 M2 x)
  simp at h
  simpa [etaK] using h

/-- Sqrt eta k. -/
def sqrtEtaK {q1 q2 m : ℕ} (M1 : Fin m → ZMod q1) (M2 : Fin m → ZMod q2)
    {k : ℕ} (x : Fin k → ZMod q1 × ZMod q2) (s : ZMod q1 × ZMod q2) : ℝ :=
  Real.sqrt ((etaK M1 M2 x s : ℕ) : ℝ)

/-- Sqrt sum k. -/
def sqrtSumK {q1 q2 m : ℕ} [NeZero q1] [NeZero q2]
    (M1 : Fin m → ZMod q1) (M2 : Fin m → ZMod q2) {k : ℕ}
    (x : Fin k → ZMod q1 × ZMod q2) : ℝ :=
  ∑ s : ZMod q1 × ZMod q2, sqrtEtaK M1 M2 x s

/-- Psucc formula k. -/
def psuccFormulaK {q1 q2 m : ℕ} [NeZero q1] [NeZero q2]
    (M1 : Fin m → ZMod q1) (M2 : Fin m → ZMod q2) (k : ℕ) : ℝ :=
  thmCoef q1 q2 m k *
    ∑ x : Fin k → ZMod q1 × ZMod q2, (sqrtSumK M1 M2 x) ^ 2

/-- Sqrt sum k square lower bound sum eta. -/
lemma sqrtSumK_sq_ge_sum_eta {q1 q2 m : ℕ} [NeZero q1] [NeZero q2]
    (M1 : Fin m → ZMod q1) (M2 : Fin m → ZMod q2) {k : ℕ}
    (x : Fin k → ZMod q1 × ZMod q2) :
    (sqrtSumK M1 M2 x) ^ 2
      ≥ (∑ s : ZMod q1 × ZMod q2, ((etaK M1 M2 x s : ℕ) : ℝ)) := by
  have h1 : ∀ s : ZMod q1 × ZMod q2, sqrtEtaK M1 M2 x s ≤ sqrtSumK M1 M2 x :=
    fun s => Finset.single_le_sum (f := fun s => sqrtEtaK M1 M2 x s)
      (fun s (_ : s ∈ Finset.univ) => Real.sqrt_nonneg _) (Finset.mem_univ s)
  have hnn : ∀ s : ZMod q1 × ZMod q2, (0 : ℝ) ≤ sqrtEtaK M1 M2 x s :=
    fun s => Real.sqrt_nonneg _
  have hsumnn : (0 : ℝ) ≤ sqrtSumK M1 M2 x :=
    Finset.sum_nonneg (fun s (_ : s ∈ Finset.univ) => Real.sqrt_nonneg _)
  calc (sqrtSumK M1 M2 x) ^ 2
      = sqrtSumK M1 M2 x * ∑ s : ZMod q1 × ZMod q2, sqrtEtaK M1 M2 x s := by
        rw [sqrtSumK, pow_two]
    _ = ∑ s : ZMod q1 × ZMod q2, sqrtSumK M1 M2 x * sqrtEtaK M1 M2 x s :=
        Finset.mul_sum _ _ _
    _ ≥ ∑ s : ZMod q1 × ZMod q2, sqrtEtaK M1 M2 x s * sqrtEtaK M1 M2 x s :=
        Finset.sum_le_sum (fun s (_ : s ∈ Finset.univ) =>
          mul_le_mul (h1 s) (le_refl _) (hnn s) (hsumnn))
    _ = ∑ s : ZMod q1 × ZMod q2, ((etaK M1 M2 x s : ℕ) : ℝ) := by
        refine Finset.sum_congr rfl (fun s (_ : s ∈ Finset.univ) => ?_)
        have hs : sqrtEtaK M1 M2 x s * sqrtEtaK M1 M2 x s
            = ((etaK M1 M2 x s : ℕ) : ℝ) := by
          show Real.sqrt (((etaK M1 M2 x s : ℕ) : ℝ))
              * Real.sqrt (((etaK M1 M2 x s : ℕ) : ℝ)) = ((etaK M1 M2 x s : ℕ) : ℝ)
          rw [Real.mul_self_sqrt (Nat.cast_nonneg _)]
        rw [hs]

/-- Psucc formula k lower bound. -/
lemma psuccFormulaK_ge {q1 q2 m k : ℕ} [NeZero q1] [NeZero q2] [NeZero m]
    (M1 : Fin m → ZMod q1) (M2 : Fin m → ZMod q2) :
    psuccFormulaK M1 M2 k ≥ (((q1 * q2 : ℕ) : ℝ))⁻¹ := by
  have hQ : (((q1 * q2 : ℕ) : ℝ)) ≠ 0 :=
    Nat.cast_ne_zero.mpr (mul_ne_zero (NeZero.ne q1) (NeZero.ne q2))
  have hM : (((m : ℕ) : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  have hMM : (((m : ℕ) : ℝ) ^ k) ≠ 0 := pow_ne_zero k hM
  have hcard : (Fintype.card (Fin k → ZMod q1 × ZMod q2) : ℕ) = (q1 * q2) ^ k := by
    rw [Fintype.card_pi, Fintype.card_prod, ZMod.card, ZMod.card, Finset.prod_const,
      Finset.card_fin]
  have hsum : ((((((q1 * q2) ^ k * m ^ k : ℕ) : ℝ))))
      ≤ (∑ x : Fin k → ZMod q1 × ZMod q2, (sqrtSumK M1 M2 x) ^ 2) := by
    have h1 : (∑ x : Fin k → ZMod q1 × ZMod q2, (((m ^ k : ℕ) : ℝ)))
        = ((Fintype.card (Fin k → ZMod q1 × ZMod q2) : ℕ) : ℝ) * (((m ^ k : ℕ) : ℝ)) := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
    have h2 : ((((((q1 * q2) ^ k * m ^ k : ℕ) : ℝ))))
        = (∑ x : Fin k → ZMod q1 × ZMod q2, (((m ^ k : ℕ) : ℝ))) := by
      rw [h1, hcard, ← Nat.cast_mul]
    have helem : ∀ x : Fin k → ZMod q1 × ZMod q2,
        ((m ^ k : ℕ) : ℝ) ≤ (sqrtSumK M1 M2 x) ^ 2 := by
      intro x
      rw [← sum_etaK_eq_card M1 M2 x, Nat.cast_sum]
      exact sqrtSumK_sq_ge_sum_eta M1 M2 x
    rw [h2]
    exact Finset.sum_le_sum (fun x (_ : x ∈ Finset.univ) => helem x)
  calc psuccFormulaK M1 M2 k
      = thmCoef q1 q2 m k * ∑ x : Fin k → ZMod q1 × ZMod q2, (sqrtSumK M1 M2 x) ^ 2 :=
        rfl
    _ ≥ thmCoef q1 q2 m k * ((((((q1 * q2) ^ k * m ^ k : ℕ) : ℝ)))) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ ≥ (((q1 * q2 : ℕ) : ℝ))⁻¹ := by
        have hkey : ∀ (Q M : ℝ), Q ≠ 0 → M ≠ 0 → ∀ k : ℕ,
            (Q ^ (k + 1) * M ^ k)⁻¹ * (M ^ k * Q ^ k) = Q⁻¹ := by
          intro Q M hQ hM k
          rw [mul_inv, mul_assoc ((Q ^ (k + 1))⁻¹) ((M ^ k)⁻¹) (M ^ k * Q ^ k),
            ← mul_assoc (M ^ k)⁻¹ (M ^ k) (Q ^ k),
            inv_mul_cancel₀ (pow_ne_zero k hM), one_mul,
            pow_succ, mul_inv, mul_right_comm ((Q ^ k)⁻¹) (Q⁻¹) (Q ^ k),
            inv_mul_cancel₀ (pow_ne_zero k hQ), one_mul]
        have hcoef : (thmCoef q1 q2 m k)
            = ((((q1 * q2 : ℕ) : ℝ) ^ (k + 1) * (((m : ℕ) : ℝ) ^ k))⁻¹) := by
          simp only [thmCoef]
          push_cast
          rfl
        have hx : ((((((q1 * q2) ^ k * m ^ k : ℕ) : ℝ))))
            = (((m : ℕ) : ℝ) ^ k * (((q1 * q2 : ℕ) : ℝ) ^ k)) := by
          push_cast
          ring
        rw [hcoef, hx, hkey (((q1 * q2 : ℕ) : ℝ)) (((m : ℕ) : ℝ)) hQ hM k]

/-- Per hyp phase k. -/
def perHypPhaseK {q1 q2 m : ℕ} [NeZero q1] [NeZero q2]
    (c1 : Bichar q1) (c2 : Bichar q2) (M1 : Fin m → ZMod q1) (M2 : Fin m → ZMod q2)
    (k : ℕ) (d : ZMod q1 × ZMod q2) : ℝ :=
  thmCoef q1 q2 m k *
    ∑ x : Fin k → ZMod q1 × ZMod q2, ∑ s : ZMod q1 × ZMod q2, ∑ t : ZMod q1 × ZMod q2,
      (pairing c1 c2 d (s - t) * conj (pairing c1 c2 d (s - t))).re *
        Real.sqrt (((etaK M1 M2 x s : ℕ) * (etaK M1 M2 x t : ℕ) : ℕ) : ℝ)

/-- Tensor-ensemble phase success is a normalized square-root sum of tensor fiber counts. -/
theorem tensor_phase_success_eq {q1 q2 m : ℕ} [NeZero q1] [NeZero q2]
    (c1 : Bichar q1) (c2 : Bichar q2) (M1 : Fin m → ZMod q1) (M2 : Fin m → ZMod q2)
    (k : ℕ) (d : ZMod q1 × ZMod q2) :
    perHypPhaseK c1 c2 M1 M2 k d = psuccFormulaK M1 M2 k := by
  have hx : ∀ x : Fin k → ZMod q1 × ZMod q2,
      (∑ s : ZMod q1 × ZMod q2, ∑ t : ZMod q1 × ZMod q2,
        (pairing c1 c2 d (s - t) * conj (pairing c1 c2 d (s - t))).re *
          Real.sqrt (((etaK M1 M2 x s : ℕ) * (etaK M1 M2 x t : ℕ) : ℕ) : ℝ))
      = (sqrtSumK M1 M2 x) ^ 2 := by
    intro x
    have h2 : ∀ s : ZMod q1 × ZMod q2,
        (∑ t : ZMod q1 × ZMod q2,
          (pairing c1 c2 d (s - t) * conj (pairing c1 c2 d (s - t))).re *
            Real.sqrt (((etaK M1 M2 x s : ℕ) * (etaK M1 M2 x t : ℕ) : ℕ) : ℝ))
        = Real.sqrt ((etaK M1 M2 x s : ℕ) : ℝ) * (sqrtSumK M1 M2 x) := by
      intro s
      rw [sqrtSumK, Finset.mul_sum]
      refine Finset.sum_congr (M := ℝ) rfl
        (fun (t : ZMod q1 × ZMod q2) (_ : t ∈ Finset.univ) => ?_)
      rw [show pairing c1 c2 d (s - t) * conj (pairing c1 c2 d (s - t)) = (1 : ℂ)
          from pairing_mul_conj_self c1 c2 d (s - t), Complex.one_re, one_mul,
        Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _)]
      simp only [sqrtEtaK]
    rw [Finset.sum_congr (M := ℝ) rfl (fun s (_ : s ∈ Finset.univ) => h2 s),
      ← Finset.sum_mul, sqrtSumK, pow_two]
    exact mul_comm (∑ s : ZMod q1 × ZMod q2, sqrtEtaK M1 M2 x s) (sqrtSumK M1 M2 x)
  rw [perHypPhaseK, psuccFormulaK]
  congr 1
  refine Finset.sum_congr (M := ℝ) rfl
    (fun (x : Fin k → ZMod q1 × ZMod q2) (_ : x ∈ Finset.univ) => hx x)

/-- The tensor phase expression has the same value at every hidden label. -/
def LabelIndependentTensorPhaseSuccess {q1 q2 m : ℕ} [NeZero q1] [NeZero q2]
    (c1 : Bichar q1) (c2 : Bichar q2) (M1 : Fin m → ZMod q1) (M2 : Fin m → ZMod q2)
    (k : ℕ) : Prop :=
  ∀ d : ZMod q1 × ZMod q2, perHypPhaseK c1 c2 M1 M2 k d = psuccFormulaK M1 M2 k

/-- Tensor phase success identity for all labels. -/
theorem tensor_phase_success_eq_for_all_labels {q1 q2 m k : ℕ} [NeZero q1] [NeZero q2]
    (c1 : Bichar q1) (c2 : Bichar q2) (M1 : Fin m → ZMod q1) (M2 : Fin m → ZMod q2) :
    LabelIndependentTensorPhaseSuccess c1 c2 M1 M2 k := fun d => tensor_phase_success_eq c1 c2 M1 M2 k d

/-- Per hyp phase k d independent. -/
theorem perHypPhaseK_d_independent {q1 q2 m k : ℕ} [NeZero q1] [NeZero q2]
    (c1 : Bichar q1) (c2 : Bichar q2) (M1 : Fin m → ZMod q1) (M2 : Fin m → ZMod q2)
    (d d' : ZMod q1 × ZMod q2) :
    perHypPhaseK c1 c2 M1 M2 k d = perHypPhaseK c1 c2 M1 M2 k d' := by
  rw [tensor_phase_success_eq c1 c2 M1 M2 k d, tensor_phase_success_eq c1 c2 M1 M2 k d']

/-- Optimality domain. -/
def OptimalityDomain (q1 q2 m k : ℕ) : Prop := m ^ k ≤ (q1 * q2) ^ 2

/-- The tensor success formula is achievable and maximal on the supplied domain. -/
def OptimalTensorSuccessOnDomain {q1 q2 m : ℕ} [NeZero q1] [NeZero q2]
    (c1 : Bichar q1) (c2 : Bichar q2) (M1 : Fin m → ZMod q1) (M2 : Fin m → ZMod q2)
    (k : ℕ) (_hdom : m ^ k ≤ (q1 * q2) ^ 2) : Prop :=
  ∃ M : POVM (ZMod q1 × ZMod q2) (TensorBasisIndex q1 q2 m k),
    succProb (ZMod q1 × ZMod q2) (TensorBasisIndex q1 q2 m k) M
        (fun d => rhoStateK c1 c2 M1 M2 k d) = psuccFormulaK M1 M2 k ∧
    ∀ M' : POVM (ZMod q1 × ZMod q2) (TensorBasisIndex q1 q2 m k),
      succProb (ZMod q1 × ZMod q2) (TensorBasisIndex q1 q2 m k) M'
          (fun d => rhoStateK c1 c2 M1 M2 k d)
        ≤ succProb (ZMod q1 × ZMod q2) (TensorBasisIndex q1 q2 m k) M
            (fun d => rhoStateK c1 c2 M1 M2 k d)

/-- Nu density. -/
def nuDensity (m k q1 q2 : ℕ) : ℝ :=
  ((k : ℝ) * Real.logb 2 (((m : ℕ) : ℝ))) / Real.logb 2 ((((q1 * q2 : ℕ) : ℝ)))

/-- Fail bound rhs. -/
def failBoundRHS (m k q1 q2 : ℕ) : ℝ :=
  Real.exp (-((1 - nuDensity m k q1 q2) *
    Real.logb 2 ((((q1 * q2 : ℕ) : ℝ)))) * Real.log 2)

/-- Fail bound statement. -/
def FailBound_statement {q1 q2 m : ℕ} [NeZero q1] [NeZero q2]
    (c1 : Bichar q1) (c2 : Bichar q2) (M1 : Fin m → ZMod q1) (M2 : Fin m → ZMod q2)
    (k : ℕ) : Prop :=
  nuDensity m k q1 q2 < 1 → ∀ M : POVM (ZMod q1 × ZMod q2) (TensorBasisIndex q1 q2 m k),
    succProb (ZMod q1 × ZMod q2) (TensorBasisIndex q1 q2 m k) M
        (fun d => rhoStateK c1 c2 M1 M2 k d)
      ≤ failBoundRHS m k q1 q2

end Qatlib.Concepts.SemidirectHSP.TensorEnsemble
