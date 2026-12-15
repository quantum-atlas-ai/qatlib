/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.RCLike.Basic
public import Qatlib.Concepts.Algebraic.HiddenStructure.SemidirectHSP.GroupActions.DihedralAction
public import Qatlib.Concepts.Algebraic.HiddenStructure.SemidirectHSP.CosetStates.DihedralCosets

/-!
# Finite dihedral coset ensembles

Constructs finite matrices for normalized dihedral coset states, with explicit
entries, positivity and trace. The Fourier expressions use finite index sums.
-/

@[expose] public section

set_option autoImplicit false

open ComplexOrder ComplexConjugate Complex Matrix Finset

noncomputable section

namespace Qatlib.Concepts.SemidirectHSP.DihedralEnsemble

open DihedralCosets

/-- Star identity conjugate. -/
lemma star_eq_conj (z : ℂ) : star z = conj z := rfl

/-- Conjugate multiplication d. -/
lemma conj_mulD (z w : ℂ) : conj (z * w) = conj z * conj w :=
  map_mul (starRingEnd ℂ) z w

/-- Ket bra conjugate transpose identity. -/
lemma ketBra_conjTranspose_eq {n : Type} (v : n → ℂ) : (ketBra v)ᴴ = ketBra v := by
  funext i j
  simp only [Matrix.conjTranspose_apply, ketBra_apply]
  rw [star_eq_conj, conj_mulD, Complex.conj_conj]
  exact mul_comm _ _

/-- Ket bra is hermitian. -/
lemma ketBra_isHermitian {n : Type} (v : n → ℂ) : (ketBra v).IsHermitian :=
  ketBra_conjTranspose_eq v

/-- Ket bra apply zero. -/
lemma ketBra_apply_zero {n : Type} [DecidableEq n] {g i j : n}
    (h : i ≠ g ∨ j ≠ g) : ketBra (ketOf g) i j = 0 := by
  rw [ketBra_apply]
  rcases h with h | h
  · rw [ketOf_ne h, zero_mul]
  · rw [ketOf_ne h, map_zero (starRingEnd ℂ), mul_zero]

/-- Ket of dot product. -/
lemma ketOf_dotProduct {n : Type} [Fintype n] [DecidableEq n] (g : n) (x : n → ℂ) :
    star x ⬝ᵥ ketOf g = conj (x g) := by
  show (∑ i, star x i * ketOf g i) = _
  rw [Finset.sum_eq_single g (fun i _ hi => by simp [ketOf_ne hi])
    (fun hn => absurd (Finset.mem_univ g) hn), ketOf_self, mul_one]
  exact star_eq_conj (x g)

/-- Ket of star dot product. -/
lemma ketOf_star_dotProduct {n : Type} [Fintype n] [DecidableEq n] (g : n) (x : n → ℂ) :
    star (ketOf g) ⬝ᵥ x = x g := by
  show (∑ i, star (ketOf g i) * x i) = _
  rw [Finset.sum_eq_single g (fun i _ hi => by simp [ketOf_ne hi])
    (fun hn => absurd (Finset.mem_univ g) hn), ketOf_self, star_one, one_mul]

/-- Dot product star. -/
lemma dotProduct_star {n : Type} [Fintype n] (v x : n → ℂ) :
    star v ⬝ᵥ x = conj (star x ⬝ᵥ v) := by
  have h := Matrix.star_dotProduct_star v (star x)
  rw [star_star x] at h
  rw [h]
  exact star_eq_conj _

/-- Dot product ket bra multiplication vec. -/
lemma dotProduct_ketBra_mulVec {n : Type} [Fintype n] (v x : n → ℂ) :
    star x ⬝ᵥ (ketBra v *ᵥ x) = (star x ⬝ᵥ v) * (star v ⬝ᵥ x) := by
  have h1 : ∀ i, (ketBra v *ᵥ x) i = v i * (star v ⬝ᵥ x) := by
    intro i
    simp only [Matrix.mulVec, ketBra, Matrix.of_apply, dotProduct]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => mul_assoc _ _ _
  calc star x ⬝ᵥ (ketBra v *ᵥ x)
      = ∑ i, star x i * (ketBra v *ᵥ x) i := rfl
    _ = ∑ i, star x i * (v i * (star v ⬝ᵥ x)) := Finset.sum_congr rfl (fun i _ => by rw [h1 i])
    _ = (∑ i, star x i * v i) * (star v ⬝ᵥ x) := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => (mul_assoc _ _ _).symm
    _ = (star x ⬝ᵥ v) * (star v ⬝ᵥ x) := rfl

/-- Ket bra positivity semidef. -/
lemma ketBra_posSemidef {n : Type} [Fintype n] (v : n → ℂ) : (ketBra v).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (ketBra_isHermitian v) ?_
  intro x
  rw [dotProduct_ketBra_mulVec, dotProduct_star, ← Complex.normSq_eq_conj_mul_self]
  exact RCLike.ofReal_nonneg.mpr (Complex.normSq_nonneg _)

/-- Positivity semidef smul r. -/
lemma PosSemidef_smulR {m : Type} [Fintype m] (M : Matrix m m ℂ) (hM : M.PosSemidef)
    (r : ℝ) (hr : 0 ≤ r) : (((r : ℂ)) • M).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
  · show ((((r : ℂ)) • M)ᴴ) = ((r : ℂ)) • M
    rw [Matrix.conjTranspose_smul, star_eq_conj, conj_ofReal,
      show Mᴴ = M from hM.isHermitian]
  · intro x
    obtain ⟨hzre, hzim⟩ := RCLike.le_iff_re_im.mp (hM.dotProduct_mulVec_nonneg x)
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, RCLike.le_iff_re_im]
    refine ⟨?_, ?_⟩
    · show (0 : ℝ) ≤ Complex.re ((r : ℂ) * (star x ⬝ᵥ (M *ᵥ x)))
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      exact mul_nonneg hr hzre
    · show (0 : ℝ) = Complex.im ((r : ℂ) * (star x ⬝ᵥ (M *ᵥ x)))
      rw [Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, zero_mul, add_zero]
      rw [show Complex.im (star x ⬝ᵥ (M *ᵥ x)) = 0 from
        hzim.symm.trans (show RCLike.im (0 : ℂ) = 0 from map_zero _)]
      norm_num

section Dihedral

variable (N : ℕ) [NeZero N]

/-- The explicit finite type of dihedral elements has cardinality twice that of its cyclic factor. -/
lemma fintype_card_dihedral : Fintype.card (Qatlib.Concepts.SemidirectHSP.CyclicActions.DihedralSemidirect N) = 2 * N := by
  rw [← Nat.card_eq_fintype_card]
  exact Qatlib.Concepts.SemidirectHSP.CyclicActions.card_dihedralSemidirect N

omit [NeZero N] in
/-- Coset rep inequality left. -/
lemma cosetRep_ne_left {d d' : ZMod N} (t t') (h : d ≠ d') :
    cosetRep N d t ≠ cosetRep N d' t' := fun hc =>
  h (cosetRep_left_injective N t t' hc)

omit [NeZero N] in
/-- Coset rep inequality right. -/
lemma cosetRep_ne_right {d : ZMod N} {u u' : ZMod 2} (h : u ≠ u') :
    cosetRep N d u ≠ cosetRep N d u' := by
  intro hc
  apply h
  exact Multiplicative.ofAdd.injective
    (show Multiplicative.ofAdd u = Multiplicative.ofAdd u' from
      congrArg SemidirectProduct.right hc)

omit [NeZero N] in
/-- Multiplication refl elt injective. -/
lemma mul_reflElt_injective : Function.Injective
    (fun g : Qatlib.Concepts.SemidirectHSP.CyclicActions.DihedralSemidirect N => g * reflElt N) := by
  intro g g' hc
  have h1 : g * reflElt N = g' * reflElt N := hc
  calc g = g * reflElt N * (reflElt N)⁻¹ := by
        rw [mul_assoc, reflElt_inv, reflElt_sq, mul_one]
    _ = g' * reflElt N * (reflElt N)⁻¹ := by rw [h1]
    _ = g' := by rw [mul_assoc, reflElt_inv, reflElt_sq, mul_one]

/-- Coset state. -/
def cosetState (d : ZMod N) (t : ZMod 2) :
    Matrix (Qatlib.Concepts.SemidirectHSP.CyclicActions.DihedralSemidirect N) (Qatlib.Concepts.SemidirectHSP.CyclicActions.DihedralSemidirect N) ℂ :=
  (((2 : ℝ)⁻¹ : ℝ) : ℂ) •
    (ketBra (ketOf (cosetRep N d t)) +
      ketBra (ketOf (cosetRep N d t * reflElt N)))

omit [NeZero N] in
/-- Coset state identity. -/
lemma cosetState_eq (d t) :
    cosetState N d t =
      (((2 : ℝ)⁻¹ : ℝ) : ℂ) •
        (ketBra (ketOf (cosetRep N d t)) +
          ketBra (ketOf (cosetRep N d t * reflElt N))) := rfl

omit [NeZero N] in
/-- Coset state identity. -/
lemma cosetState_eq' (d t) :
    cosetState N d t =
      (((2 : ℝ)⁻¹ : ℝ) : ℂ) •
        (ketBra (ketOf (cosetRep N d t)) +
          ketBra (ketOf (cosetRep N d (t + 1)))) := by
  rw [cosetState_eq, cosetRep_mul_reflElt]

omit [NeZero N] in
/-- Coset state conjugate transpose identity. -/
lemma cosetState_conjTranspose_eq (d t) :
    (cosetState N d t)ᴴ = cosetState N d t := by
  rw [cosetState_eq, Matrix.conjTranspose_smul, star_eq_conj, conj_ofReal,
    Matrix.conjTranspose_add, ketBra_conjTranspose_eq, ketBra_conjTranspose_eq]

omit [NeZero N] in
/-- Coset state is hermitian. -/
lemma cosetState_isHermitian (d t) : (cosetState N d t).IsHermitian :=
  cosetState_conjTranspose_eq N d t

/-- Coset state positivity semidef. -/
lemma cosetState_posSemidef (d t) : (cosetState N d t).PosSemidef := by
  rw [cosetState_eq]
  exact PosSemidef_smulR _ ((ketBra_posSemidef _).add (ketBra_posSemidef _)) ((2 : ℝ)⁻¹ : ℝ)
    (by positivity)

/-- Ket bra ket of trace. -/
lemma ketBra_ketOf_trace {n : Type} [Fintype n] [DecidableEq n] (g : n) :
    (ketBra (ketOf g)).trace = 1 := by
  show (∑ i, ketBra (ketOf g) i i) = 1
  rw [Finset.sum_eq_single g (fun i _ hi => by simp [ketBra_apply, ketOf_ne hi])
    (fun hn => absurd (Finset.mem_univ g) hn), ketBra_apply, ketOf_self]
  simp

/-- Ket bra ket of multiplication self. -/
lemma ketBra_ketOf_mul_self {n : Type} [Fintype n] [DecidableEq n] (g : n) :
    ketBra (ketOf g) * ketBra (ketOf g) = ketBra (ketOf g) := by
  funext i j
  simp only [Matrix.mul_apply, ketBra_apply, ketOf]
  by_cases hi : i = g
  · rw [ite_eq_left hi]
    rw [Finset.sum_eq_single g
      (fun k _ hk => by simp [hk]) (fun hn => absurd (Finset.mem_univ g) hn)]
    simp
  · rw [ite_eq_right hi]
    simp

/-- Coset state trace. -/
lemma cosetState_trace (d t) : (cosetState N d t).trace = 1 := by
  rw [cosetState_eq, Matrix.trace_smul, Matrix.trace_add, ketBra_ketOf_trace,
    ketBra_ketOf_trace]
  norm_num

omit [NeZero N] in
/-- Coset state support. -/
lemma cosetState_support (d t) {i j} (h : cosetState N d t i j ≠ 0) :
    i.left = Multiplicative.ofAdd d ∧ j.left = Multiplicative.ofAdd d := by
  rw [cosetState_eq', Matrix.smul_apply, Matrix.add_apply] at h
  have hsum : ketBra (ketOf (cosetRep N d t)) i j +
      ketBra (ketOf (cosetRep N d (t + 1))) i j ≠ 0 := by
    intro hz
    rw [hz, smul_zero] at h
    exact h rfl
  by_contra hcon
  rcases not_and_or.mp hcon with hicon | hjcon
  · have hi1 : i ≠ cosetRep N d t := fun hc => hicon (by rw [hc]; rfl)
    have hi2 : i ≠ cosetRep N d (t + 1) := fun hc => hicon (by rw [hc]; rfl)
    rw [ketBra_apply_zero (Or.inl hi1), ketBra_apply_zero (Or.inl hi2), add_zero] at hsum
    exact hsum rfl
  · have hj1 : j ≠ cosetRep N d t := fun hc => hjcon (by rw [hc]; rfl)
    have hj2 : j ≠ cosetRep N d (t + 1) := fun hc => hjcon (by rw [hc]; rfl)
    rw [ketBra_apply_zero (Or.inr hj1), ketBra_apply_zero (Or.inr hj2), add_zero] at hsum
    exact hsum rfl

/-- Coset state multiplication zero. -/
lemma cosetState_mul_zero {d d' : ZMod N} (h : d ≠ d') (t t') :
    cosetState N d t * cosetState N d' t' = 0 := by
  have h1 : ∀ (X Y : Matrix (Qatlib.Concepts.SemidirectHSP.CyclicActions.DihedralSemidirect N) (Qatlib.Concepts.SemidirectHSP.CyclicActions.DihedralSemidirect N) ℂ),
      (((2 : ℝ)⁻¹ : ℝ) : ℂ) • X * (((2 : ℝ)⁻¹ : ℝ) : ℂ) • Y
        = ((((2 : ℝ)⁻¹ : ℝ) : ℂ) * (((2 : ℝ)⁻¹ : ℝ) : ℂ)) • (X * Y) := by
    intro X Y
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have hne1 : cosetRep N d t ≠ cosetRep N d' t' := cosetRep_ne_left N t t' h
  have hne2 : cosetRep N d (t + 1) ≠ cosetRep N d' t' := cosetRep_ne_left N (t + 1) t' h
  have hne3 : cosetRep N d t ≠ cosetRep N d' (t' + 1) := cosetRep_ne_left N t (t' + 1) h
  have hne4 : cosetRep N d (t + 1) ≠ cosetRep N d' (t' + 1) :=
    cosetRep_ne_left N (t + 1) (t' + 1) h
  rw [cosetState_eq, cosetState_eq, h1]
  simp only [Matrix.mul_add, Matrix.add_mul]
  have z1 : ketBra (ketOf (cosetRep N d t)) * ketBra (ketOf (cosetRep N d' t')) = 0 :=
    ketBra_ketOf_mul_zero hne1
  have z2 : ketBra (ketOf (cosetRep N d t * reflElt N)) * ketBra (ketOf (cosetRep N d' t')) = 0 :=
    ketBra_ketOf_mul_zero
      (fun hc => hne2 ((cosetRep_mul_reflElt N d t).symm.trans hc))
  have z3 : ketBra (ketOf (cosetRep N d t)) *
      ketBra (ketOf (cosetRep N d' t' * reflElt N)) = 0 :=
    ketBra_ketOf_mul_zero
      (fun hc => hne3 (hc.trans (cosetRep_mul_reflElt N d' t')))
  have z4 : ketBra (ketOf (cosetRep N d t * reflElt N)) *
      ketBra (ketOf (cosetRep N d' t' * reflElt N)) = 0 :=
    ketBra_ketOf_mul_zero (fun hc => hne4
      ((cosetRep_mul_reflElt N d t).symm.trans (hc.trans (cosetRep_mul_reflElt N d' t'))))
  rw [z1, z2, z3, z4]
  simp

/-- Sum zmod2. -/
lemma sum_zmod2 {β : Type} [AddCommMonoid β] (f : ZMod 2 → β) :
    ∑ u : ZMod 2, f u = f 0 + f 1 := by
  have h1 : (Finset.univ : Finset (ZMod 2)) = insert 0 {1} := by
    ext u
    rcases Qatlib.Concepts.SemidirectHSP.CyclicActions.zmod_two_cases u with rfl | rfl
    · simp
    · simp
  rw [h1, Finset.sum_insert (by decide), Finset.sum_singleton]

omit [NeZero N] in
/-- Coset state block mix. -/
lemma cosetState_blockMix (d t) :
    cosetState N d t =
      (((2 : ℝ)⁻¹ : ℝ) : ℂ) • ∑ u : ZMod 2, ketBra (ketOf (cosetRep N d (t + u))) := by
  rw [sum_zmod2, add_zero, cosetState_eq']

omit [NeZero N] in
/-- Coset state congr t. -/
lemma cosetState_congr_t (d) (t t' : ZMod 2) : cosetState N d t = cosetState N d t' := by
  rw [cosetState_blockMix, cosetState_blockMix]
  have e1 : (∑ u : ZMod 2, ketBra (ketOf (cosetRep N d (t + u))))
      = ∑ u : ZMod 2, ketBra (ketOf (cosetRep N d u)) :=
    Fintype.sum_equiv (Equiv.addLeft t) _ _ (fun _ => rfl)
  have e2 : (∑ u : ZMod 2, ketBra (ketOf (cosetRep N d (t' + u))))
      = ∑ u : ZMod 2, ketBra (ketOf (cosetRep N d u)) :=
    Fintype.sum_equiv (Equiv.addLeft t') _ _ (fun _ => rfl)
  rw [e1, ← e2]

/-- Coset state sum. -/
def cosetStateSum : Matrix (Qatlib.Concepts.SemidirectHSP.CyclicActions.DihedralSemidirect N) (Qatlib.Concepts.SemidirectHSP.CyclicActions.DihedralSemidirect N) ℂ :=
  ∑ p : ZMod N × ZMod 2, cosetState N p.1 p.2

/-- Coset state sum identity. -/
lemma cosetStateSum_eq :
    cosetStateSum N = ∑ p : ZMod N × ZMod 2, cosetState N p.1 p.2 := rfl

/-- Avg state. -/
def avgState : Matrix (Qatlib.Concepts.SemidirectHSP.CyclicActions.DihedralSemidirect N) (Qatlib.Concepts.SemidirectHSP.CyclicActions.DihedralSemidirect N) ℂ :=
  ((((2 * N : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) • cosetStateSum N

/-- Avg state identity. -/
lemma avgState_eq :
    avgState N = ((((2 * N : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) • cosetStateSum N := rfl

/-- Avg state conjugate transpose identity. -/
lemma avgState_conjTranspose_eq : (avgState N)ᴴ = avgState N := by
  rw [avgState_eq, Matrix.conjTranspose_smul, star_eq_conj, conj_ofReal]
  simp only [cosetStateSum]
  rw [Matrix.conjTranspose_sum,
    Finset.sum_congr rfl
      (fun (p : ZMod N × ZMod 2) (_ : p ∈ Finset.univ) => cosetState_conjTranspose_eq N p.1 p.2)]

/-- The real normalization scalar preserves Hermitian symmetry. -/
lemma avgState_isHermitian : (avgState N).IsHermitian := avgState_conjTranspose_eq N

/-- A normalized positive semidefinite ensemble average is positive semidefinite. -/
lemma avgState_posSemidef : (avgState N).PosSemidef := by
  rw [avgState_eq]
  exact PosSemidef_smulR _
    (Matrix.posSemidef_sum Finset.univ
      (fun (p : ZMod N × ZMod 2) (_ : p ∈ Finset.univ) => cosetState_posSemidef N p.1 p.2))
    (((2 * N : ℕ) : ℝ)⁻¹ : ℝ) (by positivity)

/-- Avg state trace. -/
lemma avgState_trace : (avgState N).trace = 1 := by
  have hN : N ≠ 0 := NeZero.ne N
  have h2N : (Complex.ofReal ((2 * N : ℕ) : ℝ)) ≠ 0 := by
    intro hc
    simp only [Complex.ofReal_eq_zero, Nat.cast_eq_zero] at hc
    exact NeZero.ne N (by omega)
  have htr : (cosetStateSum N).trace = ((2 * N : ℕ) : ℝ) := by
    rw [cosetStateSum_eq, Matrix.trace_sum,
      Finset.sum_congr rfl (fun p _ => cosetState_trace N p.1 p.2), Finset.sum_const,
      nsmul_eq_mul, Finset.card_univ, Fintype.card_prod, ZMod.card N, ZMod.card 2]
    push_cast
    ring
  rw [avgState_eq, Matrix.trace_smul, htr, smul_eq_mul, ← Complex.ofReal_mul,
    Complex.ofReal_eq_one]
  refine inv_mul_cancel₀ ?_
  push_cast
  exact mul_ne_zero (by norm_num) (Nat.cast_ne_zero.mpr (NeZero.ne N))

/-- Povm. -/
structure POVM (ι n : Type) [Fintype ι] [Fintype n] [DecidableEq n] where
  E : ι → Matrix n n ℂ
  pos : ∀ i, (E i).PosSemidef
  complete : ∑ i, E i = 1

/-- The successor index prob. -/
def succProb (ι n : Type) [Fintype ι] [Fintype n] [DecidableEq n] (M : POVM ι n)
    (σ : ι → Matrix n n ℂ) : ℝ :=
  ((Fintype.card ι : ℕ) : ℝ)⁻¹ * ∑ i, ((M.E i * σ i).trace).re

/-- The successor index prob opt. -/
def succProbOpt (ι n : Type) [Fintype ι] [Fintype n] [DecidableEq n]
    (M : POVM (Option ι) n) (σ : ι → Matrix n n ℂ) : ℝ :=
  ((Fintype.card ι : ℕ) : ℝ)⁻¹ * ∑ i, ((M.E (some i) * σ i).trace).re

/-- Pretty-good measurement the successor index. -/
def AchievableDihedralSuccess (P : ℝ) : Prop :=
  ∃ M : POVM (ZMod N × ZMod 2) (Qatlib.Concepts.SemidirectHSP.CyclicActions.DihedralSemidirect N),
    succProb (ZMod N × ZMod 2) (Qatlib.Concepts.SemidirectHSP.CyclicActions.DihedralSemidirect N) M
      (fun p => cosetState N p.1 p.2) ≥ P

/-- Sum block projectors. -/
lemma sum_blockProjectors (u : ZMod 2) :
    (∑ d : ZMod N, ketBra (ketOf (cosetRep N d u)))
      = Matrix.diagonal (fun i =>
          if i ∈ Finset.univ.image (fun d => cosetRep N d u) then (1 : ℂ) else 0) := by
  funext i j
  rw [Matrix.sum_apply]
  by_cases hij : i = j
  · subst hij
    rw [Matrix.diagonal_apply, ite_eq_left rfl]
    by_cases hi : i ∈ Finset.univ.image (fun d => cosetRep N d u)
    · obtain ⟨d₀, -, rfl⟩ := Finset.mem_image.mp hi
      have hterm : ∀ d : ZMod N, d ≠ d₀ →
          ketBra (ketOf (cosetRep N d u)) (cosetRep N d₀ u) (cosetRep N d₀ u) = 0 := by
        intro d hd
        rw [ketBra_apply, ketOf_ne (fun hc => hd ((cosetRep_left_injective N u u hc).symm)),
          zero_mul]
      rw [Finset.sum_eq_single d₀ (fun d _ hd => hterm d hd)
        (fun hn => absurd (Finset.mem_univ d₀) hn), ketBra_apply, ketOf_self]
      simp [hi]
    · have h0 : ∀ d : ZMod N, ketBra (ketOf (cosetRep N d u)) i i = 0 := by
        intro d
        have hmem : ∀ (hc : i = cosetRep N d u), False := by
          intro hc
          subst hc
          exact hi (Finset.mem_image_of_mem (fun d => cosetRep N d u) (Finset.mem_univ d))
        rw [ketBra_apply, ketOf_ne hmem, zero_mul]
      rw [Finset.sum_eq_zero (fun d (_ : d ∈ Finset.univ) => h0 d), ite_eq_right hi]
  · rw [Matrix.diagonal_apply, ite_eq_right hij, Finset.sum_eq_zero]
    · intro d _
      simp only [ketBra_apply, ketOf]
      by_cases he : i = cosetRep N d u
      · have hjg : j ≠ cosetRep N d u := fun hc => hij (by rw [he]; exact hc.symm)
        rw [ite_eq_left he, ite_eq_right hjg, map_zero (starRingEnd ℂ), mul_zero]
      · rw [ite_eq_right he, zero_mul]

/-- Block povm e. -/
def blockPOVM_E (u : ZMod 2) : Option (ZMod N) →
    Matrix (Qatlib.Concepts.SemidirectHSP.CyclicActions.DihedralSemidirect N) (Qatlib.Concepts.SemidirectHSP.CyclicActions.DihedralSemidirect N) ℂ :=
  fun i =>
    match i with
    | some d => ketBra (ketOf (cosetRep N d u))
    | none => 1 - ∑ d : ZMod N, ketBra (ketOf (cosetRep N d u))

/-- Block povm e some. -/
lemma blockPOVM_E_some (u : ZMod 2) (d : ZMod N) :
    blockPOVM_E N u (some d) = ketBra (ketOf (cosetRep N d u)) := by
  simp [blockPOVM_E]

/-- Block povm e none. -/
lemma blockPOVM_E_none (u : ZMod 2) :
    blockPOVM_E N u none = 1 - ∑ d : ZMod N, ketBra (ketOf (cosetRep N d u)) := by
  simp [blockPOVM_E]

/-- Block povm residue positivity semidef. -/
lemma blockPOVM_residue_posSemidef (u : ZMod 2) :
    (1 - ∑ d : ZMod N, ketBra (ketOf (cosetRep N d u))).PosSemidef := by
  rw [sum_blockProjectors]
  have hsub : (1 - Matrix.diagonal
      (fun i : Qatlib.Concepts.SemidirectHSP.CyclicActions.DihedralSemidirect N =>
        if i ∈ Finset.univ.image (fun d => cosetRep N d u) then (1 : ℂ) else 0))
      = Matrix.diagonal (fun i : Qatlib.Concepts.SemidirectHSP.CyclicActions.DihedralSemidirect N =>
        1 - (if i ∈ Finset.univ.image (fun d => cosetRep N d u) then (1 : ℂ) else 0)) := by
    funext i j
    by_cases hij : i = j
    · subst hij
      by_cases hi : i ∈ Finset.univ.image (fun d => cosetRep N d u)
      · simp [Matrix.sub_apply]
      · simp [Matrix.sub_apply]
    · simp [Matrix.sub_apply, hij]
  rw [hsub]
  exact Matrix.PosSemidef.diagonal (fun i => by
    by_cases hi : i ∈ Finset.univ.image (fun d => cosetRep N d u)
    · simp [hi]
    · simp [hi])

/-- Block povm complete. -/
lemma blockPOVM_complete (u : ZMod 2) : (∑ i, blockPOVM_E N u i) = 1 := by
  rw [Fintype.sum_option, blockPOVM_E_none,
    Finset.sum_congr rfl (fun d (_ : d ∈ Finset.univ) => blockPOVM_E_some N u d)]
  abel

/-- Block povm. -/
def blockPOVM (u : ZMod 2) :
    POVM (Option (ZMod N)) (Qatlib.Concepts.SemidirectHSP.CyclicActions.DihedralSemidirect N) where
  E := blockPOVM_E N u
  pos := by
    intro i
    cases i with
    | none => rw [blockPOVM_E_none]; exact blockPOVM_residue_posSemidef N u
    | some d => rw [blockPOVM_E_some]; exact ketBra_posSemidef _
  complete := blockPOVM_complete N u

/-- Block perfect. -/
theorem block_perfect (u : ZMod 2) :
    succProbOpt (ZMod N) (Qatlib.Concepts.SemidirectHSP.CyclicActions.DihedralSemidirect N) (blockPOVM N u)
      (fun d => ketBra (ketOf (cosetRep N d u))) = 1 := by
  have hN : ((N : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  simp only [succProbOpt, ZMod.card N]
  have hterm : ∀ d : ZMod N,
      (((blockPOVM N u).E (some d) * ketBra (ketOf (cosetRep N d u))).trace.re) = 1 := by
    intro d
    simp only [blockPOVM]
    rw [blockPOVM_E_some, ketBra_ketOf_mul_self, ketBra_ketOf_trace]
    simp
  rw [Finset.sum_congr rfl (fun d _ => hterm d), Finset.sum_const, nsmul_eq_mul,
    Finset.card_univ, ZMod.card N, mul_one]
  rw [inv_mul_cancel₀ hN]

/-- Ket prod. -/
def ketProd (k : ℕ) (d : ZMod N) (u : Fin k → ZMod 2) :
    (Fin k → Qatlib.Concepts.SemidirectHSP.CyclicActions.DihedralSemidirect N) → ℂ :=
  fun w => ∏ j, ketOf (cosetRep N d (u j)) (w j)

omit [NeZero N] in
/-- Ket prod apply. -/
lemma ketProd_apply (k d u w) :
    ketProd N k d u w = ∏ j : Fin k, ketOf (cosetRep N d (u j)) (w j) := rfl

/-- Prod conjugate prod. -/
lemma prod_conj_prod {k : ℕ} (f : Fin k → ℂ) :
    (∏ j, f j) * conj (∏ j, f j) = ∏ j, (f j * conj (f j)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : ((∏ i : Fin k, f i.castSucc) * f (Fin.last k)) *
        (conj (∏ i : Fin k, f i.castSucc) * conj (f (Fin.last k)))
        = ((∏ i : Fin k, f i.castSucc) * conj (∏ i : Fin k, f i.castSucc)) *
          (f (Fin.last k) * conj (f (Fin.last k))) := by ring
    rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc, conj_mulD, h1,
      ih (fun i => f (Fin.castSucc i))]

/-- Sum prod indicator. -/
lemma sum_prod_indicator {k : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]
    (x : Fin k → κ) :
    ∑ w : Fin k → κ, ∏ j, (if w j = x j then (1 : ℂ) else 0) = 1 := by
  have h := Finset.sum_eq_single (M := ℂ) (s := Finset.univ)
    (f := fun w : Fin k → κ => ∏ j : Fin k, (if w j = x j then (1 : ℂ) else 0)) x
    (fun w _ hw => by
      obtain ⟨j, hj⟩ := Function.ne_iff.mp hw
      exact Finset.prod_eq_zero (i := j) (Finset.mem_univ _) (ite_eq_right hj))
    (fun hn => absurd hn (by simp))
  simpa using h

/-- Ket bra ket prod trace. -/
lemma ketBra_ketProd_trace (k : ℕ) (d : ZMod N) (u : Fin k → ZMod 2) :
    (ketBra (ketProd N k d u)).trace = 1 := by
  show (∑ w : Fin k → Qatlib.Concepts.SemidirectHSP.CyclicActions.DihedralSemidirect N,
    ketBra (ketProd N k d u) w w) = (1 : ℂ)
  have hw : ∀ w : Fin k → Qatlib.Concepts.SemidirectHSP.CyclicActions.DihedralSemidirect N,
      ketBra (ketProd N k d u) w w
        = ∏ j, (if w j = cosetRep N d (u j) then (1 : ℂ) else 0) := by
    intro w
    rw [ketBra_apply, ketProd_apply, prod_conj_prod]
    refine Finset.prod_congr rfl (fun j _ => ?_)
    by_cases he : w j = cosetRep N d (u j)
    · simp [ketOf, he]
    · simp [ketOf, he]
  rw [Finset.sum_congr rfl (fun w _ => hw w)]
  exact sum_prod_indicator (fun j => cosetRep N d (u j))

/-- Coset state tensor. -/
def cosetStateTensor (k : ℕ) (d : ZMod N) (_t : ZMod 2) :
    Matrix (Fin k → Qatlib.Concepts.SemidirectHSP.CyclicActions.DihedralSemidirect N) (Fin k → Qatlib.Concepts.SemidirectHSP.CyclicActions.DihedralSemidirect N) ℂ :=
  ((((2 : ℝ) ^ k : ℝ)⁻¹ : ℝ) : ℂ) •
    ∑ u : Fin k → ZMod 2, ketBra (ketProd N k d u)

omit [NeZero N] in
/-- Coset state tensor identity. -/
lemma cosetStateTensor_eq (k d t) :
    cosetStateTensor N k d t =
      ((((2 : ℝ) ^ k : ℝ)⁻¹ : ℝ) : ℂ) •
        ∑ u : Fin k → ZMod 2, ketBra (ketProd N k d u) := rfl

omit [NeZero N] in
/-- Coset state tensor conjugate transpose identity. -/
lemma cosetStateTensor_conjTranspose_eq (k d t) :
    (cosetStateTensor N k d t)ᴴ = cosetStateTensor N k d t := by
  rw [cosetStateTensor_eq, Matrix.conjTranspose_smul, star_eq_conj, conj_ofReal,
    Matrix.conjTranspose_sum,
    Finset.sum_congr rfl
      (fun (u : Fin k → ZMod 2) (_ : u ∈ Finset.univ) =>
        ketBra_conjTranspose_eq (ketProd N k d u))]

omit [NeZero N] in
/-- Coset state tensor is hermitian. -/
lemma cosetStateTensor_isHermitian (k d t) : (cosetStateTensor N k d t).IsHermitian :=
  cosetStateTensor_conjTranspose_eq N k d t

/-- Coset state tensor positivity semidef. -/
lemma cosetStateTensor_posSemidef (k d t) : (cosetStateTensor N k d t).PosSemidef := by
  rw [cosetStateTensor_eq]
  exact PosSemidef_smulR _
    (Matrix.posSemidef_sum Finset.univ
      (fun (u : Fin k → ZMod 2) (_ : u ∈ Finset.univ) => ketBra_posSemidef (ketProd N k d u)))
    (((2 : ℝ) ^ k : ℝ)⁻¹ : ℝ) (by positivity)

/-- Coset state tensor trace. -/
lemma cosetStateTensor_trace (k d t) : (cosetStateTensor N k d t).trace = 1 := by
  have hc : (Complex.ofReal ((2 ^ k : ℕ) : ℝ)) ≠ 0 := by
    intro hc
    simp only [Complex.ofReal_eq_zero, Nat.cast_eq_zero] at hc
    exact (pow_ne_zero k (by norm_num)).elim hc
  have htr : (∑ u : Fin k → ZMod 2, ketBra (ketProd N k d u)).trace = ((2 ^ k : ℕ) : ℝ) := by
    rw [Matrix.trace_sum, Finset.sum_congr rfl (fun u _ => ketBra_ketProd_trace N k d u),
      Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_pi, ZMod.card 2,
      Finset.prod_const, Finset.card_fin]
    push_cast
    ring
  rw [cosetStateTensor_eq, Matrix.trace_smul, htr, smul_eq_mul, ← Complex.ofReal_mul,
    Complex.ofReal_eq_one]
  push_cast
  exact inv_mul_cancel₀ (pow_ne_zero k (by norm_num))

/-- Sample complexity. -/
def SampleComplexity (k : ℕ) : Prop :=
  ∃ M : POVM (ZMod N × ZMod 2) (Fin k → Qatlib.Concepts.SemidirectHSP.CyclicActions.DihedralSemidirect N),
    succProb (ZMod N × ZMod 2) (Fin k → Qatlib.Concepts.SemidirectHSP.CyclicActions.DihedralSemidirect N) M
      (fun p => cosetStateTensor N k p.1 p.2) ≥ (2 : ℝ) / 3

/-- Sample complexity at most. -/
def SampleComplexityAtMost (K : ℕ) : Prop := ∃ k ≤ K, SampleComplexity N k

end Dihedral

end Qatlib.Concepts.SemidirectHSP.DihedralEnsemble
