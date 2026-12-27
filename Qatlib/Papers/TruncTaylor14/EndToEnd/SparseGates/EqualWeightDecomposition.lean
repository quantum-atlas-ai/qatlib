/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SparseHam05.MainResults.Defs
public import Qatlib.Foundations.Information.States.PureStateMath.Qubit
public import Qatlib.Foundations.Operator.Functions.MatrixExpTrace.HermitianEvolutionDeriv
public import Qatlib.Foundations.Operator.Norms.OperatorBounds.HermitianNormChain
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

@[expose] public section

/-!
# Equal-weight one-sparse terms for a sparse Hamiltonian

For the parameter choice below Eq. (25) of [BerryEtAl2015Taylor], write `M` for an
entrywise magnitude bound and `γ = ε / (4t)`. The construction works on the original
matrix index set. For `γ < d M`, a symmetric edge coloring divides the off-diagonal
support into `2d + 1` matchings. A pair of phases per edge, repeated `m = ⌈M/(2γ)⌉`
times, reproduces the off-diagonal entries exactly. Another `2m` diagonal sign
matrices round the diagonal to within `γ` in operator norm. Since `mγ ≤ dM`, the
`(2d + 2) · 2m` terms have total weight at most `8d² M`.

When `d M ≤ γ`, two cancelling terms suffice. This case matters when varying the
sparsity and accuracy together. The only lower bound on the scaled precision is
`d² M t / ε ≥ 1`.

## Main statement

* `sparse_equal_weight_decomposition` gives the actual one-sparse Hermitian
  involutions, the approximation and evolution errors, and bounds on the number of
  terms and their total weight. It counts terms in an existence construction.
  An implementation of SELECT and its oracle and gate costs require separate proofs.

## References

* [Berry et al., 2015][BerryEtAl2015Taylor], arXiv:1412.4687v1, p. 4, below Eq. (25).
-/

open Matrix
open scoped Classical ComplexConjugate Matrix.Norms.L2Operator
open Qatlib.Papers.SparseHam05.MainResults (ColSparse OneSparse)
open Qatlib.Papers.NonSparseHam09.MainResults (specNorm_le_specNorm_abs specNorm_abs_le_l1)
open Qatlib.Foundations.PureStateMath (HamiltonianEvolution)
open Qatlib.Foundations.Operator.Functions.MatrixExpTrace.HermitianEvolutionDeriv
  (norm_hermitian_exp_sub_le)

namespace Qatlib.Papers.TruncTaylor14.EndToEnd.SparseGates

variable {N d : ℕ} {H : Matrix (Fin N) (Fin N) ℂ} {M t ε γ R : ℝ}

private theorem sparse_norm (hH : H.IsHermitian) (hs : ColSparse d H)
    (hM : 0 ≤ M) (hb : ∀ i j, ‖H i j‖ ≤ M) : ‖H‖ ≤ d * M := by
  cases isEmpty_or_nonempty (Fin N) with
  | inl hi =>
    rw [Subsingleton.elim H 0, norm_zero]
    positivity
  | inr hi =>
    refine (specNorm_le_specNorm_abs H).trans ((specNorm_abs_le_l1 H hH).trans ?_)
    refine Finset.sup'_le _ _ fun j _ => ?_
    let S := Finset.univ.filter (fun i => H i j ≠ 0)
    have hcard : (S.card : ℝ) ≤ d := by exact_mod_cast hs j
    calc
      _ = ∑ i ∈ S, ‖H i j‖ := (Finset.sum_filter_of_ne (fun _ _ => norm_ne_zero_iff.mp)).symm
      _ ≤ ∑ _i ∈ S, M := Finset.sum_le_sum (fun i _ => hb i j)
      _ = S.card * M := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hcard hM

private abbrev IsTerm (A : Matrix (Fin N) (Fin N) ℂ) : Prop :=
  OneSparse A ∧ A.IsHermitian ∧ A * A = 1 ∧ A ∈ unitaryGroup (Fin N) ℂ

private theorem nonzero_swap (hH : H.IsHermitian) {i j : Fin N} (h : H i j ≠ 0) :
    H j i ≠ 0 := by
  intro hz
  apply h
  rw [← hH.apply i j, hz, star_zero]

private theorem term_of_rows (hH : H.IsHermitian)
    (hrow : ∀ i, ∃ j, ‖H i j‖ = 1 ∧ ∀ k, H i k ≠ 0 → k = j) : IsTerm H := by
  have unique {i j k : Fin N} (hj : H i j ≠ 0) (hk : H i k ≠ 0) : j = k := by
    obtain ⟨a, _, ha⟩ := hrow i
    exact (ha j hj).trans (ha k hk).symm
  have hinv : H * H = 1 := by
    ext i k
    obtain ⟨j, hj, hu⟩ := hrow i
    rw [mul_apply, Finset.sum_eq_single j _ (by simp), one_apply]
    · split
      next he =>
        subst k
        rw [← hH.apply j i, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hj]
        norm_num
      next he =>
        have hji := nonzero_swap hH (norm_ne_zero_iff.mp (hj.trans_ne one_ne_zero))
        rw [show H j k = 0 from by_contra fun hk => he (unique hji hk), mul_zero]
    · intro a _ ha
      rw [show H i a = 0 from by_contra fun h => ha (hu a h), zero_mul]
  refine ⟨⟨fun i => Finset.card_le_one.mpr ?_, fun j => Finset.card_le_one.mpr ?_⟩,
    hH, hinv, mem_unitaryGroup_iff.mpr ?_⟩
  · exact fun _ h _ k => unique (Finset.mem_filter.mp h).2 (Finset.mem_filter.mp k).2
  · exact fun _ h _ k => unique (nonzero_swap hH (Finset.mem_filter.mp h).2)
      (nonzero_swap hH (Finset.mem_filter.mp k).2)
  · rw [star_eq_conjTranspose, hH.eq, hinv]

-- Coloring an edge can forbid at most d colors at each of its two endpoints.
private theorem edge_colors (hs : ColSparse d H) (S : Finset (Fin N × Fin N)) :
    ∃ c : Fin N → Fin N → Fin (2 * d + 1), (∀ i j, c i j = c j i) ∧
      ∀ i j k, (i, k) ∈ S → (j, k) ∈ S → H i k ≠ 0 → H j k ≠ 0 → c i k = c j k → i = j := by
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ _ => 0, fun _ _ => rfl, by simp⟩
  | @insert e S _ ih =>
    obtain ⟨a, b⟩ := e
    obtain ⟨c, symm, unique⟩ := ih
    let colors := fun k => (Finset.univ.filter (fun i => H i k ≠ 0)).image (fun i => c i k)
    have bound (k) : (colors k).card ≤ d := Finset.card_image_le.trans (hs k)
    have lt : (colors a ∪ colors b).card < (Finset.univ : Finset (Fin (2 * d + 1))).card := by
      rw [Finset.card_univ, Fintype.card_fin]
      have h := (Finset.card_union_le (colors a) (colors b)).trans (Nat.add_le_add (bound a) (bound b))
      exact Nat.lt_succ_of_le (h.trans_eq (two_mul d).symm)
    obtain ⟨p, _, hp⟩ := Finset.exists_mem_notMem_of_card_lt_card lt
    let edge := fun i k => (i = a ∧ k = b) ∨ (i = b ∧ k = a)
    have old {i k} (h : (i, k) ∈ insert (a, b) S) (he : ¬edge i k) : (i, k) ∈ S := by
      refine (Finset.mem_insert.mp h).resolve_left ?_
      exact fun eq => he (.inl (Prod.mk.inj eq))
    have fresh {i j k} (hi : H i k ≠ 0) (he : edge j k) : c i k ≠ p := by
      intro eq
      apply hp
      have h : p ∈ colors k :=
        Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, eq⟩
      rcases he with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact Finset.mem_union_right _ h
      · exact Finset.mem_union_left _ h
    refine ⟨fun i k => if edge i k then p else c i k, ?_, ?_⟩
    · intro i j
      have h : edge i j ↔ edge j i := by unfold edge; tauto
      simp only [h, symm i j]
    · intro i j k si sj hi hj eq
      dsimp only at eq
      split_ifs at eq with ei ej ej
      · unfold edge at ei ej
        grind
      · exact (fresh hj ei eq.symm).elim
      · exact (fresh hi ej eq).elim
      · exact unique i j k (old si ei) (old sj ej) hi hj eq

private theorem off_diagonal_partition (hH : H.IsHermitian) (hs : ColSparse d H)
    (hM : 0 ≤ M) (hb : ∀ i j, ‖H i j‖ ≤ M) :
    ∃ A : Fin (2 * d + 1) → Matrix (Fin N) (Fin N) ℂ,
      (∑ c, A c) = H - diagonal (fun i => H i i) ∧
      ∀ c, (A c).IsHermitian ∧ ColSparse 1 (A c) ∧
        (∀ i, A c i i = 0) ∧ ∀ i j, ‖A c i j‖ ≤ M := by
  obtain ⟨color, symm, unique⟩ := edge_colors hs Finset.univ
  let A := fun c => Matrix.of (fun i j => if i ≠ j ∧ color i j = c then H i j else 0)
  refine ⟨A, ?_, fun c => ⟨?_, ?_, ?_, ?_⟩⟩
  · ext i j
    by_cases hij : i = j
    · subst j
      simp [A, Matrix.sum_apply]
    · simp [A, Matrix.sum_apply, hij]
  · ext i j
    simp only [A, conjTranspose_apply, of_apply, symm j i, ne_comm (a := j) (b := i)]
    split
    · exact hH.apply i j
    · exact star_zero _
  · intro k
    have edge {i} (h : A c i k ≠ 0) : H i k ≠ 0 ∧ color i k = c := by
      simp only [A, of_apply] at h
      split at h
      · rename_i he
        exact ⟨h, he.2⟩
      · contradiction
    apply Finset.card_le_one.mpr
    intro i hi j hj
    obtain ⟨ha, ea⟩ := edge (Finset.mem_filter.mp hi).2
    obtain ⟨hb', eb⟩ := edge (Finset.mem_filter.mp hj).2
    exact unique i j k (Finset.mem_univ _) (Finset.mem_univ _) ha hb' (ea.trans eb.symm)
  · simp [A]
  · intro i j
    simp only [A, of_apply]
    split
    · exact hb i j
    · rwa [norm_zero]

-- A point in a complex disk is the midpoint of two points on its boundary.
private theorem phase_pair {z : ℂ} (hR : 0 < R) (hz : ‖z‖ ≤ R) :
    ∃ u : Bool → ℂ, (∀ b, ‖u b‖ = 1) ∧ ((R / 2 : ℝ) : ℂ) * (u true + u false) = z := by
  by_cases h : z = 0
  · exact ⟨fun b => if b then 1 else -1, by intro b; cases b <;> simp, by simp [h]⟩
  let θ := Real.arccos (‖z‖ / R)
  let v := z / (‖z‖ : ℂ)
  have hv : ‖v‖ = 1 := by
    unfold v
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
    exact div_self (norm_ne_zero_iff.mpr h)
  refine ⟨fun b => v * Complex.exp (((if b then θ else -θ : ℝ) : ℂ) * Complex.I),
    fun b => by rw [norm_mul, hv, Complex.norm_exp_ofReal_mul_I, one_mul], ?_⟩
  have hc : Complex.cos θ = ((‖z‖ : ℝ) : ℂ) / R := by
    rw [← Complex.ofReal_cos, Real.cos_arccos
      (by linarith [div_nonneg (norm_nonneg z) hR.le]) ((div_le_one hR).mpr hz),
      Complex.ofReal_div]
  simp only [Bool.false_eq_true, ↓reduceIte, Complex.ofReal_neg, ← mul_add]
  rw [show Complex.exp ((θ : ℂ) * Complex.I) + Complex.exp (-(θ : ℂ) * Complex.I) =
      2 * Complex.cos θ by rw [Complex.cos]; ring, hc]
  have h₁ : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  have h₂ : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_ne_zero_iff.mpr h)
  unfold v
  push_cast
  field_simp

-- Both matrices act by a phase swap on every matched pair. At an unused vertex
-- the opposite diagonal signs cancel in the sum and keep each matrix unitary.
private theorem matching_pair (hH : H.IsHermitian) (hs : ColSparse 1 H)
    (hd : ∀ i, H i i = 0) (hR : 0 < R) (hb : ∀ i j, ‖H i j‖ ≤ R) :
    ∃ U : Bool → Matrix (Fin N) (Fin N) ℂ, (∀ b, IsTerm (U b)) ∧
      ((R / 2 : ℝ) : ℂ) • (U true + U false) = H := by
  choose u hu hsum using fun i j => phase_pair hR (hb i j)
  let idle := fun i => ∀ j, H i j = 0
  let U := fun b : Bool => Matrix.of fun i j =>
    if H i j = 0 then
      if i = j ∧ idle i then (if b then (1 : ℂ) else -1) else 0
    else if i < j then u i j b else conj (u j i b)
  refine ⟨U, fun b => term_of_rows ?_ ?_, ?_⟩
  · ext i j
    by_cases eq : i = j
    · subst j
      cases b <;> by_cases hi : idle i <;> simp [U, hd, hi]
    by_cases hz : H i j = 0
    · have hz' : H j i = 0 := by rw [← hH.apply j i, hz, star_zero]
      simp [U, hz, hz', eq, Ne.symm eq]
    rcases lt_or_gt_of_ne eq with h | h <;>
      simp [U, hz, nonzero_swap hH hz, h, h.not_gt]
  · intro i
    by_cases hi : idle i
    · refine ⟨i, ?_, ?_⟩
      · cases b <;> simp [U, hd, hi]
      · intro k h
        by_contra hk
        simp [U, hi k, Ne.symm hk] at h
    obtain ⟨j, hj⟩ := not_forall.mp hi
    refine ⟨j, ?_, ?_⟩
    · simp only [U, of_apply, ite_eq_right hj]
      split
      · exact hu _ _ _
      · rw [Complex.norm_conj, hu]
    · intro k h
      have hk : H i k ≠ 0 := by
        intro hzero
        simp [U, hzero, hi] at h
      exact Finset.card_le_one.mp (hs i) k
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, nonzero_swap hH hk⟩) j
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, nonzero_swap hH hj⟩)
  · ext i j
    by_cases hz : H i j = 0
    · simp only [U, Matrix.smul_apply, Matrix.add_apply, of_apply, ite_eq_left hz]
      split <;> simp [hz]
    have hij : i ≠ j := by rintro rfl; exact hz (hd _)
    rcases lt_or_gt_of_ne hij with h | h
    · simpa only [U, Matrix.smul_apply, smul_eq_mul, Matrix.add_apply, of_apply, ite_eq_right hz,
        ite_eq_left h] using hsum i j
    · have ha := congrArg conj (hsum j i)
      rw [map_mul, map_add, Complex.conj_ofReal] at ha
      simpa only [U, Matrix.smul_apply, smul_eq_mul, Matrix.add_apply, of_apply, ite_eq_right hz,
        ite_eq_right h.not_gt] using ha.trans (hH.apply i j)

-- There are 2m + 1 grid points from -2mγ to 2mγ. The nearest point is a
-- signed sum of 2m copies of γ, and its error is at most one half of the spacing.
private theorem rounded_signs {m : ℕ} {x : ℝ} (hγ : 0 < γ) (hx : |x| ≤ 2 * γ * m) :
    ∃ s : Fin (2 * m) → ℝ, (∀ i, s i = 1 ∨ s i = -1) ∧
      |(∑ i, γ * s i) - x| ≤ γ := by
  let y := x / (2 * γ) + m
  have hpos : 0 < 2 * γ := by positivity
  have hy : 0 ≤ y := by
    have h : -(m : ℝ) ≤ x / (2 * γ) :=
      (le_div_iff₀ hpos).mpr (by linarith [(abs_le.mp hx).1])
    unfold y
    linarith
  have hy' : y ≤ ((2 * m : ℕ) : ℝ) := by
    have h : x / (2 * γ) ≤ m :=
      (div_le_iff₀ hpos).mpr (by linarith [(abs_le.mp hx).2])
    unfold y
    push_cast
    linarith
  let k := ⌊y + 1/2⌋₊
  have hdown : (k : ℝ) ≤ y + 1/2 := Nat.floor_le (by positivity)
  have hup : y + 1/2 < k + (1 : ℝ) := Nat.lt_floor_add_one _
  have hk : k ≤ 2 * m := by
    apply Nat.le_of_lt_succ
    apply (Nat.floor_lt (by positivity : 0 ≤ y + 1/2)).mpr
    rw [Nat.cast_succ]
    linarith
  let sign := fun i : ℕ => if i < k then (1 : ℝ) else -1
  refine ⟨fun i => sign i.val, fun i => by by_cases h : i.val < k <;> simp [sign, h], ?_⟩
  let g := fun i => γ * sign i
  have first : ∑ i ∈ Finset.range k, g i = ∑ _ ∈ Finset.range k, γ := by
    apply Finset.sum_congr rfl
    exact fun i hi => by simp [g, sign, Finset.mem_range.mp hi]
  have rest : ∑ i ∈ Finset.Ico k (2 * m), g i = ∑ _ ∈ Finset.Ico k (2 * m), -γ := by
    apply Finset.sum_congr rfl
    exact fun i hi => by simp [g, sign, not_lt.mpr (Finset.mem_Ico.mp hi).1]
  change |(∑ i : Fin (2 * m), g i.val) - x| ≤ γ
  rw [Fin.sum_univ_eq_sum_range, ← Finset.sum_range_add_sum_Ico g hk, first, rest,
    Finset.sum_const, Finset.sum_const, Finset.card_range, Nat.card_Ico, nsmul_eq_mul,
    nsmul_eq_mul, Nat.cast_sub hk, Nat.cast_mul, Nat.cast_ofNat]
  have he : y * (2 * γ) = x + m * (2 * γ) := by
    rw [show y = x / (2 * γ) + m from rfl, add_mul, div_mul_cancel₀ _ hpos.ne']
  have ha := mul_le_mul_of_nonneg_right hdown hpos.le
  have hb := mul_lt_mul_of_pos_right hup hpos
  apply abs_le.mpr
  constructor <;> linarith

private theorem diagonal_terms {m : ℕ} (hH : H.IsHermitian) (hγ : 0 < γ)
    (hb : ∀ i, ‖H i i‖ ≤ 2 * γ * m) :
    ∃ U : Fin (2 * m) → Matrix (Fin N) (Fin N) ℂ, (∀ j, IsTerm (U j)) ∧
      ‖(∑ j, (γ : ℂ) • U j) - diagonal (fun i => H i i)‖ ≤ γ := by
  choose s hs happrox using fun i =>
    rounded_signs hγ ((Complex.abs_re_le_norm (H i i)).trans (hb i))
  let U := fun j => diagonal (fun i => (s i j : ℂ))
  refine ⟨U, fun j => term_of_rows ?_ ?_, ?_⟩
  · ext i k
    by_cases h : i = k
    · subst k
      simp [U]
    · simp [U, h, Ne.symm h]
  · intro i
    refine ⟨i, ?_, ?_⟩
    · rcases hs i j with h | h <;> simp [U, h]
    · intro k h
      by_contra hn
      simp [U, Ne.symm hn] at h
  · let error := fun i => (∑ j, γ * s i j) - (H i i).re
    have hdiag : (∑ j, (γ : ℂ) • U j) - diagonal (fun i => H i i) =
        diagonal (fun i => (error i : ℂ)) := by
      ext i k
      by_cases h : i = k
      · subst k
        have hr : ((H i i).re : ℂ) = H i i := hH.coe_re_apply_self i
        simp [U, Matrix.sum_apply, error, hr]
      · simp [U, Matrix.sum_apply, h]
    rw [hdiag, l2_opNorm_diagonal]
    apply (pi_norm_le_iff_of_nonneg hγ.le).mpr
    intro i
    simpa only [Complex.norm_real, Real.norm_eq_abs] using happrox i

private theorem off_diagonal_terms {m : ℕ} (hH : H.IsHermitian) (hs : ColSparse d H)
    (hγ : 0 < γ) (hm : 0 < m) (hb : ∀ i j, ‖H i j‖ ≤ 2 * γ * m) :
    ∃ U : Fin (2 * d + 1) × Fin m × Bool → Matrix (Fin N) (Fin N) ℂ,
      (∀ j, IsTerm (U j)) ∧ (∑ j, (γ : ℂ) • U j) = H - diagonal (fun i => H i i) := by
  obtain ⟨A, hsum, hA⟩ := off_diagonal_partition hH hs (by positivity) hb
  choose V hv hpart using fun c =>
    matching_pair (hA c).1 (hA c).2.1 (hA c).2.2.1 (by positivity) (hA c).2.2.2
  refine ⟨fun j => V j.1 j.2.2, fun j => hv j.1 j.2.2, ?_⟩
  rw [← hsum, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro c _
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  rw [← smul_add, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
    show (m : ℂ) * γ = ((2 * γ * m / 2 : ℝ) : ℂ) by push_cast; ring]
  exact hpart c

-- The ceiling contributes at most one extra pair per color. Near the transition
-- to the zero approximation, bounding that pair separately avoids requiring γ ≤ M.
private theorem multiplicity (hd : 0 < d) (hγ : 0 < γ) (h : γ < d * M) :
    ∃ m : ℕ, 0 < m ∧ M ≤ 2 * γ * m ∧ (m : ℝ) * γ ≤ d * M := by
  have hM : 0 < M := pos_of_mul_pos_right (hγ.trans h) (by positivity)
  have hd' : 1 ≤ (d : ℝ) := by exact_mod_cast hd
  have hp : 0 < 2 * γ := by positivity
  let m := ⌈M / (2 * γ)⌉₊
  refine ⟨m, Nat.ceil_pos.mpr (by positivity), (div_le_iff₀' hp).mp (Nat.le_ceil _), ?_⟩
  by_cases small : M ≤ 2 * γ
  · have hm : m ≤ 1 := Nat.ceil_le.mpr (by rw [Nat.cast_one]; exact (div_le_one hp).mpr small)
    exact (mul_le_of_le_one_left hγ.le (by exact_mod_cast hm : (m : ℝ) ≤ 1)).trans h.le
  have hm : (m : ℝ) < M / (2 * γ) + 1 := Nat.ceil_lt_add_one (by positivity)
  have hmul := mul_lt_mul_of_pos_right hm hp
  rw [add_mul, div_mul_cancel₀ _ hp.ne'] at hmul
  exact le_trans (by linarith : (m : ℝ) * γ ≤ M) (le_mul_of_one_le_left hM.le hd')

private theorem cancelling_terms (N : ℕ) (γ : ℝ) :
    ∃ V : Fin 2 → Matrix (Fin N) (Fin N) ℂ,
      (∀ j, IsTerm (V j)) ∧ (∑ j, (γ : ℂ) • V j) = 0 := by
  let V := fun j : Fin 2 => if j = 0 then (1 : Matrix (Fin N) (Fin N) ℂ) else -1
  refine ⟨V, fun j => term_of_rows ?_ ?_, ?_⟩
  · by_cases h : j = 0 <;> simp [V, h, IsHermitian]
  · intro i
    refine ⟨i, ?_, ?_⟩
    · by_cases h : j = 0 <;> simp [V, h]
    · intro k h
      by_contra hn
      by_cases e : j = 0 <;> simp [V, e, one_apply, Ne.symm hn] at h
  · simp [Fin.sum_univ_two, V]

private theorem sparse_terms (hH : H.IsHermitian) (hd : 0 < d) (hs : ColSparse d H)
    (hM : 0 ≤ M) (hb : ∀ i j, ‖H i j‖ ≤ M) (hγ : 0 < γ) (hx : γ ≤ (d : ℝ) ^ 2 * M) :
    ∃ (L : ℕ) (V : Fin L → Matrix (Fin N) (Fin N) ℂ),
      0 < L ∧ (∀ j, IsTerm (V j)) ∧ ‖(∑ j, (γ : ℂ) • V j) - H‖ ≤ γ ∧
      L * γ ≤ 8 * (d : ℝ) ^ 2 * M ∧
      (d * M ≤ γ → L = 2 ∧ (∑ j, (γ : ℂ) • V j) = 0) := by
  rcases le_or_gt (d * M) γ with coarse | fine
  · obtain ⟨V, hv, hsum⟩ := cancelling_terms N γ
    refine ⟨2, V, by decide, hv, ?_, ?_, fun _ => ⟨rfl, hsum⟩⟩
    · rw [hsum, zero_sub, norm_neg]
      exact (sparse_norm hH hs hM hb).trans coarse
    · push_cast
      linarith
  obtain ⟨m, hm, hR, hcost⟩ := multiplicity hd hγ fine
  obtain ⟨U, hu, hoff⟩ := off_diagonal_terms hH hs hγ hm (fun i j => (hb i j).trans hR)
  obtain ⟨D, hd', hdiag⟩ := diagonal_terms hH hγ (fun i => (hb i i).trans hR)
  let J := (Fin (2 * d + 1) × Fin m × Bool) ⊕ Fin (2 * m)
  let W : J → Matrix (Fin N) (Fin N) ℂ := Sum.elim U D
  have all (j : J) : IsTerm (W j) := by
    cases j with
    | inl i => exact hu i
    | inr i => exact hd' i
  have card : Fintype.card J = (2 * d + 2) * (2 * m) := by
    simp only [J, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    ring
  let e := (Fintype.equivFin J).symm
  refine ⟨Fintype.card J, fun j => W (e j), by rw [card]; positivity,
    fun j => all (e j), ?_, ?_, fun h => (fine.not_ge h).elim⟩
  · rw [e.sum_comp (fun j => (γ : ℂ) • W j), Fintype.sum_sum_type]
    change ‖(∑ j, (γ : ℂ) • U j) + (∑ j, (γ : ℂ) • D j) - H‖ ≤ γ
    rw [hoff, sub_add_eq_add_sub, sub_right_comm, add_sub_cancel_left]
    exact hdiag
  · have hd₁ : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have hcount : 2 * (d : ℝ) + 2 ≤ 4 * d := by linarith
    calc
      _ = (2 * (d : ℝ) + 2) * (2 * (m * γ)) := by rw [card]; push_cast; ring
      _ ≤ (4 * d) * (2 * (d * M)) := by gcongr
      _ = _ := by ring

/-- For a Hermitian matrix with at most `d` nonzeros per column, bounded in magnitude
by `M`, the choice `γ = ε / (4t)` yields one-sparse self-inverse unitaries on the
original space. For `x = d² M t / ε ≥ 1` their number is at most `32x`, and the
weighted sum approximates the Hamiltonian in spectral norm to within `γ`.
The corresponding evolutions differ by at most `ε / 4`. When `4dMt ≤ ε` the
construction uses two terms summing to zero.

The total scaled time `T` uses this same family. In particular `L = 4T / ε`
follows from the common weight. The construction places no upper bound on the
oracle cost of finding a coloring or implementing a controlled term.
See [BerryEtAl2015Taylor], p. 4, below Eq. (25). -/
theorem sparse_equal_weight_decomposition (hH : H.IsHermitian) (hd : 0 < d)
    (hs : ColSparse d H) (hb : ∀ i j, ‖H i j‖ ≤ M) (ht : 0 < t) (hε : 0 < ε)
    (hx : 1 ≤ (d : ℝ) ^ 2 * M * t / ε) :
    let γ := ε / (4 * t)
    ∃ (L : ℕ) (V : Fin L → Matrix (Fin N) (Fin N) ℂ),
      let G := ∑ j, (γ : ℂ) • V j
      let T := t * ∑ _j : Fin L, γ
      0 < L ∧
      (∀ j, OneSparse (V j) ∧ (V j).IsHermitian ∧ V j * V j = 1 ∧
        V j ∈ unitaryGroup (Fin N) ℂ) ∧
      G.IsHermitian ∧ ‖G - H‖ ≤ γ ∧
      ‖HamiltonianEvolution G t - HamiltonianEvolution H t‖ ≤ ε / 4 ∧
      L * γ ≤ 8 * (d : ℝ) ^ 2 * M ∧ T = t * (L * γ) ∧ T ≤ 8 * (d : ℝ) ^ 2 * M * t ∧
      (L : ℝ) = 4 * T / ε ∧ (L : ℝ) ≤ 32 * ((d : ℝ) ^ 2 * M * t / ε) ∧
      (4 * d * M * t ≤ ε → L = 2 ∧ G = 0) := by
  intro γ
  have hg : 0 < γ := by unfold γ; positivity
  have hp := (one_le_div hε).mp hx
  have hM : 0 ≤ M := by
    have hm := pos_of_mul_pos_left (hε.trans_le hp) ht.le
    exact (pos_of_mul_pos_right hm (sq_nonneg _)).le
  have hscale : γ ≤ (d : ℝ) ^ 2 * M := by
    apply (div_le_iff₀ (by positivity : 0 < 4 * t)).mpr
    linarith
  obtain ⟨L, V, hL, hv, herr, hmass, hzero⟩ := sparse_terms hH hd hs hM hb hg hscale
  let G := ∑ j, (γ : ℂ) • V j
  let T := t * ∑ _j : Fin L, γ
  have hG : G.IsHermitian := by
    unfold G
    rw [IsHermitian, conjTranspose_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [conjTranspose_smul, (hv j).2.1.eq, Complex.star_def, Complex.conj_ofReal]
  have heq : T = t * (L * γ) := by simp [T]
  have hT : T ≤ 8 * (d : ℝ) ^ 2 * M * t := by
    rw [heq, mul_comm]
    exact mul_le_mul_of_nonneg_right hmass ht.le
  have hcount : (L : ℝ) = 4 * T / ε := by
    rw [heq]
    unfold γ
    field_simp
  refine ⟨L, V, hL, hv, hG, herr, ?_, hmass, heq, hT, hcount, ?_, ?_⟩
  · refine (norm_hermitian_exp_sub_le G H hG hH ht.le).trans
      ((mul_le_mul_of_nonneg_left herr ht.le).trans_eq ?_)
    unfold γ
    field_simp
  · rw [hcount]
    calc
      _ ≤ 4 * (8 * (d : ℝ) ^ 2 * M * t) / ε := by gcongr
      _ = _ := by ring
  · intro h
    apply hzero
    exact (le_div_iff₀ (by positivity : 0 < 4 * t)).mpr (by linarith)

end Qatlib.Papers.TruncTaylor14.EndToEnd.SparseGates
