/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Complex.BigOperators
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Stochastic
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Google-matrix PageRank Hamiltonian

[GarneroneZanardiLidar2012PageRank], Eqs. (2) and (5)–(8), in
[arXiv:1109.6546v5](https://arxiv.org/abs/1109.6546v5).

Column stochasticity and a damping parameter below one give a unique
normalized PageRank vector. The Gram Hamiltonian has the same null space
as the stationary equation. Its encoded amplitudes are proportional to
PageRank, and the measurement probabilities are normalized squares.
The endpoint gap follows from contraction, while the interpolation uses
a separate uniform gap certificate.
-/

@[expose] public section

namespace Qatlib.Papers.AdiabPageRank12

open Matrix
open scoped BigOperators Matrix

variable {ι : Type*} [Fintype ι]

/-- The total signed mass of a real vector. -/
def mass (x : ι → ℝ) : ℝ := ∑ i, x i

/-- The sum of the absolute values of the coordinates. -/
noncomputable def oneNorm (x : ι → ℝ) : ℝ := ∑ i, |x i|

private theorem mass_add (x y : ι → ℝ) : mass (x + y) = mass x + mass y := by
  simp [mass, Finset.sum_add_distrib]

private theorem mass_sub (x y : ι → ℝ) : mass (x - y) = mass x - mass y := by
  simp [mass, Finset.sum_sub_distrib]

private theorem mass_smul (c : ℝ) (x : ι → ℝ) : mass (c • x) = c * mass x := by
  simp [mass, Finset.mul_sum]

private theorem one_norm_nonneg (x : ι → ℝ) : 0 ≤ oneNorm x :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

private theorem one_norm_eq_zero {x : ι → ℝ} (h : oneNorm x = 0) : x = 0 := by
  funext i
  have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => abs_nonneg (x j))).mp h i
    (Finset.mem_univ i)
  simpa using hi

private theorem one_norm_smul (c : ℝ) (x : ι → ℝ) : oneNorm (c • x) = |c| * oneNorm x := by
  simp [oneNorm, abs_mul, Finset.mul_sum]

private theorem one_norm_add_le (x y : ι → ℝ) : oneNorm (x + y) ≤ oneNorm x + oneNorm y := by
  rw [oneNorm, oneNorm, oneNorm, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => abs_add_le (x i) (y i)

section Stochastic

variable [DecidableEq ι]

/-- A nonnegative column-stochastic matrix is contractive in the sum norm. -/
theorem one_norm_mulvec_le {P : Matrix ι ι ℝ} (hP : P ∈ colStochastic ℝ ι) (x : ι → ℝ) :
    oneNorm (P *ᵥ x) ≤ oneNorm x := by
  unfold oneNorm
  calc
    (∑ i, |(P *ᵥ x) i|) ≤ ∑ i, ∑ j, |P i j * x j| := by
      exact Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j, |x j| := by
      simp_rw [abs_mul, abs_of_nonneg (nonneg_of_mem_colStochastic hP)]
      rw [Finset.sum_comm]
      simp_rw [← Finset.sum_mul, sum_col_of_mem_colStochastic hP, one_mul]

private theorem damped_fixed_eq_zero {P : Matrix ι ι ℝ} (hP : P ∈ colStochastic ℝ ι)
    {a : ℝ} (ha : 0 ≤ a) (ha₁ : a < 1) {x : ι → ℝ} (hx : x = a • (P *ᵥ x)) : x = 0 := by
  have heq := congrArg oneNorm hx
  rw [one_norm_smul, abs_of_nonneg ha] at heq
  have hle := mul_le_mul_of_nonneg_left (one_norm_mulvec_le hP x) ha
  apply one_norm_eq_zero
  nlinarith [one_norm_nonneg x, mul_nonneg (sub_nonneg.mpr ha₁.le) (one_norm_nonneg x)]

end Stochastic

/-- The matrix which replaces every column by the same teleportation distribution. -/
def teleport (q : ι → ℝ) : Matrix ι ι ℝ := Matrix.of fun i _ => q i

/-- Teleportation preserves the input mass and returns the supplied distribution up to scale. -/
theorem teleport_mulvec (q x : ι → ℝ) : teleport q *ᵥ x = mass x • q := by
  funext i
  change (∑ j, q i * x j) = (∑ j, x j) * q i
  rw [← Finset.mul_sum, mul_comm]

/-- Mix the transition matrix with a teleportation distribution. -/
def googleMatrix (P : Matrix ι ι ℝ) (q : ι → ℝ) (a : ℝ) : Matrix ι ι ℝ :=
  a • P + (1 - a) • teleport q

variable [DecidableEq ι]

/-- Damping between zero and one gives another column-stochastic matrix. -/
theorem google_mem_col_stochastic {P : Matrix ι ι ℝ} (hP : P ∈ colStochastic ℝ ι)
    {q : ι → ℝ} (hq : ∀ i, 0 ≤ q i) (hMass : mass q = 1)
    {a : ℝ} (ha : 0 ≤ a) (ha₁ : a ≤ 1) : googleMatrix P q a ∈ colStochastic ℝ ι := by
  rw [mem_colStochastic_iff_sum]
  constructor
  · intro i j
    change 0 ≤ a * P i j + (1 - a) * q i
    exact add_nonneg (mul_nonneg ha (nonneg_of_mem_colStochastic hP))
      (mul_nonneg (sub_nonneg.mpr ha₁) (hq i))
  · intro j
    change (∑ i, (a * P i j + (1 - a) * q i)) = 1
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sum_col_of_mem_colStochastic hP,
      ← mass, hMass]
    ring

omit [DecidableEq ι] in
/-- One Google iteration adds the teleportation contribution for the current mass. -/
theorem google_mulvec (P : Matrix ι ι ℝ) (q x : ι → ℝ) (a : ℝ) :
    googleMatrix P q a *ᵥ x = a • (P *ᵥ x) + (1 - a) • (mass x • q) := by
  rw [googleMatrix, add_mulVec, smul_mulVec, smul_mulVec, teleport_mulvec]

/-- The affine PageRank equation has a nonnegative normalized solution under damping. -/
theorem exists_page_rank {P : Matrix ι ι ℝ} (hP : P ∈ colStochastic ℝ ι)
    {q : ι → ℝ} (hq : ∀ i, 0 ≤ q i) (hqMass : mass q = 1)
    {a : ℝ} (ha : 0 ≤ a) (ha₁ : a < 1) :
    ∃ p : ι → ℝ, googleMatrix P q a *ᵥ p = p ∧ mass p = 1 ∧ ∀ i, 0 ≤ p i := by
  let A : Matrix ι ι ℝ := 1 - a • P
  let f := A.mulVecLin
  have hinj : Function.Injective f := by
    intro x y hxy
    have hzero : f (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    have hz : x - y - a • (P *ᵥ (x - y)) = 0 := by
      simpa [f, A, sub_mulVec, smul_mulVec] using hzero
    exact sub_eq_zero.mp (damped_fixed_eq_zero hP ha ha₁ (sub_eq_zero.mp hz))
  obtain ⟨p, hp⟩ := (LinearMap.injective_iff_surjective.mp hinj) ((1 - a) • q)
  have hsub : p - a • (P *ᵥ p) = (1 - a) • q := by
    simpa [f, A, sub_mulVec, smul_mulVec] using hp
  have hEq : a • (P *ᵥ p) + (1 - a) • q = p := by
    rw [← hsub, add_sub_cancel]
  have hMass := congrArg mass hEq
  rw [mass_add, mass_smul, mass_smul, hqMass] at hMass
  have hPres : mass (P *ᵥ p) = mass p := sum_mulVec_of_mem_colStochastic hP
  rw [hPres] at hMass
  have hpMass : mass p = 1 := by
    by_contra h
    exact (mul_ne_zero (sub_ne_zero.mpr h) (sub_ne_zero.mpr (ne_of_gt ha₁)))
      (by nlinarith)
  have hqNorm : oneNorm q = 1 := by
    simpa [oneNorm, mass, abs_of_nonneg (hq _)] using hqMass
  have hNorm : oneNorm p ≤ 1 := by
    have hle := one_norm_add_le (a • (P *ᵥ p)) ((1 - a) • q)
    rw [hEq, one_norm_smul, one_norm_smul, hqNorm, abs_of_nonneg ha,
      abs_of_nonneg (sub_nonneg.mpr ha₁.le)] at hle
    have hC := mul_le_mul_of_nonneg_left (one_norm_mulvec_le hP p) ha
    by_contra! hgt
    nlinarith [mul_pos (sub_pos.mpr ha₁) (sub_pos.mpr hgt)]
  have hnonneg : ∀ i, 0 ≤ p i := by
    have hzero : ∑ i, (|p i| - p i) = 0 := by
      apply le_antisymm
      · rw [Finset.sum_sub_distrib, ← oneNorm, ← mass, hpMass]
        exact sub_nonpos.mpr hNorm
      · exact Finset.sum_nonneg fun i _ => sub_nonneg.mpr (le_abs_self _)
    intro i
    have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sub_nonneg.mpr (le_abs_self (p j)))).mp
      hzero i (Finset.mem_univ i)
    rw [← sub_eq_zero.mp hi]
    exact abs_nonneg _
  refine ⟨p, ?_, hpMass, hnonneg⟩
  simpa only [google_mulvec, hpMass, one_smul] using hEq

/-- Strictly positive personalization makes every normalized nonnegative PageRank entry positive. -/
theorem page_rank_positive {P : Matrix ι ι ℝ} (hP : P ∈ colStochastic ℝ ι)
    {q p : ι → ℝ} (hq : ∀ i, 0 < q i) (hp : ∀ i, 0 ≤ p i) (hMass : mass p = 1)
    {a : ℝ} (ha : 0 ≤ a) (ha₁ : a < 1) (hfix : googleMatrix P q a *ᵥ p = p) (i : ι) :
    0 < p i := by
  rw [google_mulvec, hMass, one_smul] at hfix
  have hi := congrFun hfix i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi
  have hPp : 0 ≤ (P *ᵥ p) i := nonneg_mulVec_of_mem_colStochastic hP hp i
  rw [← hi]
  exact add_pos_of_nonneg_of_pos (mul_nonneg ha hPp) (mul_pos (sub_pos.mpr ha₁) (hq i))

/-- Every fixed vector is its total mass times a normalized fixed PageRank vector. -/
theorem fixed_eq_mass_smul {P : Matrix ι ι ℝ} (hP : P ∈ colStochastic ℝ ι) (q : ι → ℝ)
    {a : ℝ} (ha : 0 ≤ a) (ha₁ : a < 1) {p x : ι → ℝ}
    (hp : googleMatrix P q a *ᵥ p = p) (hpMass : mass p = 1)
    (hx : googleMatrix P q a *ᵥ x = x) : x = mass x • p := by
  let y := x - mass x • p
  have hyMass : mass y = 0 := by
    change mass (x - mass x • p) = 0
    rw [mass_sub, mass_smul, hpMass, mul_one, sub_self]
  have hy : googleMatrix P q a *ᵥ y = y := by
    change googleMatrix P q a *ᵥ (x - mass x • p) = x - mass x • p
    rw [mulVec_sub, mulVec_smul, hp, hx]
  rw [google_mulvec, hyMass, zero_smul, smul_zero, add_zero] at hy
  exact sub_eq_zero.mp (damped_fixed_eq_zero hP ha ha₁ hy.symm)

/-- Every real eigenvalue of the damped Google matrix other than one has modulus at most
the damping parameter. -/
theorem google_eigenvalue_abs_le {P : Matrix ι ι ℝ} (hP : P ∈ colStochastic ℝ ι)
    {q x : ι → ℝ} (hq : ∀ i, 0 ≤ q i) (hqMass : mass q = 1)
    {a eigenvalue : ℝ} (ha : 0 ≤ a) (ha₁ : a ≤ 1) (hx : x ≠ 0) (hne : eigenvalue ≠ 1)
    (heig : googleMatrix P q a *ᵥ x = eigenvalue • x) : |eigenvalue| ≤ a := by
  have hPres : mass (googleMatrix P q a *ᵥ x) = mass x :=
    sum_mulVec_of_mem_colStochastic (google_mem_col_stochastic hP hq hqMass ha ha₁)
  rw [heig, mass_smul] at hPres
  have hz : mass x = 0 := by
    have hmul : (eigenvalue - 1) * mass x = 0 := by rw [sub_mul, hPres, one_mul, sub_self]
    exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hne)
  rw [google_mulvec, hz, zero_smul, smul_zero, add_zero] at heig
  have hnorm := congrArg oneNorm heig
  rw [one_norm_smul, one_norm_smul, abs_of_nonneg ha] at hnorm
  have hpos : 0 < oneNorm x :=
    lt_of_le_of_ne (one_norm_nonneg x) (fun h => hx (one_norm_eq_zero h.symm))
  apply le_of_mul_le_mul_right _ hpos
  rw [← hnorm]
  exact mul_le_mul_of_nonneg_left (one_norm_mulvec_le hP x) ha

/-- The residual operator for the stationary equation. -/
def residual (G : Matrix ι ι ℝ) : Matrix ι ι ℝ := 1 - G

/-- The real Gram Hamiltonian in Eq. (6). -/
def hamiltonian (G : Matrix ι ι ℝ) : Matrix ι ι ℝ := (residual G)ᵀ * residual G

/-- The real Gram Hamiltonian is symmetric and positive semidefinite. -/
theorem hamiltonian_pos_semidef (G : Matrix ι ι ℝ) : (hamiltonian G).PosSemidef := by
  simpa only [hamiltonian, conjTranspose_eq_transpose_of_trivial] using
    posSemidef_conjTranspose_mul_self (residual G)

/-- The quadratic energy of a vector is its squared stationary residual. -/
theorem hamiltonian_energy (G : Matrix ι ι ℝ) (x : ι → ℝ) :
    x ⬝ᵥ (hamiltonian G *ᵥ x) = (residual G *ᵥ x) ⬝ᵥ (residual G *ᵥ x) := by
  rw [hamiltonian, ← mulVec_mulVec, dotProduct_transpose_mulVec]

/-- The zero eigenspace is exactly the space of stationary vectors. -/
theorem hamiltonian_mulvec_eq_zero_iff (G : Matrix ι ι ℝ) (x : ι → ℝ) :
    hamiltonian G *ᵥ x = 0 ↔ G *ᵥ x = x := by
  rw [hamiltonian, ← conjTranspose_eq_transpose_of_trivial, conjTranspose_mul_self_mulVec_eq_zero,
    residual, sub_mulVec, one_mulVec, sub_eq_zero, eq_comm]

/-- The entire zero eigenspace of the damped Hamiltonian is spanned by PageRank. -/
theorem google_ground_iff {P : Matrix ι ι ℝ} (hP : P ∈ colStochastic ℝ ι) (q : ι → ℝ)
    {a : ℝ} (ha : 0 ≤ a) (ha₁ : a < 1) {p x : ι → ℝ}
    (hp : googleMatrix P q a *ᵥ p = p) (hpMass : mass p = 1) :
    hamiltonian (googleMatrix P q a) *ᵥ x = 0 ↔ x = mass x • p := by
  rw [hamiltonian_mulvec_eq_zero_iff]
  refine ⟨fixed_eq_mass_smul hP q ha ha₁ hp hpMass, fun h => ?_⟩
  calc
    googleMatrix P q a *ᵥ x = googleMatrix P q a *ᵥ (mass x • p) := congrArg _ h
    _ = mass x • p := by rw [mulVec_smul, hp]
    _ = x := h.symm

/-- The normalized pure state has amplitudes proportional to the PageRank entries. -/
noncomputable def pageRankKet (p : ι → ℝ) : ι → ℂ :=
  fun i => (p i / Real.sqrt (p ⬝ᵥ p) : ℝ)

omit [DecidableEq ι] in
/-- A single common normalization factor recovers every classical entry from its amplitude. -/
theorem page_rank_amplitude {p : ι → ℝ} (hp : p ≠ 0) (i : ι) :
    (Real.sqrt (p ⬝ᵥ p) : ℂ) * pageRankKet p i = (p i : ℂ) := by
  have hn : 0 ≤ p ⬝ᵥ p := Finset.sum_nonneg fun i _ => mul_self_nonneg (p i)
  have hne := (Real.sqrt_ne_zero hn).2 (fun h => hp (dotProduct_self_eq_zero.mp h))
  rw [pageRankKet, ← Complex.ofReal_mul, mul_comm, div_mul_cancel₀ _ hne]

omit [DecidableEq ι] in
/-- Measuring the encoded state gives the squares of the PageRank entries after normalization. -/
theorem page_rank_born (p : ι → ℝ) (i : ι) :
    Complex.normSq (pageRankKet p i) = (p i) ^ 2 / (p ⬝ᵥ p) := by
  have hn : 0 ≤ p ⬝ᵥ p := Finset.sum_nonneg fun i _ => mul_self_nonneg (p i)
  rw [pageRankKet, Complex.normSq_ofReal, ← sq, div_pow, Real.sq_sqrt hn]

omit [DecidableEq ι] in
/-- The PageRank encoding has total Born probability one when the input is nonzero. -/
theorem page_rank_born_sum {p : ι → ℝ} (hp : p ≠ 0) :
    ∑ i, Complex.normSq (pageRankKet p i) = 1 := by
  simp_rw [page_rank_born, pow_two]
  rw [← Finset.sum_div]
  change (p ⬝ᵥ p) / (p ⬝ᵥ p) = 1
  exact div_self (fun h => hp (dotProduct_self_eq_zero.mp h))

/-- The real Hamiltonian extends to the complex encoding of a stationary input. -/
theorem page_rank_ket_ground (G : Matrix ι ι ℝ) {p : ι → ℝ} (hp : G *ᵥ p = p) :
    ((hamiltonian G).map fun r : ℝ => (r : ℂ)) *ᵥ pageRankKet p = 0 := by
  have hr : hamiltonian G *ᵥ ((Real.sqrt (p ⬝ᵥ p))⁻¹ • p) = 0 := by
    rw [mulVec_smul, (hamiltonian_mulvec_eq_zero_iff G p).mpr hp, smul_zero]
  funext i
  have hi := congrFun hr i
  simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
  simp only [mulVec, dotProduct, map_apply, pageRankKet, ← Complex.ofReal_mul, ← Complex.ofReal_sum,
    Pi.zero_apply]
  exact_mod_cast (by simpa only [div_eq_inv_mul, dotProduct] using hi :
    ∑ j, hamiltonian G i j * (p j / Real.sqrt (p ⬝ᵥ p)) = 0)

/-- The endpoint gap condition is a positive lower bound on the squared residual
over the orthogonal complement of the PageRank vector. -/
def ResidualGap (G : Matrix ι ι ℝ) (p : ι → ℝ) (δ : ℝ) : Prop :=
  0 < δ ∧ ∀ x : ι → ℝ, p ⬝ᵥ x = 0 →
    δ * (x ⬝ᵥ x) ≤ (residual G *ᵥ x) ⬝ᵥ (residual G *ᵥ x)

/-- The residual condition gives a lower bound on every nonzero endpoint eigenvalue. -/
theorem endpoint_eigenvalue_ge {G : Matrix ι ι ℝ} {p x : ι → ℝ} {δ E : ℝ}
    (hp : G *ᵥ p = p) (hgap : ResidualGap G p δ) (hx : x ≠ 0) (hE : E ≠ 0)
    (heig : hamiltonian G *ᵥ x = E • x) : δ ≤ E := by
  have hp0 := (hamiltonian_mulvec_eq_zero_iff G p).mpr hp
  have hsym : (hamiltonian G)ᵀ = hamiltonian G := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      (hamiltonian_pos_semidef G).isHermitian.eq
  have hdot : p ⬝ᵥ (E • x) = 0 := by
    rw [← heig, ← hsym, dotProduct_transpose_mulVec, hp0, dotProduct_zero]
  rw [dotProduct_smul, smul_eq_mul] at hdot
  have horth : p ⬝ᵥ x = 0 := (mul_eq_zero.mp hdot).resolve_left hE
  have hle := hgap.2 x horth
  rw [← hamiltonian_energy, heig, dotProduct_smul, smul_eq_mul] at hle
  have hn : 0 < x ⬝ᵥ x := by
    refine lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)) ?_
    exact fun h => hx (dotProduct_self_eq_zero.mp h.symm)
  exact le_of_mul_le_mul_right hle hn

omit [DecidableEq ι] in
private theorem dot_self_le_one_norm_sq (x : ι → ℝ) : x ⬝ᵥ x ≤ oneNorm x ^ 2 := by
  have h := Finset.sum_sq_le_sq_sum_of_nonneg (s := (Finset.univ : Finset ι))
    (f := fun i => |x i|) (fun _ _ => abs_nonneg _)
  simp only [sq_abs] at h
  simpa only [dotProduct, oneNorm, pow_two] using h

omit [DecidableEq ι] in
private theorem one_norm_sq_le_card_dot_self (x : ι → ℝ) :
    oneNorm x ^ 2 ≤ (Fintype.card ι : ℝ) * (x ⬝ᵥ x) := by
  have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset ι)) (f := fun i => |x i|)
  simp only [Finset.card_univ, sq_abs] at h
  simpa only [oneNorm, pow_two, dotProduct] using h

/-- On zero-mass vectors the stationary residual is at least the undamped fraction of the
input one-norm. -/
theorem one_norm_residual_ge {P : Matrix ι ι ℝ} (hP : P ∈ colStochastic ℝ ι) (q : ι → ℝ)
    {a : ℝ} (ha : 0 ≤ a) {x : ι → ℝ} (hx : mass x = 0) :
    (1 - a) * oneNorm x ≤ oneNorm (residual (googleMatrix P q a) *ᵥ x) := by
  let G := googleMatrix P q a
  have hsum : residual G *ᵥ x + G *ᵥ x = x := by
    rw [residual, sub_mulVec, one_mulVec, sub_add_cancel]
  have hxG : G *ᵥ x = a • (P *ᵥ x) := by
    change googleMatrix P q a *ᵥ x = _
    rw [google_mulvec, hx, zero_smul, smul_zero, add_zero]
  have h := one_norm_add_le (residual G *ᵥ x) (G *ᵥ x)
  rw [hsum, hxG, one_norm_smul, abs_of_nonneg ha] at h
  linarith [mul_le_mul_of_nonneg_left (one_norm_mulvec_le hP x) ha]

/-- Damping certifies an endpoint eigenvalue gap of at least `(1 - a)^2 / n`, where `n`
is the number of pages. The bound applies to the Gram Hamiltonian of a directed Google matrix. -/
theorem google_residual_gap [Nonempty ι] {P : Matrix ι ι ℝ} (hP : P ∈ colStochastic ℝ ι)
    (q : ι → ℝ) {a : ℝ} (ha : 0 ≤ a) (ha₁ : a < 1) {p : ι → ℝ}
    (hp : googleMatrix P q a *ᵥ p = p) (hpMass : mass p = 1) :
    ResidualGap (googleMatrix P q a) p ((1 - a)^2 / Fintype.card ι) := by
  have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  refine ⟨div_pos (sq_pos_of_pos (sub_pos.mpr ha₁)) hn, fun x horth => ?_⟩
  let G := googleMatrix P q a
  let y := x - mass x • p
  have hy : mass y = 0 := by
    change mass (x - mass x • p) = 0
    rw [mass_sub, mass_smul, hpMass, mul_one, sub_self]
  have hpx : x ⬝ᵥ p = 0 := by rw [dotProduct_comm, horth]
  have hyy : x ⬝ᵥ x ≤ y ⬝ᵥ y := by
    change x ⬝ᵥ x ≤ (x - mass x • p) ⬝ᵥ (x - mass x • p)
    simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      horth, hpx, mul_zero, sub_zero, zero_sub]
    have hpSq : 0 ≤ p ⬝ᵥ p := Finset.sum_nonneg fun i _ => mul_self_nonneg (p i)
    nlinarith [mul_nonneg (sq_nonneg (mass x)) hpSq]
  have hp0 : residual G *ᵥ p = 0 := by
    rw [residual, sub_mulVec, one_mulVec, hp, sub_self]
  have hres : residual G *ᵥ y = residual G *ᵥ x := by
    change residual G *ᵥ (x - mass x • p) = _
    rw [mulVec_sub, mulVec_smul, hp0, smul_zero, sub_zero]
  have hLower := one_norm_residual_ge hP q ha hy
  rw [hres] at hLower
  have hsq := pow_le_pow_left₀ (mul_nonneg (sub_nonneg.mpr ha₁.le) (one_norm_nonneg y)) hLower 2
  change (1 - a)^2 / (Fintype.card ι : ℝ) * (x ⬝ᵥ x) ≤
    (residual G *ᵥ x) ⬝ᵥ (residual G *ᵥ x)
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ hn).2
  calc
    (1 - a)^2 * (x ⬝ᵥ x) ≤ (1 - a)^2 * oneNorm y ^ 2 :=
      mul_le_mul_of_nonneg_left (hyy.trans (dot_self_le_one_norm_sq y)) (sq_nonneg _)
    _ = ((1 - a) * oneNorm y)^2 := by rw [mul_pow]
    _ ≤ oneNorm (residual G *ᵥ x)^2 := hsq
    _ ≤ (Fintype.card ι : ℝ) * ((residual G *ᵥ x) ⬝ᵥ (residual G *ᵥ x)) :=
      one_norm_sq_le_card_dot_self _
    _ = _ := mul_comm _ _

/-- The linear interpolation in Eq. (8) between the initial and problem Hamiltonians. -/
def path (initial target : Matrix ι ι ℝ) (s : ℝ) : Matrix ι ι ℝ :=
  (1 - s) • initial + s • target

omit [Fintype ι] [DecidableEq ι] in
/-- The two endpoints equal the supplied initial and problem Hamiltonians. -/
theorem path_endpoints (initial target : Matrix ι ι ℝ) :
    path initial target 0 = initial ∧ path initial target 1 = target := by
  simp [path]

/-- Uniform classical PageRank for the complete-graph starting distribution. -/
noncomputable def uniformRank : ι → ℝ := fun _ => (Fintype.card ι : ℝ)⁻¹

/-- A transition with row sums one, as for the complete graph, fixes the uniform initial
distribution under uniform teleportation. -/
theorem uniform_initial_ground [Nonempty ι] {P : Matrix ι ι ℝ} (hP : P ∈ rowStochastic ℝ ι)
    (a : ℝ) : hamiltonian (googleMatrix P uniformRank a) *ᵥ uniformRank = 0 := by
  apply (hamiltonian_mulvec_eq_zero_iff _ _).mpr
  have hn : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hMass : mass (uniformRank : ι → ℝ) = 1 := by
    simpa only [mass, uniformRank, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
      mul_inv_cancel₀ hn
  have hPfix : P *ᵥ (uniformRank : ι → ℝ) = uniformRank := by
    funext i
    simp only [mulVec, dotProduct, uniformRank, ← Finset.sum_mul,
      sum_row_of_mem_rowStochastic hP, one_mul]
  rw [google_mulvec, hMass, one_smul, hPfix, ← add_smul]
  simp

/-- A uniform path certificate gives a normalized ground vector, its energy and a
Rayleigh lower bound above that energy at each interpolation parameter. -/
def UniformPathGap (initial target : Matrix ι ι ℝ) (δ : ℝ) : Prop :=
  0 < δ ∧ ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
    ∃ (E : ℝ) (ψ : ι → ℝ), ψ ⬝ᵥ ψ = 1 ∧ path initial target s *ᵥ ψ = E • ψ ∧
      ∀ x : ι → ℝ, ψ ⬝ᵥ x = 0 → (E + δ) * (x ⬝ᵥ x) ≤ x ⬝ᵥ (path initial target s *ᵥ x)

omit [DecidableEq ι] in
/-- A uniform Rayleigh certificate bounds every excited eigenvalue along a symmetric
interpolation by the certified ground energy plus the same positive gap. -/
theorem uniform_gap_excited_eigenvalue {initial target : Matrix ι ι ℝ} {δ s : ℝ}
    (hInit : initialᵀ = initial) (hTarget : targetᵀ = target)
    (hGap : UniformPathGap initial target δ) (hs₀ : 0 ≤ s) (hs₁ : s ≤ 1) :
    ∃ (E : ℝ) (ψ : ι → ℝ), ψ ⬝ᵥ ψ = 1 ∧ path initial target s *ᵥ ψ = E • ψ ∧
      ∀ (F : ℝ) (x : ι → ℝ), x ≠ 0 → F ≠ E → path initial target s *ᵥ x = F • x → E + δ ≤ F := by
  obtain ⟨E, ψ, hψ, hE, hRayleigh⟩ := hGap.2 s hs₀ hs₁
  refine ⟨E, ψ, hψ, hE, fun F x hx hFE hF => ?_⟩
  have hsym : (path initial target s)ᵀ = path initial target s := by
    simp [path, hInit, hTarget]
  have hprod : F * (ψ ⬝ᵥ x) = E * (ψ ⬝ᵥ x) := by
    calc
      F * (ψ ⬝ᵥ x) = ψ ⬝ᵥ (path initial target s *ᵥ x) := by
        rw [hF, dotProduct_smul, smul_eq_mul]
      _ = ψ ⬝ᵥ ((path initial target s)ᵀ *ᵥ x) := by rw [hsym]
      _ = x ⬝ᵥ (path initial target s *ᵥ ψ) := dotProduct_transpose_mulVec _ _ _
      _ = E * (ψ ⬝ᵥ x) := by rw [hE, dotProduct_smul, smul_eq_mul, dotProduct_comm x ψ]
  have hzero : (F - E) * (ψ ⬝ᵥ x) = 0 := by rw [sub_mul, hprod, sub_self]
  have horth : ψ ⬝ᵥ x = 0 := (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hFE)
  have hbound := hRayleigh x horth
  rw [hF, dotProduct_smul, smul_eq_mul] at hbound
  have hpos : 0 < x ⬝ᵥ x :=
    lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg (x i))
      (fun h => hx (dotProduct_self_eq_zero.mp h.symm))
  exact le_of_mul_le_mul_right hbound hpos

end Qatlib.Papers.AdiabPageRank12
