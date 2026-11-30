/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.DoubleBracket25.MainResults.EffectiveIdempotence
public import Qatlib.Papers.DoubleBracket25.MainResults.Supporting
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.LinearAlgebra.Matrix.FiniteDimensional

/-!
# Exact double-bracket polynomial synthesis

For a Hermitian matrix and a normalized pure state, the double-bracket exponential
rotates the state in the plane spanned by the state and its centered Hamiltonian
image. A subsequent phase gate acts on the state component and fixes the centered
image. These identities implement the real and complex linear factors in
[SuzukiEtAl2025DoubleBracket], Lemma 1 and Theorem 2.

The duration formulas require positive energy variance. The recursive synthesis
uses this hypothesis at every applied factor and implements the monic product.
An arbitrary nonzero leading coefficient contributes its global phase.
See the [versioned preprint](https://arxiv.org/abs/2504.01077v3).
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Matrix
open scoped BigOperators Matrix.Norms.L2Operator
open Qatlib.Papers.DoubleBracket25.MainResults hiding comm

namespace Qatlib.Papers.DoubleBracket25.MainResults

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

local notation "commutator" => Qatlib.Papers.DoubleBracket25.MainResults.comm

/-- Divide a state vector by its Euclidean norm. At the zero vector the result is zero. -/
def normalizeState (u : ι → ℂ) : ι → ℂ :=
  ((vecNorm u)⁻¹ : ℂ) • u

omit [DecidableEq ι] in
/-- Left multiplication by the pure-state matrix extracts the component along the state. -/
private theorem pure_mulVec (ψ u : ι → ℂ) :
    pureDM ψ *ᵥ u = vecInner ψ u • ψ := by
  funext i
  simp only [mulVec, dotProduct, pureDM, Matrix.of_apply, vecInner, Pi.smul_apply, smul_eq_mul]
  rw [mul_comm _ (ψ i), Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => mul_assoc _ _ _

omit [DecidableEq ι] in
/-- The expectation of a Hermitian matrix is real. -/
private theorem inner_hamiltonian (H : Matrix ι ι ℂ) (hH : H.IsHermitian) (u : ι → ℂ) :
    vecInner u (H *ᵥ u) = (energy H u : ℂ) := by
  have hc := hH.star_dotProduct_mulVec_comm u u
  change star (vecInner u (H *ᵥ u)) = vecInner u (H *ᵥ u) at hc
  apply Complex.ext
  · rfl
  · have hi := congrArg Complex.im hc
    simp only [Complex.star_def, Complex.conj_im] at hi
    simp only [Complex.ofReal_im]
    linarith

/-- The squared norm of a complex shift is the variance plus the squared residual mean. -/
private theorem shift_norm (H : Matrix ι ι ℂ) (hH : H.IsHermitian)
    (ψ : ι → ℂ) (hψ : vecInner ψ ψ = 1) (z : ℂ) :
    vecNorm ((H - z • (1 : Matrix ι ι ℂ)) *ᵥ ψ) =
      Real.sqrt (energyVariance H ψ + ‖(energy H ψ : ℂ) - z‖ ^ 2) := by
  have hE := inner_hamiltonian H hH ψ
  have hE' : vecInner (H *ᵥ ψ) ψ = (energy H ψ : ℂ) := by
    have he : star (vecInner ψ (H *ᵥ ψ)) = vecInner (H *ᵥ ψ) ψ := by
      simp [vecInner, mul_comm]
    rw [hE, Complex.star_def, Complex.conj_ofReal] at he
    exact he.symm
  have hHH : (star (H *ᵥ ψ) ⬝ᵥ (H *ᵥ ψ)) = vecInner ψ ((H * H) *ᵥ ψ) := by
    rw [star_mulVec, hH.eq, ← dotProduct_mulVec, mulVec_mulVec]
    rfl
  have hψ' : star ψ ⬝ᵥ ψ = 1 := hψ
  have hE₁ : star ψ ⬝ᵥ (H *ᵥ ψ) = (energy H ψ : ℂ) := hE
  have hE₂ : star (H *ᵥ ψ) ⬝ᵥ ψ = (energy H ψ : ℂ) := hE'
  unfold vecNorm
  congr 1
  change (star ((H - z • (1 : Matrix ι ι ℂ)) *ᵥ ψ) ⬝ᵥ
    ((H - z • (1 : Matrix ι ι ℂ)) *ᵥ ψ)).re = _
  rw [sub_mulVec, smul_mulVec, one_mulVec, star_sub, star_smul,
    sub_dotProduct, dotProduct_sub, dotProduct_sub, smul_dotProduct,
    smul_dotProduct, dotProduct_smul, dotProduct_smul, hHH, hψ', hE₁, hE₂]
  simp only [energyVariance, smul_eq_mul, Complex.star_def, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im,
    Complex.one_re, Complex.one_im, Complex.sq_norm, Complex.normSq_apply]
  ring

omit [DecidableEq ι] in
/-- The centered Hamiltonian image is orthogonal to the input state. -/
private theorem pure_mulVec_centered (H : Matrix ι ι ℂ) (hH : H.IsHermitian)
    (ψ : ι → ℂ) (hψ : vecInner ψ ψ = 1) :
    pureDM ψ *ᵥ (H *ᵥ ψ - (energy H ψ : ℂ) • ψ) = 0 := by
  rw [pure_mulVec]
  change (star ψ ⬝ᵥ (H *ᵥ ψ - (energy H ψ : ℂ) • ψ)) • ψ = 0
  rw [dotProduct_sub, dotProduct_smul]
  change (vecInner ψ (H *ᵥ ψ) - (energy H ψ : ℂ) * vecInner ψ ψ) • ψ = 0
  rw [inner_hamiltonian H hH, hψ, mul_one, sub_self, zero_smul]

omit [DecidableEq ι] in
/-- The commutator sends the input to minus its centered Hamiltonian image. -/
private theorem comm_mulVec (H : Matrix ι ι ℂ) (hH : H.IsHermitian)
    (ψ : ι → ℂ) (hψ : vecInner ψ ψ = 1) :
    commutator (pureDM ψ) H *ᵥ ψ = -(H *ᵥ ψ - (energy H ψ : ℂ) • ψ) := by
  unfold Qatlib.Papers.DoubleBracket25.MainResults.comm
  simp only [sub_mulVec, ← mulVec_mulVec, pure_mulVec, hψ,
    inner_hamiltonian H hH, one_smul, neg_sub]

/-- The square of the commutator acts on the input by minus its energy variance. -/
private theorem comm_sq_mulVec (H : Matrix ι ι ℂ) (hH : H.IsHermitian)
    (ψ : ι → ℂ) (hψ : vecInner ψ ψ = 1) :
    (commutator (pureDM ψ) H) ^ 2 *ᵥ ψ = -(energyVariance H ψ : ℂ) • ψ := by
  let w := H *ᵥ ψ - (energy H ψ : ℂ) • ψ
  have hE := inner_hamiltonian H hH ψ
  have hHH := inner_hamiltonian (H * H) (by
    simp only [Matrix.IsHermitian, conjTranspose_mul, hH.eq]) ψ
  have hHw : vecInner ψ (H *ᵥ w) = (energyVariance H ψ : ℂ) := by
    dsimp [w]
    rw [mulVec_sub, mulVec_smul, mulVec_mulVec]
    change (star ψ ⬝ᵥ ((H * H) *ᵥ ψ - (energy H ψ : ℂ) • (H *ᵥ ψ))) = _
    rw [dotProduct_sub, dotProduct_smul]
    change vecInner ψ ((H * H) *ᵥ ψ) - (energy H ψ : ℂ) * vecInner ψ (H *ᵥ ψ) = _
    rw [hE, hHH]
    simp [energyVariance, energy, pow_two]
  rw [pow_two, ← mulVec_mulVec, comm_mulVec H hH ψ hψ]
  change commutator (pureDM ψ) H *ᵥ (-w) = _
  unfold Qatlib.Papers.DoubleBracket25.MainResults.comm
  simp only [mulVec_neg, sub_mulVec, ← mulVec_mulVec, pure_mulVec ψ (H *ᵥ w),
    hHw, show pureDM ψ *ᵥ w = 0 from pure_mulVec_centered H hH ψ hψ,
    mulVec_zero, sub_zero, neg_smul]

/-- A skew-Hermitian matrix exponentiates to a unitary matrix. -/
private theorem exp_unitary (A : Matrix ι ι ℂ) (hA : Aᴴ = -A) :
    NormedSpace.exp A ∈ Matrix.unitaryGroup ι ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, ← Matrix.exp_conjTranspose,
    hA, ← Matrix.exp_add_of_commute (-A) A (Commute.refl A).neg_left, neg_add_cancel,
    NormedSpace.exp_zero]

/-- The real-time commutator exponential of two Hermitian matrices is unitary. -/
private theorem bracket_unitary (A H : Matrix ι ι ℂ)
    (hA : A.IsHermitian) (hH : H.IsHermitian) (s : ℝ) :
    bracketExp s A H ∈ Matrix.unitaryGroup ι ℂ := by
  apply exp_unitary
  rw [conjTranspose_smul]
  simp [Qatlib.Papers.DoubleBracket25.MainResults.comm, conjTranspose_sub, conjTranspose_mul,
    hA.eq, hH.eq]
  rw [← smul_neg, neg_sub]

/-- The commutator rotation with shifted mean `a` acts in the energy plane. -/
private theorem rotate_centered (H : Matrix ι ι ℂ) (hH : H.IsHermitian)
    (ψ : ι → ℂ) (hψ : vecInner ψ ψ = 1) (hV : 0 < energyVariance H ψ) (a : ℝ) :
    let V := energyVariance H ψ
    let n := Real.sqrt (V + a ^ 2)
    let s := -(1 / Real.sqrt V) * Real.arccos (a / n)
    bracketExp s (pureDM ψ) H *ᵥ ψ =
      (n⁻¹ : ℂ) • ((a : ℂ) • ψ + (H *ᵥ ψ - (energy H ψ : ℂ) • ψ)) := by
  dsimp only
  set V := energyVariance H ψ
  let v := Real.sqrt V
  let n := Real.sqrt (V + a ^ 2)
  let s := -(1 / v) * Real.arccos (a / n)
  change bracketExp s (pureDM ψ) H *ᵥ ψ = _
  have hv : 0 < v := Real.sqrt_pos.2 hV
  have hn : 0 < n := Real.sqrt_pos.2 (by positivity)
  have hv₂ : v ^ 2 = V := Real.sq_sqrt hV.le
  have hn₂ : n ^ 2 = V + a ^ 2 := Real.sq_sqrt (by positivity)
  have hb : (a / n) ^ 2 ≤ 1 := by
    rw [div_pow, div_le_one₀ (sq_pos_of_pos hn), hn₂]
    linarith
  have hlo : -1 ≤ a / n := by nlinarith [sq_nonneg (a / n + 1)]
  have hhi : a / n ≤ 1 := by nlinarith [sq_nonneg (a / n - 1)]
  have hs : s * v = -Real.arccos (a / n) := by
    dsimp [s]
    field_simp
  have hcos : Real.cos (s * v) = a / n := by
    rw [hs, Real.cos_neg, Real.cos_arccos hlo hhi]
  have hsin : Real.sin (s * v) = -(v / n) := by
    have he : 1 - (a / n) ^ 2 = (v / n) ^ 2 := by
      field_simp
      linarith
    rw [hs, Real.sin_neg, Real.sin_arccos, he, Real.sqrt_sq (div_nonneg hv.le hn.le)]
  have hA : idemA H ψ s = -n⁻¹ := by
    change Real.sin (s * v) / v = _
    rw [hsin]
    field_simp
  have hB : idemB H ψ s * V = 1 - a / n := by
    change (1 - Real.cos (s * v)) / V * V = _
    rw [hcos, div_mul_cancel₀ _ hV.ne']
  rw [SourcePropositionB2 H hH ψ hψ, add_mulVec, add_mulVec, one_mulVec,
    smul_mulVec, smul_mulVec, comm_mulVec H hH ψ hψ, comm_sq_mulVec H hH ψ hψ,
    hA, smul_smul, ← Complex.ofReal_neg V, ← Complex.ofReal_mul, mul_neg, hB]
  push_cast
  module

/-- [SuzukiEtAl2025DoubleBracket], Lemma 1. At positive variance the duration of
Eq. (8) yields a unitary whose action is the Euclidean-normalized real shift. -/
theorem real_shift_unitary_synthesis (H : Matrix ι ι ℂ) (hH : H.IsHermitian)
    (ψ : ι → ℂ) (hψ : vecInner ψ ψ = 1) (hV : 0 < energyVariance H ψ) (α : ℝ) :
    let E := energy H ψ
    let V := energyVariance H ψ
    let s := -(1 / Real.sqrt V) * Real.arccos ((E - α) / Real.sqrt (V + (E - α) ^ 2))
    let U := bracketExp s (pureDM ψ) H
    U ∈ Matrix.unitaryGroup ι ℂ ∧
      U *ᵥ ψ = normalizeState ((H - (α : ℂ) • (1 : Matrix ι ι ℂ)) *ᵥ ψ) := by
  dsimp only
  refine ⟨bracket_unitary _ _ (pureDM_hermitian ψ) hH _, ?_⟩
  rw [rotate_centered H hH ψ hψ hV (energy H ψ - α), normalizeState, shift_norm H hH ψ hψ]
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    sub_mulVec, smul_mulVec, one_mulVec]
  push_cast
  module

/-- Exponentiating a matrix exponentiates its eigenvalue on the same vector. -/
private theorem exp_mulVec_of_eigen (A : Matrix ι ι ℂ) (u : ι → ℂ) (c : ℂ)
    (hu : A *ᵥ u = c • u) : NormedSpace.exp A *ᵥ u = Complex.exp c • u := by
  let action : Matrix ι ι ℂ →L[ℂ] (ι → ℂ) :=
    ((Matrix.mulVecBilin ℂ ℂ).flip u).toContinuousLinearMap
  have hpow (n : ℕ) : A ^ n *ᵥ u = c ^ n • u := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, ← mulVec_mulVec, hu, mulVec_smul, ih, smul_smul, mul_comm, ← pow_succ]
  have hm := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) A).mapL action
  have hc := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) c).smul_const u
  have he (n : ℕ) : action ((n.factorial : ℂ)⁻¹ • A ^ n) =
      (n.factorial : ℂ)⁻¹ • (c ^ n • u) := by
    change ((n.factorial : ℂ)⁻¹ • A ^ n) *ᵥ u = _
    rw [smul_mulVec, hpow]
  simp_rw [he] at hm
  rw [← Complex.exp_eq_exp_ℂ] at hc
  exact hm.unique (by simpa only [smul_smul, smul_eq_mul] using hc)

/-- The pure-state phase gate multiplies the state component by a scalar phase. -/
private theorem phase_mulVec_state (θ : ℝ) (ψ : ι → ℂ) (hψ : vecInner ψ ψ = 1) :
    phaseExp θ ψ *ᵥ ψ = Complex.exp ((θ : ℂ) * Complex.I) • ψ := by
  apply exp_mulVec_of_eigen
  rw [smul_mulVec, pure_mulVec, hψ, one_smul]

/-- The pure-state phase gate fixes vectors in the kernel of the pure-state matrix. -/
private theorem phase_mulVec_orthogonal (θ : ℝ) (ψ w : ι → ℂ)
    (hw : pureDM ψ *ᵥ w = 0) : phaseExp θ ψ *ᵥ w = w := by
  unfold phaseExp
  simpa only [Complex.exp_zero, one_smul] using
    exp_mulVec_of_eigen (((θ : ℂ) * Complex.I) • pureDM ψ) w 0
      (by rw [smul_mulVec, hw, smul_zero, zero_smul])

/-- Multiplying the absolute residual mean by the paper's phase recovers the complex mean.
At zero residual mean the equality holds for the totalized argument convention. -/
private theorem polar_residual (E : ℝ) (z : ℂ) :
    Complex.exp ((thetaOf E z : ℂ) * Complex.I) * (‖(E : ℂ) - z‖ : ℂ) = (E : ℂ) - z := by
  let c : ℂ := (E : ℂ) - z
  change Complex.exp ((Complex.arg (c / (‖c‖ : ℂ)) : ℂ) * Complex.I) * (‖c‖ : ℂ) = c
  by_cases hc : c = 0
  · simp [hc]
  rw [div_eq_mul_inv, ← Complex.ofReal_inv,
    Complex.arg_mul_real (inv_pos.mpr (norm_pos_iff.mpr hc)) c, mul_comm]
  exact Complex.norm_mul_exp_arg_mul_I c

/-- [SuzukiEtAl2025DoubleBracket], Eq. (16). The prescribed commutator rotation and
phase gate realize the Euclidean-normalized complex shift at positive variance. -/
theorem complex_shift_synthesis (H : Matrix ι ι ℂ) (hH : H.IsHermitian)
    (ψ : ι → ℂ) (hψ : vecInner ψ ψ = 1) (hV : 0 < energyVariance H ψ) (z : ℂ) :
    qspStep H (thetaOf (energy H ψ) z) (sOf (energy H ψ) (energyVariance H ψ) z) ψ =
      normalizeState ((H - z • (1 : Matrix ι ι ℂ)) *ᵥ ψ) := by
  let E := energy H ψ
  let a := ‖(E : ℂ) - z‖
  let θ := thetaOf E z
  let w := H *ᵥ ψ - (E : ℂ) • ψ
  unfold qspStep sOf normalizeState
  rw [rotate_centered H hH ψ hψ hV a, shift_norm H hH ψ hψ z,
    mulVec_smul, mulVec_add, mulVec_smul]
  rw [show phaseExp θ ψ *ᵥ w = w from
    phase_mulVec_orthogonal θ ψ w (pure_mulVec_centered H hH ψ hψ)]
  rw [phase_mulVec_state θ ψ hψ, smul_smul, mul_comm (a : ℂ), polar_residual,
    sub_mulVec, smul_mulVec, one_mulVec]
  congr 1
  dsimp [w]
  module

/-- Applying a unitary matrix preserves the squared Euclidean normalization. -/
private theorem inner_unitary (U : Matrix ι ι ℂ) (hU : U ∈ Matrix.unitaryGroup ι ℂ)
    (ψ : ι → ℂ) : vecInner (U *ᵥ ψ) (U *ᵥ ψ) = vecInner ψ ψ := by
  have hu : Uᴴ * U = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
  change star (U *ᵥ ψ) ⬝ᵥ (U *ᵥ ψ) = star ψ ⬝ᵥ ψ
  rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, hu, one_mulVec]

/-- The exact double-bracket recursion preserves normalization for arbitrary real
durations and phase angles, since each step is a product of two unitaries. -/
theorem qsp_iter_normalized (H : Matrix ι ι ℂ) (hH : H.IsHermitian)
    (θ s : ℕ → ℝ) (ψ : ι → ℂ) (hψ : vecInner ψ ψ = 1) (K : ℕ) :
    vecInner (qspIter H θ s ψ K) (qspIter H θ s ψ K) = 1 := by
  induction K with
  | zero => exact hψ
  | succ k ih =>
    let u := qspIter H θ s ψ k
    have ht : phaseExp (θ k) u ∈ Matrix.unitaryGroup ι ℂ := by
      apply exp_unitary
      rw [conjTranspose_smul, (pureDM_hermitian u).eq, ← neg_smul]
      simp [Complex.conj_I]
    rw [qspIter, qspStep, inner_unitary _ ht,
      inner_unitary _ (bracket_unitary _ _ (pureDM_hermitian u) hH _)]
    exact ih

omit [DecidableEq ι] in
/-- Scaling a vector scales its Euclidean norm by the modulus of the scalar. -/
private theorem vec_norm_smul (c : ℂ) (u : ι → ℂ) : vecNorm (c • u) = ‖c‖ * vecNorm u := by
  have he : vecInner (c • u) (c • u) = (star c * c) * vecInner u u := by
    change star (c • u) ⬝ᵥ (c • u) = (star c * c) * (star u ⬝ᵥ u)
    rw [star_smul, smul_dotProduct, dotProduct_smul]
    change star c * (c * (star u ⬝ᵥ u)) = _
    ring
  have hc : star c * c = (Complex.normSq c : ℂ) := Complex.normSq_eq_conj_mul_self.symm
  rw [vecNorm, he, hc]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [Real.sqrt_mul (Complex.normSq_nonneg c), Complex.normSq_eq_norm_sq,
    Real.sqrt_sq (norm_nonneg c), vecNorm]

omit [DecidableEq ι] in
/-- Normalizing a scaled vector keeps only the scalar's phase. -/
private theorem normalize_smul (c : ℂ) (u : ι → ℂ) :
    normalizeState (c • u) = ((‖c‖ : ℂ)⁻¹ * c) • normalizeState u := by
  rw [normalizeState, vec_norm_smul, normalizeState, Complex.ofReal_mul, _root_.mul_inv_rev]
  simp only [smul_smul]
  congr 1
  ring

/-- Every shifted factor commutes with the earlier product since all are affine in the same H. -/
private theorem shift_commutes_product (H : Matrix ι ι ℂ) (z : ℕ → ℂ) (k : ℕ) (c : ℂ) :
    Commute (H - c • (1 : Matrix ι ι ℂ)) (polyProd H z k) := by
  have hc : Commute (H - c • (1 : Matrix ι ι ℂ)) H :=
    (Commute.refl H).sub_left ((Commute.one_left H).smul_left c)
  induction k with
  | zero => exact Commute.one_right _
  | succ k ih =>
    rw [polyProd]
    exact ih.mul_right (hc.sub_right ((Commute.one_right _).smul_right _))

/-- [SuzukiEtAl2025DoubleBracket], Theorem 2. The exact recursion computes the
normalized monic matrix polynomial provided the variance is positive at each
input to a factor and the phases and durations are chosen as in Eq. (17). -/
theorem qsp_iter_monic_synthesis (H : Matrix ι ι ℂ) (hH : H.IsHermitian)
    (θ s : ℕ → ℝ) (ψ : ι → ℂ) (hψ : vecInner ψ ψ = 1) (z : ℕ → ℂ) (K : ℕ)
    (hV : ∀ k < K, 0 < energyVariance H (qspIter H θ s ψ k))
    (hθ : ∀ k < K, θ k = thetaOf (energy H (qspIter H θ s ψ k)) (z k))
    (hs : ∀ k < K, s k = sOf (energy H (qspIter H θ s ψ k))
      (energyVariance H (qspIter H θ s ψ k)) (z k)) :
    qspIter H θ s ψ K = normalizeState (polyProd H z K *ᵥ ψ) := by
  induction K with
  | zero =>
    rw [qspIter, polyProd, one_mulVec, normalizeState, vecNorm, hψ]
    simp
  | succ k ih =>
    have hk := Nat.lt_succ_self k
    have hp := ih
      (fun j hj => hV j (Nat.lt_trans hj hk))
      (fun j hj => hθ j (Nat.lt_trans hj hk))
      (fun j hj => hs j (Nat.lt_trans hj hk))
    have hn := qsp_iter_normalized H hH θ s ψ hψ k
    have hnorm : vecNorm (polyProd H z k *ᵥ ψ) ≠ 0 := by
      intro hz
      rw [hp, normalizeState, hz] at hn
      simp [vecInner] at hn
    let n := vecNorm (polyProd H z k *ᵥ ψ)
    have hnpos : 0 < n := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hnorm)
    have hscale : ((‖(n : ℂ)⁻¹‖ : ℂ)⁻¹ * (n : ℂ)⁻¹) = 1 := by
      rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hnpos,
        Complex.ofReal_inv, inv_inv, mul_inv_cancel₀ (by exact_mod_cast hnpos.ne')]
    have hp' : qspIter H θ s ψ k =
        ((vecNorm (polyProd H z k *ᵥ ψ))⁻¹ : ℂ) • (polyProd H z k *ᵥ ψ) := hp
    rw [qspIter, hθ k hk, hs k hk, complex_shift_synthesis H hH _ hn (hV k hk),
      hp', mulVec_smul, normalize_smul, hscale, one_smul, mulVec_mulVec,
      (shift_commutes_product H z k (z k)).eq, polyProd]

/-- The normalized action of the paper's polynomial with a nonzero leading coefficient
is the recursive output multiplied by the coefficient's unit-modulus phase.
For a positive real leading coefficient the phase equals one. -/
theorem qsp_iter_polynomial_synthesis (H : Matrix ι ι ℂ) (hH : H.IsHermitian)
    (θ s : ℕ → ℝ) (ψ : ι → ℂ) (hψ : vecInner ψ ψ = 1) (z : ℕ → ℂ) (K : ℕ)
    (hV : ∀ k < K, 0 < energyVariance H (qspIter H θ s ψ k))
    (hθ : ∀ k < K, θ k = thetaOf (energy H (qspIter H θ s ψ k)) (z k))
    (hs : ∀ k < K, s k = sOf (energy H (qspIter H θ s ψ k))
      (energyVariance H (qspIter H θ s ψ k)) (z k))
    (a : ℂ) (ha : a ≠ 0) :
    ∃ phase : ℂ, ‖phase‖ = 1 ∧
      normalizeState (polyEval H a K z *ᵥ ψ) = phase • qspIter H θ s ψ K := by
  refine ⟨(‖a‖ : ℂ)⁻¹ * a, ?_, ?_⟩
  · rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg a),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr ha)]
  · rw [polyEval, smul_mulVec, normalize_smul, qsp_iter_monic_synthesis H hH θ s ψ hψ z K hV hθ hs]

end Qatlib.Papers.DoubleBracket25.MainResults
