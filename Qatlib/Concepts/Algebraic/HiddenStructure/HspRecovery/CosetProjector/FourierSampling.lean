/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Algebraic.HiddenStructure.HspRecovery.CosetProjector.SubgroupAverage
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Fourier sampling of a finite left coset

The single-block formula and basis dependence are from [MooreEtAl2002], Appendix A
([arXiv](https://arxiv.org/abs/quant-ph/0211124v3)).
We use the convention in which the Fourier coefficient of a group basis vector
at a unitary representation is a positive scalar times the representation matrix.
For a normalized left coset this yields the translate of the subgroup projector.
The squared Frobenius norm gives the weak label mass. Squared matrix entries give the
joint label and coordinate masses in specified bases. No circuit access is required.
-/

open Matrix
open scoped BigOperators Matrix Matrix.Norms.Frobenius

namespace Qatlib.Concepts.HspRecovery.CosetProjector

variable {G ι : Type*} [Group G] [Fintype G] [Fintype ι] [DecidableEq ι]

/-- The amplitudes of the uniform pure state on the left coset `cH`. -/
noncomputable def leftCosetState (H : Subgroup G) [Fintype H] (c : G) (g : G) : ℂ := by
  classical
  exact if c⁻¹ * g ∈ H then (Real.sqrt (Fintype.card H : ℝ) : ℂ)⁻¹ else 0

open scoped Classical in
/-- A left translate of a subgroup can be summed using the subgroup itself as index. -/
private theorem sum_leftCoset {M : Type*} [AddCommMonoid M] (H : Subgroup G)
    [Fintype H] (c : G) (f : G → M) :
    (∑ g : G, if c⁻¹ * g ∈ H then f g else 0) = ∑ h : H, f (c * (h : G)) := by
  classical
  calc
    _ = ∑ g : G, if g ∈ H then f (c * g) else 0 := by
      symm
      refine Fintype.sum_equiv (Equiv.mulLeft c) _ _ fun g => ?_
      change (if g ∈ H then f (c * g) else 0) =
        (if c⁻¹ * (c * g) ∈ H then f (c * g) else 0)
      rw [inv_mul_cancel_left]
    _ = _ := by
      rw [← Finset.sum_filter]
      exact Finset.sum_subtype (Finset.univ.filter (· ∈ H)) (by simp) _

/-- The left coset state has total squared Euclidean amplitude one. -/
theorem leftCosetState_normalized (H : Subgroup G) [Fintype H] (c : G) :
    ∑ g : G, ‖leftCosetState H c g‖ ^ 2 = 1 := by
  classical
  have hH : (0 : ℝ) < Fintype.card H := Nat.cast_pos.mpr Fintype.card_pos
  have hsum : (∑ g : G, ‖leftCosetState H c g‖ ^ 2) =
      ∑ h : H, ‖(Real.sqrt (Fintype.card H : ℝ) : ℂ)⁻¹‖ ^ 2 := by
    rw [← sum_leftCoset H c (fun _ => ‖(Real.sqrt (Fintype.card H : ℝ) : ℂ)⁻¹‖ ^ 2)]
    apply Finset.sum_congr rfl
    intro g _
    by_cases hg : c⁻¹ * g ∈ H <;> simp [leftCosetState, hg]
  rw [hsum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, norm_inv,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), inv_pow,
    Real.sq_sqrt hH.le, mul_inv_cancel₀ hH.ne']

/-- The uniform left coset amplitudes form a unit vector in the group Hilbert space. -/
theorem norm_leftCosetState (H : Subgroup G) [Fintype H] (c : G) :
    ‖WithLp.toLp 2 (leftCosetState H c)‖ = 1 := by
  rw [PiLp.norm_eq_of_L2]
  change Real.sqrt (∑ g : G, ‖leftCosetState H c g‖ ^ 2) = 1
  rw [leftCosetState_normalized, Real.sqrt_one]

/-- A matrix Fourier coefficient in the convention using `ρ g`, with scale
`√(dim(ρ) / |G|)`. Irreducibility is unnecessary for this individual coefficient. -/
noncomputable def matrixFourierBlock (ρ : G →* Matrix ι ι ℂ) (ψ : G → ℂ) :
    Matrix ι ι ℂ :=
  Real.sqrt ((Fintype.card ι : ℝ) / Fintype.card G) • ∑ g : G, ψ g • ρ g

/-- The Fourier coefficient of the normalized left coset is
`√(dim(ρ) |H| / |G|) • (ρ c * P_H)`. -/
theorem matrixFourierBlock_leftCosetState (ρ : G →* Matrix ι ι ℂ)
    (H : Subgroup G) [Fintype H] (c : G) :
    matrixFourierBlock ρ (leftCosetState H c) =
      Real.sqrt ((Fintype.card ι : ℝ) * Fintype.card H / Fintype.card G) •
        (ρ c * subgroupAverage ρ H) := by
  classical
  have hH : (0 : ℝ) < Fintype.card H := Nat.cast_pos.mpr Fintype.card_pos
  have hS : Real.sqrt (Fintype.card H : ℝ) ≠ 0 := (Real.sqrt_pos.2 hH).ne'
  rw [matrixFourierBlock]
  have hsum :
      (∑ g : G, leftCosetState H c g • ρ g) =
        (Real.sqrt (Fintype.card H : ℝ) : ℂ)⁻¹ • ∑ h : H, ρ (c * (h : G)) := by
    rw [Finset.smul_sum, ← sum_leftCoset H c
      (fun g => (Real.sqrt (Fintype.card H : ℝ) : ℂ)⁻¹ • ρ g)]
    apply Finset.sum_congr rfl
    intro g _
    by_cases hg : c⁻¹ * g ∈ H <;> simp [leftCosetState, hg]
  rw [hsum, subgroupAverage, Matrix.mul_smul, Matrix.mul_sum]
  simp only [← map_mul, ← Complex.coe_smul, smul_smul, ← Complex.ofReal_inv,
    ← Complex.ofReal_natCast, ← Complex.ofReal_mul]
  have hscale :
      Real.sqrt ((Fintype.card ι : ℝ) / Fintype.card G) * (Real.sqrt (Fintype.card H : ℝ))⁻¹ =
        Real.sqrt ((Fintype.card ι : ℝ) * Fintype.card H / Fintype.card G) *
          (Fintype.card H : ℝ)⁻¹ := by
    rw [mul_div_right_comm, Real.sqrt_mul (by positivity : 0 ≤ (Fintype.card ι : ℝ) / _)]
    have hsquare : (Fintype.card H : ℝ) = (Real.sqrt (Fintype.card H : ℝ)) ^ 2 :=
      (Real.sq_sqrt hH.le).symm
    conv_rhs => arg 2; rw [hsquare, ← inv_pow]
    field_simp [hS]
  rw [hscale]

/-- The unconditioned Born mass of a strong outcome in a matrix Fourier block. -/
noncomputable def strongWeight (A : Matrix ι ι ℂ) (i j : ι) : ℝ := ‖A i j‖ ^ 2

/-- The Born mass of a weak label, summed over both matrix indices. -/
noncomputable def weakWeight (A : Matrix ι ι ℂ) : ℝ := ∑ i, ∑ j, strongWeight A i j

/-- Summing the strong masses gives the squared Frobenius norm of the block. -/
theorem weakWeight_eq_frobenius_sq (A : Matrix ι ι ℂ) : weakWeight A = ‖A‖ ^ 2 := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]
  simp only [weakWeight, strongWeight, Real.rpow_two]

omit [DecidableEq ι] in
/-- Weak mass is the real trace of the Gram matrix of the block. -/
theorem weakWeight_eq_trace (A : Matrix ι ι ℂ) :
    weakWeight A = (Aᴴ * A).trace.re := by
  unfold weakWeight strongWeight
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.re_sum, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  exact Finset.sum_comm

/-- Independent orthonormal changes of row and column coordinates preserve weak mass. -/
theorem weakWeight_unitary_coordinates (A U V : Matrix ι ι ℂ)
    (hU : U ∈ Matrix.unitaryGroup ι ℂ) (hV : V ∈ Matrix.unitaryGroup ι ℂ) :
    weakWeight (Uᴴ * A * V) = weakWeight A := by
  have hu : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hU
  have hv : V * Vᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hV
  simp only [weakWeight_eq_trace, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have hgram : (Vᴴ * (Aᴴ * U)) * (Uᴴ * A * V) = Vᴴ * (Aᴴ * A * V) := by
    simp only [mul_assoc]
    rw [← mul_assoc U Uᴴ, hu, one_mul]
  rw [hgram, Matrix.trace_mul_comm Vᴴ, mul_assoc, hv, mul_one]

/-- In a unitary Fourier transform, the weak label probability of this block is
`dim(ρ) |H| rank(P_H) / |G|`, independent of the coset representative. -/
theorem weakWeight_leftCosetState (ρ : G →* Matrix ι ι ℂ)
    (hρ : ∀ g, ρ g ∈ Matrix.unitaryGroup ι ℂ) (H : Subgroup G) [Fintype H] (c : G) :
    weakWeight (matrixFourierBlock ρ (leftCosetState H c)) =
      (Fintype.card ι : ℝ) * Fintype.card H / Fintype.card G * (subgroupAverage ρ H).rank := by
  rw [matrixFourierBlock_leftCosetState, weakWeight_eq_frobenius_sq, norm_smul,
    Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (by positivity)]
  congr 1
  rw [← weakWeight_eq_frobenius_sq, weakWeight_eq_trace, Matrix.conjTranspose_mul,
    subgroupAverage_selfAdjoint ρ hρ]
  have hu : (ρ c)ᴴ * ρ c = 1 := Matrix.mem_unitaryGroup_iff'.mp (hρ c)
  rw [mul_assoc, ← mul_assoc (ρ c)ᴴ, hu, one_mul, subgroupAverage_idempotent,
    trace_subgroupAverage, Complex.natCast_re]

/-- Conjugate subgroups give identical weak label masses for arbitrary left coset representatives. -/
theorem weakWeight_conjugate_subgroup (ρ : G →* Matrix ι ι ℂ)
    (hρ : ∀ g, ρ g ∈ Matrix.unitaryGroup ι ℂ) (H : Subgroup G) [Fintype H]
    (x c c' : G) [Fintype (H.map (MulAut.conj x).toMonoidHom)] :
    weakWeight (matrixFourierBlock ρ (leftCosetState (H.map (MulAut.conj x).toMonoidHom) c')) =
      weakWeight (matrixFourierBlock ρ (leftCosetState H c)) := by
  let K := H.map (MulAut.conj x).toMonoidHom
  let e := H.equivMapOfInjective (MulAut.conj x).toMonoidHom (MulAut.conj x).injective
  have hrank : (subgroupAverage ρ K).rank = (subgroupAverage ρ H).rank := by
    have hi : ρ x⁻¹ * ρ x = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
    have ht : (subgroupAverage ρ K).trace = (subgroupAverage ρ H).trace := by
      change (subgroupAverage ρ (H.map (MulAut.conj x).toMonoidHom)).trace = _
      rw [subgroupAverage_conj,
        Matrix.trace_mul_comm _ (ρ x⁻¹), ← mul_assoc, hi, one_mul]
    rw [trace_subgroupAverage, trace_subgroupAverage] at ht
    exact_mod_cast ht
  rw [weakWeight_leftCosetState ρ hρ, weakWeight_leftCosetState ρ hρ,
    ← Fintype.card_congr e.toEquiv, hrank]

/-- The strong joint mass in chosen orthonormal coordinates is the squared modulus of
the corresponding transformed projector entry, times the Fourier normalization factor. -/
theorem strongWeight_leftCosetState_coordinates (ρ : G →* Matrix ι ι ℂ)
    (H : Subgroup G) [Fintype H] (c : G) (U V : Matrix ι ι ℂ) (i j : ι) :
    strongWeight (Uᴴ * matrixFourierBlock ρ (leftCosetState H c) * V) i j =
      (Fintype.card ι : ℝ) * Fintype.card H / Fintype.card G *
        ‖(Uᴴ * (ρ c * subgroupAverage ρ H) * V) i j‖ ^ 2 := by
  rw [matrixFourierBlock_leftCosetState, Matrix.mul_smul, Matrix.smul_mul]
  simp only [strongWeight, Matrix.smul_apply, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (by positivity : 0 ≤
      (Fintype.card ι : ℝ) * Fintype.card H / Fintype.card G)]

end Qatlib.Concepts.HspRecovery.CosetProjector
