/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabLimit07.MainResults.UniformEvolution

@[expose] public section

/-!
# Search with an arbitrary time-dependent Hadamard-diagonal driver

The only contribution to the loss of initial overlap comes from the marked
projector. We derive Eq. (30) of [IoannouMosca2008] directly in computational
coordinates. Neither derivatives of the driver nor an externally supplied
normalization or overlap estimate are needed. The driver can even depend on
the marked string.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabLimit07.MainResults

open Matrix
open Qatlib.Foundations.PureStateMath

variable {n : ℕ}

private theorem uniform_norm (n : ℕ) : nrmSq (initialUniform n) = 1 :=
  normalized_uniform (by positivity)

private theorem inner_ket_eval (w : Reg n) (v : QState (Reg n)) :
    QInner (Ket w) v = v w := by
  rw [QInner, inner_apply, Finset.sum_eq_single w]
  · simp
  · intro x _ hx
    simp [Ket, hx]
  · simp

/-- The overlap in Eq. (29) uses the uniform state and the marked ket. -/
theorem uniform_ket_overlap (w : Reg n) :
    QInner (initialUniform n) (Ket w) = ((Real.sqrt ((2 : ℝ) ^ n) : ℂ))⁻¹ := by
  rw [inner_conj_symm, inner_ket_eval]
  simp [initialUniform, Uniform, RCLike.star_def]

/-- Every Hadamard-diagonal driver has the uniform state as an eigenvector. -/
theorem hadamardDiagonal_uniform (f : Reg n → ℝ) :
    hadamardDiagonal f *ᵥ initialUniform n = (f (ZeroStr n) : ℂ) • initialUniform n := by
  simpa only [initialUniform, applyGate_hadamardN_ket_zero] using
    hadamardDiagonal_eigenvector f (ZeroStr n)

/-- The final Hamiltonian removes the component of the input at the marked ket. -/
theorem finalProjector_mulVec (e : ℝ) (w : Reg n) (v : QState (Reg n)) :
    finalProjector e w *ᵥ v = (e : ℂ) • (v - v w • Ket w) := by
  unfold finalProjector
  rw [smul_mulVec, sub_mulVec, one_mulVec]
  congr 2
  ext x
  by_cases hx : x = w
  · subst x
    simp [mulVec, dotProduct, Ket]
  · simp [mulVec, dotProduct, Ket, hx]

private theorem projector_hermitian (e : ℝ) (w : Reg n) :
    (finalProjector e w).IsHermitian := by
  show (finalProjector e w)ᴴ = _
  ext x y
  simp [conjTranspose_apply, finalProjector_apply, eq_comm, and_comm, RCLike.star_def]

private theorem driver_overlap {D : Matrix (Reg n) (Reg n) ℂ} {d : ℝ}
    (hD : D.IsHermitian)
    (hu : D *ᵥ initialUniform n = (d : ℂ) • initialUniform n)
    (e : ℝ) (w : Reg n) (v : QState (Reg n)) :
    QInner (initialUniform n) ((D + finalProjector e w) *ᵥ v) =
      ((d + e : ℝ) : ℂ) * QInner (initialUniform n) v -
        (e : ℂ) * (v w * QInner (initialUniform n) (Ket w)) := by
  have h := inner_mulVec_left_rect D (initialUniform n) v
  rw [hD.eq, hu] at h
  change QInner ((d : ℂ) • initialUniform n) v = QInner (initialUniform n) (D *ᵥ v) at h
  rw [add_mulVec, inner_add_right, ← h, inner_smul_left, finalProjector_mulVec,
    inner_smul_right, inner_sub_right, inner_smul_right, RCLike.star_def, Complex.conj_ofReal]
  push_cast
  ring

private theorem hasDerivAt_overlap {H : ℝ → Matrix (Reg n) (Reg n) ℂ}
    {ψ : ℝ → QState (Reg n)} {T t : ℝ} (h : SchrodingerIVP H ψ T)
    (ht : t ∈ Set.Icc 0 T) (u : QState (Reg n)) :
    HasDerivAt (fun s => QInner u (ψ s)) (-Complex.I * QInner u (H t *ᵥ ψ t)) t := by
  have hd := HasDerivAt.sum (u := Finset.univ)
    (fun x _ => (h t ht x).const_mul (star (u x)))
  have hsum : (∑ x, fun s => star (u x) * ψ s x) = (fun s => QInner u (ψ s)) := by
    funext s
    simp only [QInner, Qatlib.Foundations.PureStateMath.Inner, dotProduct, Pi.star_apply,
      Finset.sum_apply]
  rw [hsum] at hd
  convert hd using 1
  simp only [QInner, Qatlib.Foundations.PureStateMath.Inner, dotProduct, Pi.star_apply,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

private theorem overlap_le_one {x y : QState (Reg n)}
    (hx : nrmSq x = 1) (hy : nrmSq y = 1) : ‖QInner x y‖ ≤ 1 := by
  simpa only [hx, hy, Real.sqrt_one, one_mul] using inner_norm_le x y

-- The driver phase cancels in the squared overlap even if its eigenvalue
-- is an arbitrary real function of time.
private theorem overlap_flow {D : ℝ → Matrix (Reg n) (Reg n) ℂ}
    {e : ℝ → ℝ} {E T t : ℝ} {w : Reg n} {ψ : ℝ → QState (Reg n)}
    (h : SchrodingerIVP (fun s => D s + finalProjector (e s) w) ψ T)
    (ht : t ∈ Set.Icc 0 T) (hD : (D t).IsHermitian)
    (hu : ∃ d : ℝ, D t *ᵥ initialUniform n = (d : ℂ) • initialUniform n)
    (he : |e t| ≤ E) (hn : Normalized (ψ t)) :
    |deriv (fun s => ‖QInner (initialUniform n) (ψ s)‖ ^ 2) t| ≤
      2 * E / Real.sqrt ((2 : ℝ) ^ n) := by
  obtain ⟨d, hd⟩ := hu
  have hdv := (hasDerivAt_overlap h ht (initialUniform n)).norm_sq
  rw [driver_overlap hD hd (e t) w (ψ t), inner_val] at hdv
  have hβ := overlap_le_one (uniform_norm n) (show nrmSq (ψ t) = 1 from hn)
  have hw : ‖ψ t w‖ ≤ 1 := by
    rw [← inner_ket_eval w (ψ t)]
    exact overlap_le_one (normalized_ket w) hn
  rw [hdv.deriv, abs_mul, abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left he (by norm_num))
    (Complex.abs_im_le_norm _) (abs_nonneg _) (by linarith [abs_nonneg (e t)])).trans ?_
  have hE : 0 ≤ E := (abs_nonneg _).trans he
  rw [norm_mul, norm_star, norm_mul, uniform_ket_overlap, norm_inv, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left
    ((mul_le_of_le_one_left (by positivity) hβ).trans
      (mul_le_of_le_one_left (by positivity) hw)) (by positivity)

/-- For any Hermitian driver that keeps the uniform state as an instantaneous
eigenvector, a marked oracle of strength at most `E` gives this pointwise upper
bound on success. The time dependence and size of the driver are unrestricted. -/
theorem search_success_of_uniform_eigenvector
    (D : ℝ → Matrix (Reg n) (Reg n) ℂ) (e : ℝ → ℝ) (w : Reg n)
    (ψ : ℝ → QState (Reg n)) {E T : ℝ} (hT : 0 ≤ T)
    (hD : ∀ t ∈ Set.Icc 0 T, (D t).IsHermitian)
    (hu : ∀ t ∈ Set.Icc 0 T, ∃ d : ℝ, D t *ᵥ initialUniform n = (d : ℂ) • initialUniform n)
    (he : ∀ t ∈ Set.Icc 0 T, |e t| ≤ E)
    (h₀ : InitialUniform ψ)
    (h : SchrodingerIVP (fun t => D t + finalProjector (e t) w) ψ T) :
    BornProb (ψ T) w ≤ (2 * E * T + 1) / Real.sqrt ((2 : ℝ) ^ n) := by
  have hn := h.normalized_of_hermitian
    (fun t ht => (hD t ht).add (projector_hermitian (e t) w))
    (by rw [show ψ 0 = _ from h₀]; exact uniform_norm n)
  have stay := abs_sub_le_of_deriv_bound
    (p := fun t => ‖QInner (initialUniform n) (ψ t)‖ ^ 2) hT
    (fun _ ht => (hasDerivAt_overlap h ht (initialUniform n)).norm_sq.differentiableAt)
    (fun t ht => overlap_flow h ht (hD t ht) (hu t ht) (he t ht) (hn t ht))
  rw [show ψ 0 = _ from h₀, inner_self_nrmSq, uniform_norm, Complex.ofReal_one, norm_one,
    one_pow, div_mul_eq_mul_div] at stay
  have pair := eq29_twoState (initialUniform n) (Ket w) (ψ T)
    (uniform_norm n) (normalized_ket w)
    (show nrmSq (ψ T) = 1 from hn T ⟨hT, le_rfl⟩).le
  rw [inner_ket_eval, uniform_ket_overlap, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _)] at pair
  rw [BornProb, add_div, one_div]
  linarith only [pair, (abs_le.mp stay).1]

/-- Eq. (30) for the interpolation in Eq. (23) in computational coordinates.
The state starts uniformly and solves the actual equation only on `[0,T]`. -/
theorem interpolated_search_success (F : Reg n → ℝ) (E : ℝ) (w : Reg n)
    (s : ℝ → ℝ) (ψ : ℝ → QState (Reg n)) {T : ℝ} (hT : 0 ≤ T) (hE : 0 ≤ E)
    (hs : Set.MapsTo s (Set.Icc 0 T) (Set.Icc 0 1)) (h₀ : InitialUniform ψ)
    (h : SchrodingerIVP (fun t => genHamiltonian (s t) (hadamardDiagonal F)
      (finalProjector E w)) ψ T) :
    BornProb (ψ T) w ≤ (2 * E * T + 1) / Real.sqrt ((2 : ℝ) ^ n) := by
  refine search_success_of_uniform_eigenvector
    (fun t => (1 - s t) • hadamardDiagonal F) (fun t => s t * E) w ψ hT
    (fun t _ => (hadamardDiagonal_isHermitian F).smul
      (show IsSelfAdjoint (1 - s t) by simp [IsSelfAdjoint])) ?_ ?_ h₀ ?_
  · intro t ht
    refine ⟨(1 - s t) * F (ZeroStr n), ?_⟩
    rw [smul_mulVec, hadamardDiagonal_uniform, Complex.ofReal_mul,
      ← Complex.coe_smul, smul_smul]
  · intro t ht
    rw [abs_of_nonneg (mul_nonneg (hs ht).1 hE)]
    exact mul_le_of_le_one_left hE (hs ht).2
  · simpa only [genHamiltonian, finalProjector, Complex.ofReal_mul, mul_smul,
      Complex.coe_smul] using h

end Qatlib.Papers.AdiabLimit07.MainResults
