/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Star
import Qatlib.Concepts.Dynamics.Evolution.TimeEvolution.TimeOrderedEvolution
public import Qatlib.Papers.AdiabLimit07.MainResults.SearchComparison

@[expose] public section

/-!
# Energy scaling in the adiabatic search bound

Equation (30) of [IoannouMosca2008] retains the oracle energy `E₁`. A family
with growing energy illustrates why this matters. The interpolation uses a
smooth polynomial schedule that spends most of the interval close to its
midpoint. The reference evolution holds the midpoint fixed and therefore
performs the exact uniform-driver search in one unit of time after scaling.

The proof constructs a solution of the time-dependent equation and bounds its
overlap with the reference trajectory. No adiabatic approximation or success
assumption is needed.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabLimit07.MainResults

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.TimeEvolution.TimeOrderedEvolution
open scoped ContDiff

variable {n : ℕ}

open scoped Matrix.Norms.L2Operator in
private theorem solve (H : ℝ → Matrix (Reg n) (Reg n) ℂ) (hH : Continuous H) :
    ∃ ψ, InitialUniform ψ ∧ SchrodingerIVP H ψ 1 := by
  let A := fun t => Complex.I • H t
  let S := orderedEvolution A 0
  have hA : Continuous A := hH.const_smul Complex.I
  refine ⟨fun t => S t *ᵥ initialUniform n, ?_, ?_⟩
  · simp [InitialUniform, S]
  · intro t _ i
    have hd : HasDerivAt S (-(A t * S t)) t := orderedEvolution_hasDerivAt A hA 0 t
    have hv : HasDerivAt (fun u => (S u *ᵥ initialUniform n) i)
        (((-(A t * S t)) *ᵥ initialUniform n) i) t := by
      exact HasDerivAt.fun_sum (u := Finset.univ) fun j _ =>
        (hasDerivAt_pi.mp (hasDerivAt_pi.mp hd i) j).mul_const (initialUniform n j)
    rw [neg_mulVec, ← mulVec_mulVec, show A t = Complex.I • H t from rfl, smul_mulVec,
      Pi.neg_apply, Pi.smul_apply, smul_eq_mul, ← neg_mul] at hv
    exact hv

private theorem uniform_hermitian (n : ℕ) : (uniformSearchDriver n).IsHermitian :=
  hadamardDiagonal_isHermitian _

private theorem marked_hermitian (w : Reg n) : (finalProjector 1 w).IsHermitian := by
  show (finalProjector 1 w)ᴴ = _
  ext x y
  simp [conjTranspose_apply, finalProjector_apply, eq_comm, and_comm, RCLike.star_def]

private theorem normalized {G : ℝ → Matrix (Reg n) (Reg n) ℂ}
    {ψ : ℝ → QState (Reg n)} (h : SchrodingerIVP G ψ 1) (h₀ : InitialUniform ψ)
    (hG : ∀ t, (G t).IsHermitian) : ∀ t ∈ Set.Icc 0 1, nrmSq (ψ t) = 1 :=
  h.normalized_of_hermitian (fun t _ => hG t)
    (by rw [show ψ 0 = _ from h₀]; exact normalized_uniform (by positivity))

-- Only the difference between the two generators survives differentiation.
private theorem overlap_derivative {G H : ℝ → Matrix (Reg n) (Reg n) ℂ}
    {χ ψ : ℝ → QState (Reg n)} (hχ : SchrodingerIVP G χ 1)
    (hψ : SchrodingerIVP H ψ 1) {t : ℝ} (ht : t ∈ Set.Icc 0 1)
    (hG : (G t).IsHermitian) :
    HasDerivAt (fun s => QInner (χ s) (ψ s))
      (Complex.I * QInner (χ t) ((G t - H t) *ᵥ ψ t)) t := by
  have hd : HasDerivAt (fun s => QInner (χ s) (ψ s))
      (QInner ((-Complex.I) • (G t *ᵥ χ t)) (ψ t) +
        QInner (χ t) ((-Complex.I) • (H t *ᵥ ψ t))) t := by
    simpa only [QInner, Qatlib.Foundations.PureStateMath.Inner, dotProduct, Pi.star_apply,
      Pi.smul_apply, smul_eq_mul, Pi.mul_apply, Finset.sum_add_distrib] using!
      (HasDerivAt.fun_sum (u := Finset.univ) fun j _ =>
        (hχ t ht j).star.mul (hψ t ht j))
  have h := inner_mulVec_left_rect (G t) (χ t) (ψ t)
  rw [hG.eq] at h
  change QInner (G t *ᵥ χ t) (ψ t) = QInner (χ t) (G t *ᵥ ψ t) at h
  rw [inner_smul_left, h, inner_smul_right, star_neg, RCLike.star_def, Complex.conj_I,
    neg_neg] at hd
  rw [sub_mulVec, inner_sub_right, mul_sub, sub_eq_add_neg, ← neg_mul]
  exact hd

private theorem ket_eval (w : Reg n) (z : QState (Reg n)) : QInner (Ket w) z = z w := by
  rw [QInner, inner_apply, Finset.sum_eq_single w]
  · simp
  · intro x _ hx
    simp [ket_ne hx]
  · simp

private theorem overlap_difference (w : Reg n) {v z : QState (Reg n)}
    (hv : nrmSq v = 1) (hz : nrmSq z = 1) :
    ‖QInner v ((uniformSearchDriver n - finalProjector 1 w) *ᵥ z)‖ ≤ 2 := by
  have inner (b : QState (Reg n)) (hb : nrmSq b = 1) :
      ‖QInner b z * QInner v b‖ ≤ 1 := by
    rw [norm_mul]
    have h₁ := inner_norm_le b z
    have h₂ := inner_norm_le v b
    simp only [hv, hz, hb, Real.sqrt_one, one_mul] at h₁ h₂
    exact (mul_le_of_le_one_right (norm_nonneg _) h₂).trans h₁
  have hw := ket_eval w z
  rw [sub_mulVec, uniformSearchDriver_mulVec, finalProjector_mulVec, Complex.ofReal_one,
    one_smul, sub_sub_sub_cancel_left, inner_sub_right, inner_smul_right, inner_smul_right, ← hw]
  exact (norm_sub_le _ _).trans ((add_le_add (inner (Ket w) (normalized_ket w))
    (inner (initialUniform n) (normalized_uniform (by positivity)))).trans_eq (by norm_num))

/-- A smooth interpolation schedule on `[0,1]`. Larger positive exponents
confine the changes away from `1/2` to shorter windows near the endpoints. -/
def midpointSchedule (m : ℕ) (t : ℝ) : ℝ := (1 - (1 - t) ^ m + t ^ m) / 2

/-- For every positive exponent this schedule meets the endpoint, monotonicity,
range and smoothness conditions of Eq. (13). -/
theorem midpointSchedule_spec (m : ℕ) (hm : 0 < m) :
    midpointSchedule m 0 = 0 ∧ midpointSchedule m 1 = 1 ∧
    MonotoneOn (midpointSchedule m) (Set.Icc 0 1) ∧
    Set.MapsTo (midpointSchedule m) (Set.Icc 0 1) (Set.Icc 0 1) ∧
    ContDiff ℝ ∞ (midpointSchedule m) := by
  have h₀ : midpointSchedule m 0 = 0 := by simp [midpointSchedule, zero_pow hm.ne']
  have h₁ : midpointSchedule m 1 = 1 := by norm_num [midpointSchedule, zero_pow hm.ne']
  have hmono : MonotoneOn (midpointSchedule m) (Set.Icc 0 1) := by
    intro x hx y hy hxy
    exact div_le_div_of_nonneg_right
      (add_le_add (sub_le_sub_left (pow_le_pow_left₀ (sub_nonneg.mpr hy.2)
        (sub_le_sub_left hxy 1) m) 1) (pow_le_pow_left₀ hx.1 hxy m)) (by norm_num)
  refine ⟨h₀, h₁, hmono, ?_, ?_⟩
  · intro x hx
    exact ⟨h₀.ge.trans (hmono ⟨le_rfl, zero_le_one⟩ hx hx.1),
      (hmono hx ⟨zero_le_one, le_rfl⟩ hx.2).trans h₁.le⟩
  · unfold midpointSchedule
    fun_prop

private def reference (w : Reg n) :=
  uniformSearchTime n • (uniformSearchDriver n + finalProjector 1 w)

private theorem reference_hermitian (w : Reg n) : (reference w).IsHermitian :=
  ((uniform_hermitian n).add (marked_hermitian w)).smul
    (show IsSelfAdjoint (uniformSearchTime n) by simp [IsSelfAdjoint])

private theorem reference_run (w : Reg n) :
    ∃ χ, InitialUniform χ ∧ SchrodingerIVP (fun _ => reference w) χ 1 ∧
      BornProb (χ 1) w = 1 := by
  obtain ⟨φ, h₀, h, hhit⟩ := uniform_driver_perfect_search w
  let R := uniformSearchTime n
  have hR : 0 ≤ R := by unfold R uniformSearchTime; positivity
  refine ⟨fun t => φ (R * t), ?_, ?_, ?_⟩
  · simpa only [InitialUniform, mul_zero] using h₀
  · intro t ht i
    have hRt : R * t ∈ Set.Icc (0 : ℝ) R :=
      ⟨mul_nonneg hR ht.1, mul_le_of_le_one_right hR ht.2⟩
    have ht' : HasDerivAt (fun t => R * t) R t := by
      simpa using (hasDerivAt_id t).const_mul R
    have hd := (h (R * t) hRt i).scomp t ht'
    rw [reference, smul_mulVec, ← Complex.coe_smul, Pi.smul_apply, smul_eq_mul, mul_left_comm]
    simpa only [Function.comp_def, ← Complex.coe_smul, smul_eq_mul, R] using hd
  · simpa only [mul_one] using hhit

private def ramp (w : Reg n) (m : ℕ) (t : ℝ) :=
  let E := 2 * uniformSearchTime n
  genHamiltonian (midpointSchedule m t) (E • uniformSearchDriver n) (E • finalProjector 1 w)

private theorem search_hermitian (w : Reg n) (E s : ℝ) :
    (genHamiltonian s (E • uniformSearchDriver n) (E • finalProjector 1 w)).IsHermitian := by
  have hE : IsSelfAdjoint E := by simp [IsSelfAdjoint]
  exact (((uniform_hermitian n).smul hE).smul
    (show IsSelfAdjoint (1 - s) by simp [IsSelfAdjoint])).add
    (((marked_hermitian w).smul hE).smul (show IsSelfAdjoint s by simp [IsSelfAdjoint]))

/-- A continuous schedule determines a uniform-start search trajectory on
the unit interval. The ordered propagator supplies the solution and the
Hermitian equation preserves its norm. -/
theorem search_interpolation_solution (w : Reg n) (E : ℝ) (s : ℝ → ℝ) (hs : Continuous s) :
    ∃ ψ, InitialUniform ψ ∧
      SchrodingerIVP (fun t => genHamiltonian (s t)
        (E • uniformSearchDriver n) (E • finalProjector 1 w)) ψ 1 ∧
      ∀ t ∈ Set.Icc 0 1, Normalized (ψ t) := by
  let H := fun t => genHamiltonian (s t) (E • uniformSearchDriver n) (E • finalProjector 1 w)
  have hc : Continuous H := by unfold H genHamiltonian; fun_prop
  obtain ⟨ψ, h₀, hψ⟩ := solve H hc
  exact ⟨ψ, h₀, hψ, normalized hψ h₀ (fun t => search_hermitian w E (s t))⟩

private theorem difference (w : Reg n) (m : ℕ) (t : ℝ) :
    reference w - ramp w m t =
      (uniformSearchTime n * (t ^ m - (1 - t) ^ m)) •
        (uniformSearchDriver n - finalProjector 1 w) := by
  unfold reference ramp genHamiltonian midpointSchedule
  simp only [smul_add, smul_sub, smul_smul]
  module

private theorem overlap_rate (w : Reg n) (m : ℕ) {χ ψ : ℝ → QState (Reg n)}
    (hχ : SchrodingerIVP (fun _ => reference w) χ 1)
    (hψ : SchrodingerIVP (ramp w m) ψ 1)
    {t : ℝ} (ht : t ∈ Set.Icc 0 1) (hnχ : nrmSq (χ t) = 1) (hnψ : nrmSq (ψ t) = 1) :
    ∃ d, HasDerivAt (fun s => (QInner (χ s) (ψ s)).re) d t ∧
      -(2 * uniformSearchTime n * (t ^ m + (1 - t) ^ m)) ≤ d := by
  let k := uniformSearchTime n * (t ^ m - (1 - t) ^ m)
  let z := QInner (χ t) ((uniformSearchDriver n - finalProjector 1 w) *ᵥ ψ t)
  have hd := overlap_derivative hχ hψ ht (reference_hermitian w)
  rw [difference, smul_mulVec, ← Complex.coe_smul, inner_smul_right] at hd
  refine ⟨(Complex.I * ((k : ℂ) * z)).re, ?_, ?_⟩
  · simpa only [_root_.zero_apply, zero_add] using!
      (hasDerivAt_const t Complex.reCLM).clm_apply hd
  · apply neg_le.mp
    apply le_trans (neg_le_abs _)
    refine (Complex.abs_re_le_norm _).trans ?_
    have hr : 0 ≤ uniformSearchTime n := by unfold uniformSearchTime; positivity
    have hdiff : |t ^ m - (1 - t) ^ m| ≤ t ^ m + (1 - t) ^ m := by
      have h := abs_sub (t ^ m) ((1 - t) ^ m)
      rwa [abs_of_nonneg (pow_nonneg ht.1 m),
        abs_of_nonneg (pow_nonneg (sub_nonneg.mpr ht.2) m)] at h
    rw [norm_mul, Complex.norm_I, one_mul, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, show |k| = _ from abs_mul (uniformSearchTime n) _, abs_of_nonneg hr]
    refine (mul_le_mul (mul_le_mul_of_nonneg_left hdiff hr)
      (overlap_difference w hnχ hnψ) (norm_nonneg _) ?_).trans_eq (by ring)
    exact mul_nonneg hr ((abs_nonneg _).trans hdiff)

-- The integral of the rate bound is 4R/(m+1), where R is the runtime of
-- the unscaled continuous-time search. Compare with its explicit primitive.
private theorem overlap_at_one (w : Reg n) (m : ℕ) {ε : ℝ}
    (hm : 16 * uniformSearchTime n ≤ ε * (m + 1))
    {χ ψ : ℝ → QState (Reg n)} (hχ₀ : InitialUniform χ) (hψ₀ : InitialUniform ψ)
    (hχ : SchrodingerIVP (fun _ => reference w) χ 1)
    (hψ : SchrodingerIVP (ramp w m) ψ 1) :
    1 - ε / 4 ≤ ‖QInner (χ 1) (ψ 1)‖ := by
  let R := uniformSearchTime n
  let F := fun t : ℝ => (2 * R / (m + 1)) * (t ^ (m + 1) - (1 - t) ^ (m + 1))
  let g := fun t => (QInner (χ t) (ψ t)).re + F t
  have hF (t : ℝ) : HasDerivAt F (2 * R * (t ^ m + (1 - t) ^ m)) t := by
    have hd := (((hasDerivAt_id' t).pow (m + 1)).sub
      (((hasDerivAt_id' t).const_sub 1).pow (m + 1))).const_mul (2 * R / (m + 1 : ℝ))
    convert hd using 1
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    field_simp
    ring
  have hder (t : ℝ) (ht : t ∈ Set.Icc 0 1) : ∃ d, HasDerivAt g d t ∧ 0 ≤ d := by
    obtain ⟨d, hd, hb⟩ := overlap_rate w m hχ hψ ht
      (normalized hχ hχ₀ (fun _ => reference_hermitian w) t ht)
      (normalized hψ hψ₀ (fun u => search_hermitian w _ (midpointSchedule m u)) t ht)
    exact ⟨_, hd.add (hF t), neg_le_iff_add_nonneg.mp hb⟩
  have hg : MonotoneOn g (Set.Icc 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact fun t ht => (hder t ht).choose_spec.1.continuousAt.continuousWithinAt
    · exact fun t ht =>
        (hder t (interior_subset ht)).choose_spec.1.differentiableAt.differentiableWithinAt
    · intro t ht
      obtain ⟨d, hd, hb⟩ := hder t (interior_subset ht)
      exact hd.deriv.symm ▸ hb
  have h := hg (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
    zero_le_one
  have hnorm : nrmSq (initialUniform n) = 1 := normalized_uniform (by positivity)
  simp only [g, F, show χ 0 = initialUniform n from hχ₀,
    show ψ 0 = initialUniform n from hψ₀, inner_self_nrmSq, hnorm, Complex.ofReal_one,
    Complex.one_re, zero_pow (Nat.succ_ne_zero m), one_pow, sub_zero, sub_self] at h
  have hbudget : 2 * R / (m + 1) ≤ ε / 8 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [show 16 * R ≤ ε * (m + 1) from hm]
  apply le_trans _ (Complex.re_le_norm _)
  linarith only [h, hbudget]

private theorem transfer (w : Reg n) {x y : QState (Reg n)} {ε : ℝ}
    (hx : nrmSq x = 1) (hy : nrmSq y = 1) (hhit : BornProb x w = 1)
    (hclose : 1 - ε / 4 ≤ ‖QInner x y‖) : 1 - ε ≤ BornProb y w := by
  have h := eq29_twoState (Ket w) y x (normalized_ket w) hy hx.le
  rw [ket_eval, ket_eval, inner_conj_symm y x, norm_star] at h
  unfold BornProb at hhit ⊢
  have hamp : 1 - ε / 2 ≤ ‖y w‖ := by
    linarith only [h, hhit, hclose, sq_nonneg (‖QInner x y‖ - 1)]
  linarith only [hamp, sq_nonneg (‖y w‖ - 1)]

/-- With energies scaled by `π√N`, a smooth interpolation between the two
search projectors reaches probability at least `1 - ε` on `[0,1]`. The degree
condition controls the error from the two short ramps. It can be met at
every register size for every positive tolerance. -/
theorem unit_time_search (w : Reg n) (m : ℕ) {ε : ℝ}
    (hm : 16 * uniformSearchTime n ≤ ε * (m + 1)) :
    let E := 2 * uniformSearchTime n
    ∃ ψ : ℝ → QState (Reg n), InitialUniform ψ ∧
      SchrodingerIVP (fun t => genHamiltonian (midpointSchedule m t)
        (E • uniformSearchDriver n) (E • finalProjector 1 w)) ψ 1 ∧
      1 - ε ≤ BornProb (ψ 1) w := by
  intro E
  have hcont : Continuous (midpointSchedule m) := by unfold midpointSchedule; fun_prop
  obtain ⟨ψ, hψ₀, hψ, hnψ⟩ := search_interpolation_solution w E _ hcont
  obtain ⟨χ, hχ₀, hχ, hhit⟩ := reference_run w
  have ht : (1 : ℝ) ∈ Set.Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  exact ⟨ψ, hψ₀, hψ, transfer w
    (normalized hχ hχ₀ (fun _ => reference_hermitian w) 1 ht)
    (hnψ 1 ht) hhit
    (overlap_at_one w m hm hχ₀ hψ₀ hχ hψ)⟩

end Qatlib.Papers.AdiabLimit07.MainResults
