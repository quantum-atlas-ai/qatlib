/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.LinearCombination
public import Qatlib.Papers.AdiabLimit07.MainResults.BinarySpectrum

@[expose] public section

/-!
# Linear interpolation with size-dependent energies

The abstract of [IoannouMosca2008] specifies the linear schedule `s(t) = t/T`.
We use it with a unique marked string, unit runtime, and variable energy scale
`E`. The proof starts from the actual Schrödinger equation. Two overlaps
suffice to control the loss of success, without any adiabatic approximation.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabLimit07.MainResults

open Matrix Filter
open Qatlib.Foundations.PureStateMath

variable {n : ℕ}

private def linearPath (w : Reg n) (E t : ℝ) :=
  genHamiltonian t (E • uniformSearchDriver n) (E • finalProjector 1 w)

private def overlap (n : ℕ) := (Real.sqrt ((2 : ℝ) ^ n))⁻¹

-- The two scalar equations come from the uniform and marked coordinates,
-- which are not orthogonal. Their overlap is x = 1/√N.
private def Coupled (a b : ℝ → ℂ) (x E : ℝ) : Prop :=
  ∀ t ∈ Set.Icc (0 : ℝ) 1,
    HasDerivAt a (-Complex.I * E * t * (a t - x * b t)) t ∧
    HasDerivAt b (-Complex.I * E * (1 - t) * (b t - x * a t)) t

private theorem coupled_coordinates (w : Reg n) (E : ℝ)
    {ψ : ℝ → QState (Reg n)} (h : SchrodingerIVP (linearPath w E) ψ 1) :
    Coupled (fun t => QInner (initialUniform n) (ψ t)) (fun t => ψ t w) (overlap n) E := by
  let u := initialUniform n
  have hu : QInner u u = 1 :=
    (normalized_iff_inner_self u).mp (normalized_uniform (by positivity))
  have huw : QInner u (Ket w) = (overlap n : ℂ) := by
    rw [show u = initialUniform n from rfl, uniform_ket_overlap, overlap, Complex.ofReal_inv]
  have hw : u w = (overlap n : ℂ) := by simp [u, initialUniform, Uniform, overlap]
  intro t ht
  have expanded : linearPath w E t *ᵥ ψ t =
      ((1 - t : ℝ) : ℂ) • ((E : ℂ) • (ψ t - QInner u (ψ t) • u)) +
      (t : ℂ) • ((E : ℂ) • (ψ t - ψ t w • Ket w)) := by
    simp only [linearPath, genHamiltonian, add_mulVec, smul_mulVec, uniformSearchDriver_mulVec,
      finalProjector_mulVec, Complex.ofReal_one, one_smul, Complex.coe_smul, u]
  constructor
  · have hd : HasDerivAt (fun s => QInner u (ψ s))
        (QInner u ((-Complex.I) • (linearPath w E t *ᵥ ψ t))) t :=
      HasDerivAt.fun_sum (u := Finset.univ) fun j _ => (h t ht j).const_mul (star (u j))
    apply hd.congr_deriv
    rw [expanded, inner_smul_right, inner_add_right, inner_smul_right, inner_smul_right,
      inner_sub_right, inner_smul_right, hu, inner_smul_right, inner_smul_right,
      inner_sub_right, inner_smul_right, huw]
    unfold u
    ring
  · apply (h t ht w).congr_deriv
    rw [expanded]
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hw, ket_self,
      Complex.ofReal_sub, Complex.ofReal_one]
    unfold u
    ring

private def prob (a : ℝ → ℂ) (t : ℝ) := ‖a t‖ ^ 2

private def cross (a b : ℝ → ℂ) (t : ℝ) := star (a t) * b t

private def current (a b : ℝ → ℂ) (t : ℝ) := (cross a b t).im

private def contrast (a b : ℝ → ℂ) (t : ℝ) :=
  2 * ((1 - t) * prob a t + t * prob b t) - 1

variable {a b : ℝ → ℂ} {x E t : ℝ}

private theorem rates (h : Coupled a b x E) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivAt (prob a) (-2 * E * t * x * current a b t) t ∧
    HasDerivAt (prob b) (2 * E * (1 - t) * x * current a b t) t ∧
    HasDerivAt (fun s => (cross a b s).re) (-E * (2*t-1) * current a b t) t ∧
    HasDerivAt (current a b) (E * ((2*t-1) * (cross a b t).re +
      x * ((1-t) * prob a t - t * prob b t))) t := by
  obtain ⟨ha, hb⟩ := h t ht
  have hc : HasDerivAt (cross a b)
      (Complex.I * E * (((2*t-1 : ℝ) : ℂ) * cross a b t +
        (x : ℂ) * ((((1-t) * prob a t - t * prob b t : ℝ) : ℂ)))) t := by
    apply (ha.star.mul hb).congr_deriv
    simp only [cross, prob, ← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self,
      star_mul, star_neg, star_sub, RCLike.star_def, Complex.conj_I,
      Complex.conj_ofReal, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_one,
      Complex.ofReal_ofNat]
    ring
  refine ⟨ha.norm_sq.congr_deriv ?_, hb.norm_sq.congr_deriv ?_, ?_, ?_⟩
  · simp only [Complex.inner, current, cross, RCLike.star_def, Complex.mul_re,
      Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im,
      Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re,
      Complex.sub_im]
    ring
  · simp only [Complex.inner, current, cross, RCLike.star_def, Complex.mul_re,
      Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im,
      Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re,
      Complex.sub_im, Complex.one_re, Complex.one_im]
    ring
  · have hr := (hasDerivAt_const t Complex.reCLM).clm_apply hc
    simp only [_root_.zero_apply, zero_add] at hr
    apply hr.congr_deriv
    simp [current, Complex.mul_re, Complex.mul_im]
    ring
  · have hi := (hasDerivAt_const t Complex.imCLM).clm_apply hc
    simp only [_root_.zero_apply, zero_add] at hi
    apply hi.congr_deriv
    simp [Complex.mul_im, Complex.mul_re]

-- An exact invariant of the two amplitudes. Its initial value follows from
-- the actual overlap of the marked ket and the uniform state.
private theorem conserved (h : Coupled a b x E) (ha : a 0 = 1) (hb : b 0 = x)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    prob a t + prob b t - 2*x*(cross a b t).re = 1 - x^2 := by
  let f := fun s => prob a s + prob b s - 2*x*(cross a b s).re
  have hd (s : ℝ) (hs : s ∈ Set.Icc 0 1) : HasDerivAt f 0 s := by
    obtain ⟨hp, hq, hr, _⟩ := rates h hs
    apply ((hp.add hq).sub (hr.const_mul (2*x))).congr_deriv
    ring
  have hsub := abs_sub_le_of_deriv_bound (p := f) (B := 0) ht.1
    (fun s hs => (hd s ⟨hs.1, hs.2.trans ht.2⟩).differentiableAt)
    (fun s hs => by rw [(hd s ⟨hs.1, hs.2.trans ht.2⟩).deriv, abs_zero])
  have heq : f t = f 0 := sub_eq_zero.mp (abs_nonpos_iff.mp (by simpa using hsub))
  change f t = _
  rw [heq]
  simp [f, prob, cross, ha, hb, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  ring

private theorem contrast_derivative (h : Coupled a b x E) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivAt (contrast a b) (2 * (prob b t - prob a t)) t := by
  obtain ⟨hp, hq, _⟩ := rates h ht
  have hid := hasDerivAt_id' t
  apply (((((hid.const_sub 1).mul hp).add (hid.mul hq)).const_mul 2).sub_const 1).congr_deriv
  ring

-- This is the gap divided by the energy scale. Its lower bound x is positive
-- on every finite search instance.
private def gap (x t : ℝ) := Real.sqrt (x^2 + (1 - x^2) * (2*t - 1)^2)

private theorem gap_bounds (hx : 0 < x) (hx₁ : x ≤ 1) (t : ℝ) :
    x ≤ gap x t ∧ gap x t ^ 2 = x^2 + (1 - x^2) * (2*t - 1)^2 := by
  have hs : 0 ≤ 1 - x^2 := by nlinarith
  have hl : x^2 ≤ x^2 + (1 - x^2) * (2*t - 1)^2 := le_add_of_nonneg_right (by positivity)
  exact ⟨(Real.sqrt_sq hx.le).ge.trans (Real.sqrt_le_sqrt hl),
    Real.sq_sqrt ((sq_nonneg _).trans hl)⟩

private theorem gap_derivative (hx : 0 < x) (hx₁ : x ≤ 1) (t : ℝ) :
    HasDerivAt (gap x) (2*(1-x^2)*(2*t-1) / gap x t) t := by
  obtain ⟨hl, heq⟩ := gap_bounds hx hx₁ t
  have hp := hx.trans_le hl
  have harg : 0 < x^2 + (1 - x^2) * (2*t - 1)^2 := heq ▸ sq_pos_of_pos hp
  have h := (hasDerivAt_id' t).const_mul 2
  have hd := ((((h.sub_const 1).pow 2).const_mul (1-x^2)).const_add (x^2)).sqrt harg.ne'
  apply hd.congr_deriv
  simp only [Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one, gap]
  ring

private def corrected (a b : ℝ → ℂ) (x E t : ℝ) :=
  E * contrast a b t / gap x t + 4*x * current a b t / (gap x t)^3

private theorem corrected_derivative (h : Coupled a b x E) (ha : a 0 = 1) (hb : b 0 = x)
    (hx : 0 < x) (hx₁ : x ≤ 1) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivAt (corrected a b x E)
      (-24 * x * (1-x^2) * (2*t-1) * current a b t / (gap x t)^5) t := by
  have hgap := gap_derivative hx hx₁ t
  obtain ⟨hl, heq⟩ := gap_bounds hx hx₁ t
  have hp := hx.trans_le hl
  have hj := (rates h ht).2.2.2
  let J := E * ((2*t-1) * (cross a b t).re + x * ((1-t) * prob a t - t * prob b t))
  have cancel : 2*x*J = E * ((1-x^2)*(2*t-1) * contrast a b t -
      gap x t ^ 2 * (prob b t - prob a t)) := by
    rw [heq]
    unfold J contrast
    linear_combination -(E * (2*t-1)) * conserved h ha hb ht
  have hd := (((contrast_derivative h ht).const_mul E).div hgap hp.ne').add
    ((hj.const_mul (4*x)).div (hgap.pow 3) (pow_ne_zero 3 hp.ne'))
  apply hd.congr_deriv
  simp only [Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub]
  dsimp only [J] at cancel
  field_simp
  linear_combination (2 * gap x t ^ 2) * cancel

-- The reciprocal cubed gap increases up to 1/2 and decreases afterwards.
-- Absorbing its whole variation on each half interval avoids a pointwise
-- worst-gap estimate throughout the run.
private theorem monotone_corrected (h : Coupled a b x E) (ha : a 0 = 1) (hb : b 0 = x)
    (hx : 0 < x) (hx₁ : x ≤ 1) {l u σ : ℝ} (hl : 0 ≤ l) (hu : u ≤ 1)
    (hs : ∀ t ∈ Set.Icc l u, (2*t-1) * (current a b t + σ) ≤ 0) :
    MonotoneOn (fun t => corrected a b x E t + σ * (4*x / (gap x t)^3)) (Set.Icc l u) := by
  let f := fun t => corrected a b x E t + σ * (4*x / (gap x t)^3)
  have hd (t : ℝ) (ht : t ∈ Set.Icc l u) : ∃ d, HasDerivAt f d t ∧ 0 ≤ d := by
    have ht' : t ∈ Set.Icc (0 : ℝ) 1 := ⟨hl.trans ht.1, ht.2.trans hu⟩
    have hg : 0 < gap x t := hx.trans_le (gap_bounds hx hx₁ t).1
    have hw : HasDerivAt (fun s => 4*x / (gap x s)^3)
        (-24 * x * (1-x^2) * (2*t-1) / (gap x t)^5) t := by
      apply ((hasDerivAt_const t (4*x)).div ((gap_derivative hx hx₁ t).pow 3)
        (pow_ne_zero 3 hg.ne')).congr_deriv
      simp only [Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub]
      field_simp
      ring
    refine ⟨24*x*(1-x^2) * (-((2*t-1) * (current a b t + σ))) / (gap x t)^5, ?_, ?_⟩
    · apply ((corrected_derivative h ha hb hx hx₁ ht').add (hw.const_mul σ)).congr_deriv
      ring
    · have hk : 0 ≤ 1 - x^2 := by nlinarith
      have hσ := neg_nonneg.mpr (hs t ht)
      positivity
  apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
  · exact fun t ht => (hd t ht).choose_spec.1.continuousAt.continuousWithinAt
  · exact fun t ht =>
      (hd t (interior_subset ht)).choose_spec.1.differentiableAt.differentiableWithinAt
  · intro t ht
    obtain ⟨d, hd', hb'⟩ := hd t (interior_subset ht)
    exact hd'.deriv.symm ▸ hb'

private theorem leakage (h : Coupled a b x E) (ha : a 0 = 1) (hb : b 0 = x)
    (hx : 0 < x) (hx₁ : x ≤ 1)
    (hj : ∀ t ∈ Set.Icc (0 : ℝ) 1, |current a b t| ≤ 1) :
    E * (1 - prob b 1) ≤ 4 / x^2 := by
  have hhalf : (0 : ℝ) ≤ 1/2 := by norm_num
  have hhalf' : (1 : ℝ)/2 ≤ 1 := by norm_num
  have first := monotone_corrected h ha hb hx hx₁ (σ := 1) (le_refl 0) hhalf'
    (fun t ht => mul_nonpos_of_nonpos_of_nonneg (by linarith only [ht.2])
      (by linarith only [(abs_le.mp (hj t ⟨ht.1, ht.2.trans hhalf'⟩)).1]))
    (Set.left_mem_Icc.mpr hhalf) (Set.right_mem_Icc.mpr hhalf) hhalf
  have second := monotone_corrected h ha hb hx hx₁ (σ := -1) hhalf (le_refl 1)
    (fun t ht => mul_nonpos_of_nonneg_of_nonpos (by linarith only [ht.1])
      (by linarith only [(abs_le.mp (hj t ⟨hhalf.trans ht.1, ht.2⟩)).2]))
    (Set.left_mem_Icc.mpr hhalf') (Set.right_mem_Icc.mpr hhalf') hhalf'
  have g₀ : gap x 0 = 1 := by simp [gap]
  have g₁ : gap x 1 = 1 := by norm_num [gap]
  have gm : gap x (1/2) = x := by
    unfold gap
    rw [show 2*(1/2 : ℝ)-1 = 0 by norm_num]
    simp [Real.sqrt_sq hx.le]
  have c₀ : corrected a b x E 0 = E := by
    simp [corrected, contrast, current, cross, prob, ha, hb, g₀]
    ring
  have c₁ : corrected a b x E 1 = E * (2 * prob b 1 - 1) + 4*x * current a b 1 := by
    simp [corrected, contrast, g₁]
  have mid : 4*x / x^3 = 4 / x^2 := by field_simp
  dsimp only at first second
  rw [c₀, g₀, gm, mid] at first
  rw [c₁, g₁, gm, mid] at second
  have last := mul_le_mul_of_nonneg_left
    (abs_le.mp (hj 1 ⟨zero_le_one, le_rfl⟩)).2 hx.le
  linarith only [first, second, last, hx]

private theorem coordinate_bound {ψ : QState (Reg n)} (hn : Normalized ψ) (w : Reg n) :
    |(star (QInner (initialUniform n) ψ) * ψ w).im| ≤ 1 := by
  have hu : nrmSq (initialUniform n) = 1 := normalized_uniform (by positivity)
  have hψ : nrmSq ψ = 1 := hn
  have ha := inner_norm_le (initialUniform n) ψ
  simp only [hu, hψ, Real.sqrt_one, one_mul] at ha
  have hb : ‖ψ w‖ ≤ 1 := by
    have h : BornProb ψ w ≤ 1 :=
      (Finset.single_le_sum (f := BornProb ψ) (fun z _ => bornProb_nonneg ψ z)
        (Finset.mem_univ w)).trans_eq (bornProb_sum_eq_one hn)
    unfold BornProb at h
    nlinarith only [h]
  apply (Complex.abs_im_le_norm _).trans
  rw [norm_mul, norm_star]
  exact (mul_le_of_le_one_right (norm_nonneg _) hb).trans ha

private theorem unit_leakage (w : Reg n) (E : ℝ) {ψ : ℝ → QState (Reg n)}
    (h₀ : InitialUniform ψ) (h : SchrodingerIVP (linearPath w E) ψ 1)
    (hn : ∀ t ∈ Set.Icc 0 1, Normalized (ψ t)) :
    E * (1 - BornProb (ψ 1) w) ≤ 4 * (2 : ℝ) ^ n := by
  have ha : QInner (initialUniform n) (ψ 0) = 1 := by
    rw [show ψ 0 = _ from h₀]
    exact (normalized_iff_inner_self _).mp (normalized_uniform (by positivity))
  have hb : ψ 0 w = (overlap n : ℂ) := by
    rw [show ψ 0 = _ from h₀]
    simp [initialUniform, Uniform, overlap]
  have hx : 0 < overlap n := by unfold overlap; positivity
  have hx' : overlap n ≤ 1 := by
    unfold overlap
    apply inv_le_one_of_one_le₀
    simpa using Real.sqrt_le_sqrt (one_le_pow₀ (n := n) (by norm_num : (1 : ℝ) ≤ 2))
  have b := leakage (coupled_coordinates w E h) ha hb hx hx'
    (fun t ht => coordinate_bound (hn t ht) w)
  rw [overlap, inv_pow, Real.sq_sqrt (by positivity), div_inv_eq_mul] at b
  exact b

/-- Linear interpolation from the uniform search driver to the marked
projector, with common scale `E`, has failure probability at most `4N/(ET)`.
The estimate holds for every actual solution and needs no gap assumption
or independent normalization hypothesis. -/
theorem linear_search_error (hn : 0 < n) (w : Reg n) {E T : ℝ} (hE : 0 < E)
    (hT : 0 < T) (ψ : ℝ → QState (Reg n)) (h₀ : InitialUniform ψ)
    (h : SchrodingerIVP (fun t => genHamiltonian (t / T)
      (E • uniformSearchDriver n) (E • finalProjector 1 w)) ψ T) :
    1 - BornProb (ψ T) w ≤ 4 * (2 : ℝ) ^ n / (E * T) := by
  let φ := fun t => ψ (T * t)
  have hφ₀ : InitialUniform φ := by simpa only [InitialUniform, φ, mul_zero] using h₀
  have hφ : SchrodingerIVP (linearPath w (E*T)) φ 1 := by
    intro t ht i
    have htt : T * t ∈ Set.Icc 0 T :=
      ⟨mul_nonneg hT.le ht.1, mul_le_of_le_one_right hT.le ht.2⟩
    have dt : HasDerivAt (fun s => T * s) T t := by
      simpa using (hasDerivAt_id t).const_mul T
    have hd := (h (T*t) htt i).scomp t dt
    have heq : linearPath w (E*T) t = T • genHamiltonian (T*t / T)
        (E • uniformSearchDriver n) (E • finalProjector 1 w) := by
      rw [mul_div_cancel_left₀ _ hT.ne']
      unfold linearPath genHamiltonian
      module
    rw [heq, smul_mulVec, ← Complex.coe_smul, Pi.smul_apply, smul_eq_mul, mul_left_comm]
    simpa only [Function.comp_def, ← Complex.coe_smul, smul_eq_mul, φ] using hd
  obtain ⟨a, _, ht, _, hp, _⟩ := binary_search_interpolation hn w (mul_pos hE hT)
    (s := id) (fun _ h => h) hφ₀ hφ
  have hnorm := a.normalized
  rw [hp, ht] at hnorm
  have bound := unit_leakage w (E*T) hφ₀ hφ hnorm
  rw [le_div_iff₀ (mul_pos hE hT), mul_comm]
  simpa only [φ, mul_one] using bound

/-- Even the linear schedule in the abstract of [IoannouMosca2008] permits
unit runtime and arbitrarily high success at every size if energies can
grow without restriction. There is one solution, and neither endpoint has
two eigenspaces of dimension at least two. This does not contradict the
finite inequalities, which retain the energy factors. -/
theorem linear_unit_time_search (hn : 0 < n) (w : Reg n) {ε : ℝ} (hε : 0 < ε) :
    ∃ a : Interpolation n, BinarySearchSpectrum a w (4 * (2 : ℝ) ^ n / ε) ∧
      a.T = 1 ∧ a.s = id ∧ 1 - ε ≤ a.success := by
  let E := 4 * (2 : ℝ)^n / ε
  have hE : 0 < E := by unfold E; positivity
  obtain ⟨ψ, h₀, hψ, hnψ⟩ := search_interpolation_solution w E id continuous_id
  obtain ⟨a, hspec, ht, hs, _, hp⟩ :=
    binary_search_interpolation hn w hE (s := id) (fun _ h => h) h₀ hψ
  have low := unit_leakage w E h₀ hψ hnψ
  have hscale : 4 * (2 : ℝ)^n = E * ε := (div_mul_cancel₀ _ hε.ne').symm
  have herr := le_of_mul_le_mul_left (low.trans_eq hscale) hE
  exact ⟨a, hspec, ht, hs, (by linarith only [hp, herr])⟩

-- Complete the family at zero qubits. All nontrivial conclusions below apply
-- to positive register sizes, where both binary blocks are nonempty.
private def emptyRegister : Interpolation 0 :=
  { q := 0, p := 0, F := fun _ => 0, E := fun _ => 0, Q := fun _ => 0, P := fun _ => 0,
    strictF := by intro i j h; omega
    strictE := by intro i j h; omega
    F_zero := rfl, E_zero := rfl, ground := rfl, T := 1, time := zero_le_one, s := id,
    schedule := fun _ h => h, ψ := fun _ => initialUniform 0, start := rfl,
    equation := by
      intro t _ z
      have hm : (diagonal fun _ : Reg 0 => (0 : ℂ)) = 0 := by
        ext x y
        simp [diagonal_apply]
      simpa [genHamiltonian, hadamardHamiltonian, computationalHamiltonian, hm] using
        hasDerivAt_const t (initialUniform 0 z) }

/-- Without an energy restriction, *any* sequence of marked strings admits
linear interpolations of constant duration with success tending to one.
For positive sizes both largest eigenspaces have codimension one. The actual
energy in the two finite bounds grows as `4 · 2ⁿ · (n+1)`. -/
theorem linear_counterexample_family (w : ∀ n, Reg n) :
    ∃ a : ∀ n, Interpolation n,
      (∀ n, (a n).T = 1 ∧ (a n).s = id) ∧
      Subexponential (fun n => (a n).T) ∧
      Tendsto (fun n => (a n).success) atTop (nhds 1) ∧
      ∀ n, 0 < n → BinarySearchSpectrum (a n) (w n) (4 * (2 : ℝ)^n * (n+1)) := by
  have witness (n : ℕ) : ∃ a : Interpolation n, (a.T = 1 ∧ a.s = id) ∧
      (0 < n → 1 - 1 / (n+1 : ℝ) ≤ a.success ∧
        BinarySearchSpectrum a (w n) (4 * (2 : ℝ)^n * (n+1))) := by
    cases n with
    | zero => exact ⟨emptyRegister, ⟨rfl, rfl⟩, by simp⟩
    | succ n =>
      obtain ⟨a, hspec, ht, hs, hsucc⟩ := linear_unit_time_search (Nat.succ_pos n) (w _)
        (show 0 < 1 / ((n.succ : ℝ) + 1) by positivity)
      rw [div_div_eq_mul_div, div_one] at hspec
      exact ⟨a, ⟨ht, hs⟩, fun _ => ⟨hsucc, hspec⟩⟩
  choose a ha using witness
  refine ⟨a, fun n => (ha n).1, ?_, ?_, fun n hn => ((ha n).2 hn).2⟩
  · intro r hr
    rw [show (fun n => (a n).T) = fun _ => (1 : ℝ) from funext (fun n => (ha n).1.1)]
    simpa using isLittleO_pow_pow_of_lt_left (show (0 : ℝ) ≤ 1 from zero_le_one) hr
  · have hlim : Tendsto (fun n : ℕ => 1 - 1 / ((n : ℝ)+1)) atTop (nhds (1 : ℝ)) := by
      simpa only [sub_zero] using
        (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_one_div_add_atTop_nhds_zero_nat
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with n hn
      exact ((ha n).2 hn).1
    · exact Eventually.of_forall fun n =>
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun i _ _ => bornProb_nonneg ((a n).ψ (a n).T) i)).trans_eq
            (bornProb_sum_eq_one ((a n).normalized _ ⟨(a n).time, le_rfl⟩))

/-- The unrestricted two-eigenspace implication fails even at threshold two,
with linear schedules, unique solutions and success tending to one. The
positive result `two_large_eigenspaces_of_subexponential_time` includes
bounds on the growth of the energies and the counts of spectral levels. -/
theorem unrestricted_two_eigenspaces_false :
    ¬ ∀ a : ∀ n, Interpolation n,
      Subexponential (fun n => (a n).T) →
      (∀ n, (a n).s = id) → (∀ᶠ n in atTop, (a n).solutions = 1) →
      Tendsto (fun n => (a n).success) atTop (nhds 1) →
      ∀ᶠ n in atTop,
        TwoLargeEigenspaces (hadamardHamiltonian (a n).F (a n).Q) 2 ∧
        TwoLargeEigenspaces (computationalHamiltonian (a n).E (a n).P) 2 := by
  intro h
  obtain ⟨a, hs, ht, hp, ha⟩ := linear_counterexample_family ZeroStr
  have hb := h a ht (fun n => (hs n).2) (by
    filter_upwards [eventually_gt_atTop 0] with n hn
    obtain ⟨_, _, _, _, _, hw, _⟩ := ha n hn
    simp [Interpolation.solutions, hw]) hp
  obtain ⟨n, hn, he⟩ := ((eventually_gt_atTop 0).and hb).exists
  obtain ⟨_, _, _, _, _, _, _, _, h₀, _⟩ := ha n hn
  exact h₀ he.1

end Qatlib.Papers.AdiabLimit07.MainResults
