/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SuperfoilLift19.LiftForce.DynamicMomentum
public import Qatlib.Papers.SuperfoilLift19.Nucleation.Compressibility

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Bogoliubov spectrum and the far-field sound speed of the planar Gross–Pitaevskii equation

[Musser2019Superfoil], Eq. (1) and the paragraph following it,
[DOI](https://doi.org/10.1103/PhysRevLett.123.154502).
The model fixes the far-field density `ρ` and the sound speed `c = √(gρ/m)`.
This module derives the sound speed from the equation itself. A uniform
condensate of amplitude `s`, seen in its rotating frame, is an exact
solution of the free equation with chemical potential `g s²`. On a
perturbation of that solution the residual of the equation splits into a
linearized residual and an explicit quadratic remainder. Plane-wave
perturbations with nonzero wave number admit a nonzero amplitude pair
exactly when the Bogoliubov relation `ℏ²ω² = ε (ε + 2 g s²)` holds, with
`ε = ℏ²k²/(2m)`.
The long-wave phase speed of the positive branch is `√(g s²/m)`, the square
root of the `localSoundSpeedSq` used by the compressibility criterion.

Only the free equation is treated. The airfoil potential, the healing length,
and existence of solutions of the initial-value problem are not covered.
-/

@[expose] public section
set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.SuperfoilLift19.GPEModel

open Qatlib.Papers.SuperfoilLift19.LiftForce
open Qatlib.Papers.SuperfoilLift19.Nucleation (localSoundSpeedSq)
open Filter
open scoped Real Topology

/-! ### Directional derivatives of complex plane waves -/

/-- The plane wave with phase `a t + b x` along the time and first spatial axes. -/
def planeExp (a b : ℝ) (q : GPESpacetime) : ℂ :=
  Complex.exp (Complex.I * (a * q.1 + b * q.2.1))

/-- Plane waves are smooth. -/
theorem contDiff_planeExp (a b : ℝ) {n : WithTop ℕ∞} : ContDiff ℝ n (planeExp a b) := by
  unfold planeExp
  have hq1 : ContDiff ℝ n (fun q : GPESpacetime => (q.1 : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp contDiff_fst
  have hq2 : ContDiff ℝ n (fun q : GPESpacetime => (q.2.1 : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_fst.comp contDiff_snd)
  exact Complex.contDiff_exp.comp
    ((contDiff_const).mul (((contDiff_const).mul hq1).add ((contDiff_const).mul hq2)))

private theorem differentiableAt_planeExp (a b : ℝ) (p : GPESpacetime) :
    DifferentiableAt ℝ (planeExp a b) p :=
  (contDiff_planeExp (n := 2) a b).differentiable (by norm_num) p

/-- The directional derivative of a plane wave with real phase
coefficients, in any fixed spacetime direction. -/
theorem gpePartial_planeExp (a b : ℝ) (p v : GPESpacetime) :
    gpePartial v (planeExp a b) p = Complex.I * (a * v.1 + b * v.2.1) * planeExp a b p := by
  rw [← (hasDerivAt_gpePartial (differentiableAt_planeExp a b p)).deriv]
  have heq : (fun r : ℝ => planeExp a b (p + r • v)) =
      fun r : ℝ =>
        Complex.exp (Complex.I * ((a * p.1 + b * p.2.1) + r * (a * v.1 + b * v.2.1))) := by
    funext r
    rcases p with ⟨t, x, y⟩
    rcases v with ⟨t', x', y'⟩
    simp only [planeExp, Prod.mk_add_mk, Prod.smul_mk, smul_eq_mul]
    apply congrArg Complex.exp
    push_cast
    ring
  rw [heq]
  have hring : (fun r : ℝ =>
      Complex.exp (Complex.I * ((a * p.1 + b * p.2.1) + r * (a * v.1 + b * v.2.1)))) =
      fun r : ℝ =>
        Complex.exp (Complex.I * (a * p.1 + b * p.2.1) +
          Complex.I * (a * v.1 + b * v.2.1) * r) := by
    funext r
    apply congrArg Complex.exp
    ring
  rw [hring]
  have h1 : HasDerivAt
      (fun r : ℝ =>
        Complex.I * (a * p.1 + b * p.2.1) + Complex.I * (a * v.1 + b * v.2.1) * r)
      (Complex.I * (a * v.1 + b * v.2.1)) 0 := by
    simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, mul_one] using
      ((Complex.ofRealCLM.hasFDerivAt.hasDerivAt (x := (0 : ℝ))).const_mul
        (Complex.I * (a * v.1 + b * v.2.1))).const_add (Complex.I * (a * p.1 + b * p.2.1))
  rw [h1.cexp.deriv]
  simp only [planeExp]
  push_cast
  ring

private theorem star_ofReal (x : ℝ) : star ((x : ℝ) : ℂ) = ((x : ℝ) : ℂ) := RCLike.conj_ofReal x

private theorem star_I : star (Complex.I : ℂ) = -Complex.I := RCLike.conj_I

/-- The square of the imaginary unit. -/
private theorem I_sq : (Complex.I : ℂ) ^ 2 = -1 := by rw [pow_two, Complex.I_mul_I]

private theorem star_re (w : ℂ) : (star w).re = w.re := RCLike.conj_re w

private theorem star_im (w : ℂ) : (star w).im = -w.im := RCLike.conj_im w

private theorem mul_star_self (w : ℂ) : w * star w = ((Complex.normSq w : ℝ) : ℂ) := by
  rw [Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  exact RCLike.mul_conj w

/-- Conjugating a plane wave reverses its phase. -/
theorem star_planeExp (a b : ℝ) (p : GPESpacetime) : star (planeExp a b p) = planeExp (-a) (-b) p := by
  unfold planeExp
  have h : star (Complex.exp (Complex.I * ((a : ℂ) * (p.1 : ℂ) + (b : ℂ) * (p.2.1 : ℂ)))) =
      Complex.exp (star (Complex.I * ((a : ℂ) * (p.1 : ℂ) + (b : ℂ) * (p.2.1 : ℂ)))) :=
    (Complex.exp_conj _).symm
  rw [h]
  apply congrArg Complex.exp
  simp only [star_mul', star_add, star_I, star_ofReal, Complex.ofReal_neg]
  ring

private theorem gpePartial_const (v : GPESpacetime) (K : ℂ) (p : GPESpacetime) :
    gpePartial v (fun _ : GPESpacetime => K) p = 0 := by
  unfold gpePartial
  simp

private theorem gpePartial_add (f g : GPESpacetime → ℂ) (p v : GPESpacetime)
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    gpePartial v (fun q => f q + g q) p = gpePartial v f p + gpePartial v g p := by
  unfold gpePartial
  rw [fderiv_fun_add hf hg]
  rfl

private theorem gpePartial_const_mul (K : ℂ) (f : GPESpacetime → ℂ) (p v : GPESpacetime)
    (hf : DifferentiableAt ℝ f p) :
    gpePartial v (fun q => K * f q) p = K * gpePartial v f p := by
  unfold gpePartial
  rw [fderiv_const_mul hf K]
  rfl

private theorem gpePartial_const_add (K : ℂ) (f : GPESpacetime → ℂ) (p v : GPESpacetime)
    (_hf : DifferentiableAt ℝ f p) :
    gpePartial v (fun q => K + f q) p = gpePartial v f p := by
  unfold gpePartial
  rw [fderiv_const_add K]

/-- The product rule for directional derivatives of complex waves. -/
private theorem gpePartial_fun_mul (c d : GPESpacetime → ℂ) (p v : GPESpacetime)
    (hc : DifferentiableAt ℝ c p) (hd : DifferentiableAt ℝ d p) :
    gpePartial v (fun q => c q * d q) p = c p * gpePartial v d p + d p * gpePartial v c p := by
  unfold gpePartial
  rw [fderiv_fun_mul hc hd]
  simp

/-- The directional derivative of a constant multiple of a plane wave. -/
private theorem gpePartial_const_mul_planeExp (w : ℂ) (a b : ℝ) (p v : GPESpacetime) :
    gpePartial v (fun q => w * planeExp a b q) p =
      w * (Complex.I * (a * v.1 + b * v.2.1)) * planeExp a b p := by
  rw [gpePartial_const_mul w (planeExp a b) p v (differentiableAt_planeExp a b p),
    gpePartial_planeExp]
  ring

/-! ### The residual and the uniform background -/

/-- The phase of the frame rotating at the chemical potential `mu`. -/
def rotatingPhase (hbar mu : ℝ) (p : GPESpacetime) : ℂ :=
  planeExp (-(mu / hbar)) 0 p

/-- The rotating phase is smooth. -/
theorem contDiff_rotatingPhase (hbar mu : ℝ) {n : WithTop ℕ∞} : ContDiff ℝ n (rotatingPhase hbar mu) := by
  unfold rotatingPhase
  exact contDiff_planeExp _ _

private theorem differentiableAt_rotatingPhase (hbar mu : ℝ) (p : GPESpacetime) :
    DifferentiableAt ℝ (rotatingPhase hbar mu) p :=
  (contDiff_rotatingPhase (n := 2) hbar mu).differentiable (by norm_num) p

private theorem gpePartial_rotatingPhase (hbar mu : ℝ) (p v : GPESpacetime) :
    gpePartial v (rotatingPhase hbar mu) p =
      Complex.I * (-(mu / hbar) * v.1) * rotatingPhase hbar mu p := by
  unfold rotatingPhase
  rw [gpePartial_planeExp]
  simp

private theorem gpePartial_space_rotatingPhase (hbar mu : ℝ) (j : Fin 2) (p : GPESpacetime) :
    gpePartial (gpeSpaceDirection j) (rotatingPhase hbar mu) p = 0 := by
  rw [gpePartial_rotatingPhase]
  fin_cases j <;> simp [gpeSpaceDirection]

private theorem normSq_rotatingPhase (hbar mu : ℝ) (p : GPESpacetime) :
    Complex.normSq (rotatingPhase hbar mu p) = 1 := by
  unfold rotatingPhase planeExp
  rw [Complex.normSq_eq_norm_sq, Complex.norm_exp]
  simp

/-- The residual of the Gross–Pitaevskii equation: the left-hand side
minus the right-hand side. -/
def gpeResidual (mass gint hbar : ℝ) (V : GPESpacetime → ℝ) (ψ : GPESpacetime → ℂ)
    (p : GPESpacetime) : ℂ :=
  (hbar : ℂ) * Complex.I * gpePartial gpeTimeDirection ψ p +
    ((hbar ^ 2 / (2 * mass) : ℝ) : ℂ) * gpeLaplacian ψ p -
    ((gint * gpeDensity ψ p + V p : ℝ) : ℂ) * ψ p

/-- The equation holds at a point exactly when the residual vanishes there. -/
theorem grossPitaevskiiAt_iff (mass gint hbar : ℝ) (V : GPESpacetime → ℝ)
    (ψ : GPESpacetime → ℂ) (p : GPESpacetime) :
    GrossPitaevskiiAt mass gint hbar V ψ p ↔ gpeResidual mass gint hbar V ψ p = 0 := by
  unfold GrossPitaevskiiAt gpeResidual
  constructor <;> intro h <;> linear_combination h

/-- A uniform condensate of real amplitude `s` in the laboratory frame. -/
def uniformCondensate (hbar s mu : ℝ) (p : GPESpacetime) : ℂ :=
  (s : ℂ) * rotatingPhase hbar mu p

/-- A uniform condensate with chemical potential `g s²` solves the free
equation exactly at every spacetime point. -/
theorem grossPitaevskiiAt_uniformCondensate {hbar : ℝ} (hℏ : hbar ≠ 0) (mass gint s : ℝ)
    (p : GPESpacetime) :
    GrossPitaevskiiAt mass gint hbar (fun _ => 0) (uniformCondensate hbar s (gint * s ^ 2)) p := by
  rw [grossPitaevskiiAt_iff]
  have htime : gpePartial gpeTimeDirection (uniformCondensate hbar s (gint * s ^ 2)) p =
      (s : ℂ) * (Complex.I * -(gint * s ^ 2 / hbar) * rotatingPhase hbar (gint * s ^ 2) p) := by
    unfold uniformCondensate
    rw [gpePartial_const_mul _ _ _ _ (differentiableAt_rotatingPhase _ _ p), gpePartial_rotatingPhase]
    simp [gpeTimeDirection]
  have hspace (j : Fin 2) (q : GPESpacetime) :
      gpePartial (gpeSpaceDirection j) (uniformCondensate hbar s (gint * s ^ 2)) q = 0 := by
    unfold uniformCondensate
    rw [gpePartial_const_mul _ _ _ _ (differentiableAt_rotatingPhase _ _ q), gpePartial_space_rotatingPhase]
    exact mul_zero _
  have hlap : gpeLaplacian (uniformCondensate hbar s (gint * s ^ 2)) p = 0 := by
    unfold gpeLaplacian
    apply Finset.sum_eq_zero
    intro j _
    have heq : gpePartial (gpeSpaceDirection j) (uniformCondensate hbar s (gint * s ^ 2)) =
        fun _ : GPESpacetime => (0 : ℂ) := funext (hspace j)
    rw [heq]
    exact gpePartial_const _ _ _
  have hdens : gpeDensity (uniformCondensate hbar s (gint * s ^ 2)) p = s ^ 2 := by
    unfold gpeDensity uniformCondensate
    rw [Complex.normSq_mul, normSq_rotatingPhase, mul_one]
    simp [Complex.normSq_apply, sq]
  unfold gpeResidual
  rw [htime, hlap, hdens, mul_zero, add_zero]
  unfold uniformCondensate
  have hc : (hbar : ℂ) ≠ 0 := mod_cast hℏ
  push_cast
  field_simp
  ring_nf
  simp only [I_sq]
  ring

/-! ### Linearization in the rotating frame -/

/-- The condensate perturbed in its rotating frame. -/
def perturbedCondensate (hbar s mu : ℝ) (eta : GPESpacetime → ℂ) (p : GPESpacetime) : ℂ :=
  rotatingPhase hbar mu p * ((s : ℂ) + eta p)

/-- The linearized residual in the rotating frame. -/
def linearizedResidual (mass gint hbar s : ℝ) (eta : GPESpacetime → ℂ) (p : GPESpacetime) : ℂ :=
  (hbar : ℂ) * Complex.I * gpePartial gpeTimeDirection eta p +
    ((hbar ^ 2 / (2 * mass) : ℝ) : ℂ) * gpeLaplacian eta p -
    ((gint * s ^ 2 : ℝ) : ℂ) * (eta p + star (eta p))

/-- The quadratic and cubic terms of the density nonlinearity on a perturbation `w`. -/
def quadraticRemainder (s : ℝ) (w : ℂ) : ℂ :=
  2 * (s : ℂ) * ((Complex.normSq w : ℝ) : ℂ) + (s : ℂ) * w ^ 2 + ((Complex.normSq w : ℝ) : ℂ) * w

private theorem two_re (w : ℂ) : ((2 * w.re : ℝ) : ℂ) = w + star w := by
  apply Complex.ext
  · simp only [Complex.ofReal_re, Complex.add_re, star_re, two_mul]
  · simp only [Complex.ofReal_im, Complex.add_im, star_im, add_neg_cancel]

private theorem normSq_add_real (s : ℝ) (w : ℂ) :
    ((Complex.normSq ((s : ℂ) + w) : ℝ) : ℂ) =
      (s : ℂ) ^ 2 + w * star w + (s : ℂ) * (w + star w) := by
  have h2 : Complex.normSq ((s : ℂ) + w) = s ^ 2 + Complex.normSq w + s * (2 * w.re) := by
    rw [Complex.normSq_add]
    simp only [← RCLike.star_def, Complex.normSq_apply, Complex.mul_re, star_re, star_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, mul_zero, add_zero]
    ring
  have h3 := two_re w
  push_cast at h3
  rw [h2]
  push_cast
  rw [← mul_star_self w,
    show (s : ℂ) * (2 * (w.re : ℂ)) = (s : ℂ) * ((2 : ℂ) * (w.re : ℂ)) by ring, ← h3]

/-- On a perturbation of the uniform condensate the residual of the free
equation is the rotating phase times the linearized residual, up to the
explicit quadratic remainder. -/
theorem gpeResidual_perturbedCondensate {hbar : ℝ} (hℏ : hbar ≠ 0) (mass gint s : ℝ)
    {eta : GPESpacetime → ℂ} (heta : ContDiff ℝ 2 eta) (p : GPESpacetime) :
    gpeResidual mass gint hbar (fun _ => 0) (perturbedCondensate hbar s (gint * s ^ 2) eta) p =
      rotatingPhase hbar (gint * s ^ 2) p * linearizedResidual mass gint hbar s eta p -
        (gint : ℂ) * rotatingPhase hbar (gint * s ^ 2) p * quadraticRemainder s (eta p) := by
  have hd (q : GPESpacetime) : DifferentiableAt ℝ (rotatingPhase hbar (gint * s ^ 2)) q :=
    differentiableAt_rotatingPhase _ _ q
  have hetad (q : GPESpacetime) : DifferentiableAt ℝ eta q := heta.differentiable (by norm_num) q
  have hφt : gpePartial gpeTimeDirection (rotatingPhase hbar (gint * s ^ 2)) p =
      Complex.I * -(gint * s ^ 2 / hbar) * rotatingPhase hbar (gint * s ^ 2) p := by
    rw [gpePartial_rotatingPhase]
    simp [gpeTimeDirection]
  have htime : gpePartial gpeTimeDirection (perturbedCondensate hbar s (gint * s ^ 2) eta) p =
      rotatingPhase hbar (gint * s ^ 2) p * gpePartial gpeTimeDirection eta p +
        Complex.I * -(gint * s ^ 2 / hbar) * rotatingPhase hbar (gint * s ^ 2) p * ((s : ℂ) + eta p) := by
    have hd' : DifferentiableAt ℝ (fun q => (s : ℂ) + eta q) p :=
      ((contDiff_const (c := (s : ℂ))).add heta).differentiable (by norm_num) p
    unfold perturbedCondensate
    rw [gpePartial_fun_mul _ _ _ _ (hd p) hd', gpePartial_const_add _ _ _ _ (hetad p), hφt]
    ring
  have hspace (j : Fin 2) (q : GPESpacetime) :
      gpePartial (gpeSpaceDirection j) (perturbedCondensate hbar s (gint * s ^ 2) eta) q =
        rotatingPhase hbar (gint * s ^ 2) q * gpePartial (gpeSpaceDirection j) eta q := by
    have hd' : DifferentiableAt ℝ (fun q => (s : ℂ) + eta q) q :=
      ((contDiff_const (c := (s : ℂ))).add heta).differentiable (by norm_num) q
    unfold perturbedCondensate
    rw [gpePartial_fun_mul _ _ _ _ (hd q) hd', gpePartial_const_add _ _ _ _ (hetad q),
      gpePartial_space_rotatingPhase]
    ring
  have hetadPartial (j : Fin 2) (q : GPESpacetime) :
      DifferentiableAt ℝ (fun r => gpePartial (gpeSpaceDirection j) eta r) q :=
    (contDiff_gpePartial heta (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2) (gpeSpaceDirection j)).differentiable
      (by norm_num) q
  have hlap : gpeLaplacian (perturbedCondensate hbar s (gint * s ^ 2) eta) p =
      rotatingPhase hbar (gint * s ^ 2) p * gpeLaplacian eta p := by
    unfold gpeLaplacian
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [show gpePartial (gpeSpaceDirection j) (perturbedCondensate hbar s (gint * s ^ 2) eta) =
      fun q => rotatingPhase hbar (gint * s ^ 2) q * gpePartial (gpeSpaceDirection j) eta q from
      funext (hspace j)]
    rw [gpePartial_fun_mul _ _ _ _ (hd p) (hetadPartial j p), gpePartial_space_rotatingPhase]
    ring
  have hdens : gpeDensity (perturbedCondensate hbar s (gint * s ^ 2) eta) p =
      Complex.normSq ((s : ℂ) + eta p) := by
    unfold gpeDensity perturbedCondensate
    rw [Complex.normSq_mul, normSq_rotatingPhase, one_mul]
  unfold gpeResidual linearizedResidual quadraticRemainder
  rw [htime, hlap, hdens]
  unfold perturbedCondensate
  set K : ℂ := ((hbar ^ 2 / (2 * mass) : ℝ) : ℂ) with hK
  have hnorm := normSq_add_real s (eta p)
  have hc : (hbar : ℂ) ≠ 0 := mod_cast hℏ
  push_cast at hnorm ⊢
  rw [hnorm, ← mul_star_self (eta p)]
  field_simp
  ring_nf
  simp only [I_sq]
  ring

/-! ### Plane waves and the Bogoliubov relation -/

/-- A plane-wave perturbation with wave number `k` along the first spatial
axis and angular frequency `omega`; `u` is the amplitude travelling in the
negative time direction and `v` the partner amplitude entering through its
conjugate. -/
def bogoliubovPlaneWave (k omega : ℝ) (u v : ℂ) (p : GPESpacetime) : ℂ :=
  u * planeExp (-omega) k p + star v * planeExp omega (-k) p

/-- Plane-wave perturbations are smooth. -/
theorem contDiff_bogoliubovPlaneWave (k omega : ℝ) (u v : ℂ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (bogoliubovPlaneWave k omega u v) := by
  unfold bogoliubovPlaneWave
  exact ((contDiff_const).mul (contDiff_planeExp _ _)).add
    ((contDiff_const).mul (contDiff_planeExp _ _))

/-- The kinetic energy scale of a wave number. -/
def bogoliubovKinetic (mass hbar k : ℝ) : ℝ := hbar ^ 2 * k ^ 2 / (2 * mass)

private theorem gpePartial_planeWave (k omega : ℝ) (u v : ℂ) (p dir : GPESpacetime) :
    gpePartial dir (bogoliubovPlaneWave k omega u v) p =
      u * (Complex.I * (-omega * dir.1 + k * dir.2.1)) * planeExp (-omega) k p +
        star v * (Complex.I * (omega * dir.1 - k * dir.2.1)) * planeExp omega (-k) p := by
  have hd1 : DifferentiableAt ℝ (fun q => u * planeExp (-omega) k q) p :=
    ((contDiff_const (c := u)).mul (contDiff_planeExp (-omega) k (n := 2))).differentiable (by norm_num) p
  have hd2 : DifferentiableAt ℝ (fun q => star v * planeExp omega (-k) q) p :=
    ((contDiff_const (c := star v)).mul (contDiff_planeExp omega (-k) (n := 2))).differentiable (by norm_num) p
  unfold bogoliubovPlaneWave
  rw [gpePartial_add _ _ _ _ hd1 hd2, gpePartial_const_mul_planeExp, gpePartial_const_mul_planeExp]
  push_cast
  ring

private theorem gpeLaplacian_planeWave (k omega : ℝ) (u v : ℂ) (p : GPESpacetime) :
    gpeLaplacian (bogoliubovPlaneWave k omega u v) p = -(k ^ 2) * bogoliubovPlaneWave k omega u v p := by
  unfold gpeLaplacian
  have hsecond (j : Fin 2) :
      gpePartial (gpeSpaceDirection j) (gpePartial (gpeSpaceDirection j) (bogoliubovPlaneWave k omega u v)) p =
        -(k ^ 2 * ((gpeSpaceDirection j).2.1) ^ 2) * bogoliubovPlaneWave k omega u v p := by
    rw [show gpePartial (gpeSpaceDirection j) (bogoliubovPlaneWave k omega u v) =
      fun q => (u * (Complex.I * (-omega * (gpeSpaceDirection j).1 + k * (gpeSpaceDirection j).2.1))) *
          planeExp (-omega) k q +
        (star v * (Complex.I * (omega * (gpeSpaceDirection j).1 - k * (gpeSpaceDirection j).2.1))) *
          planeExp omega (-k) q from
      funext fun q => gpePartial_planeWave k omega u v q (gpeSpaceDirection j)]
    have hd1 : DifferentiableAt ℝ
        (fun q => (u * (Complex.I * (-omega * (gpeSpaceDirection j).1 + k * (gpeSpaceDirection j).2.1))) *
          planeExp (-omega) k q) p :=
      ((contDiff_const (c := u * (Complex.I * (-omega * (gpeSpaceDirection j).1 + k * (gpeSpaceDirection j).2.1)))).mul
        (contDiff_planeExp (-omega) k (n := 2))).differentiable (by norm_num) p
    have hd2 : DifferentiableAt ℝ
        (fun q => (star v * (Complex.I * (omega * (gpeSpaceDirection j).1 - k * (gpeSpaceDirection j).2.1))) *
          planeExp omega (-k) q) p :=
      ((contDiff_const (c := star v * (Complex.I * (omega * (gpeSpaceDirection j).1 - k * (gpeSpaceDirection j).2.1)))).mul
        (contDiff_planeExp omega (-k) (n := 2))).differentiable (by norm_num) p
    rw [gpePartial_add _ _ _ _ hd1 hd2, gpePartial_const_mul_planeExp, gpePartial_const_mul_planeExp]
    unfold bogoliubovPlaneWave
    fin_cases j <;> simp [gpeSpaceDirection]
    all_goals ring_nf
    all_goals simp only [I_sq]
    all_goals ring
  simp only [hsecond, Fin.sum_univ_two]
  simp [gpeSpaceDirection]

/-- The linearized residual of a plane wave splits into the two propagation
directions; the two coefficients are the Bogoliubov amplitude equations. -/
theorem linearizedResidual_bogoliubovPlaneWave (mass gint hbar s k omega : ℝ) (u v : ℂ)
    (p : GPESpacetime) :
    linearizedResidual mass gint hbar s (bogoliubovPlaneWave k omega u v) p =
      planeExp (-omega) k p *
          (((hbar * omega - bogoliubovKinetic mass hbar k - gint * s ^ 2 : ℝ) : ℂ) * u -
            ((gint * s ^ 2 : ℝ) : ℂ) * v) -
        planeExp omega (-k) p *
          star (((hbar * omega + bogoliubovKinetic mass hbar k + gint * s ^ 2 : ℝ) : ℂ) * v +
            ((gint * s ^ 2 : ℝ) : ℂ) * u) := by
  unfold linearizedResidual
  rw [gpePartial_planeWave k omega u v p gpeTimeDirection, gpeLaplacian_planeWave]
  simp only [gpeTimeDirection]
  have hstar : star (bogoliubovPlaneWave k omega u v p) =
      star u * planeExp omega (-k) p + v * planeExp (-omega) k p := by
    unfold bogoliubovPlaneWave
    simp only [star_add, star_mul', star_star, star_planeExp, neg_neg]
  rw [hstar]
  unfold bogoliubovPlaneWave bogoliubovKinetic
  push_cast
  ring_nf
  simp only [I_sq, star_add, star_mul', star_pow, star_inv₀, star_div₀, star_ofNat, star_one, star_ofReal]
  ring

/-- For a nonzero wave number the plane wave solves the linearized equation
exactly when both propagation amplitudes vanish from the residual. -/
theorem linearized_bogoliubovPlaneWave_iff (mass gint hbar s k omega : ℝ) (u v : ℂ)
    (hk : k ≠ 0) :
    (∀ p, linearizedResidual mass gint hbar s (bogoliubovPlaneWave k omega u v) p = 0) ↔
      (((hbar * omega - bogoliubovKinetic mass hbar k - gint * s ^ 2 : ℝ) : ℂ) * u =
          ((gint * s ^ 2 : ℝ) : ℂ) * v ∧
        ((hbar * omega + bogoliubovKinetic mass hbar k + gint * s ^ 2 : ℝ) : ℂ) * v =
          -((gint * s ^ 2 : ℝ) : ℂ) * u) := by
  have hE0 : planeExp (-omega) k ((0 : ℝ), (0 : ℝ), (0 : ℝ)) = 1 := by
    simp [planeExp]
  have hE0' : planeExp omega (-k) ((0 : ℝ), (0 : ℝ), (0 : ℝ)) = 1 := by
    simp [planeExp]
  have hE1 : planeExp (-omega) k ((0 : ℝ), (Real.pi / (2 * k) : ℝ), (0 : ℝ)) = Complex.I := by
    have hk2 : k * (Real.pi / (2 * k)) = Real.pi / 2 := by field_simp [hk]
    unfold planeExp
    simp only [← Complex.ofReal_mul]
    rw [hk2, mul_comm, Complex.exp_mul_I]
    simp [Complex.cos_pi_div_two, Complex.sin_pi_div_two]
  have hE1' : planeExp omega (-k) ((0 : ℝ), (Real.pi / (2 * k) : ℝ), (0 : ℝ)) = -Complex.I := by
    have h := star_planeExp (-omega) k ((0 : ℝ), (Real.pi / (2 * k) : ℝ), (0 : ℝ))
    simp only [hE1, star_I, neg_neg] at h
    exact h.symm
  constructor
  · intro h
    have h0 := h ((0 : ℝ), (0 : ℝ), (0 : ℝ))
    have h1 := h ((0 : ℝ), (Real.pi / (2 * k) : ℝ), (0 : ℝ))
    rw [linearizedResidual_bogoliubovPlaneWave, hE0, hE0'] at h0
    rw [linearizedResidual_bogoliubovPlaneWave, hE1, hE1'] at h1
    have hdiff : (((hbar * omega - bogoliubovKinetic mass hbar k - gint * s ^ 2 : ℝ) : ℂ) * u -
        ((gint * s ^ 2 : ℝ) : ℂ) * v) -
        star (((hbar * omega + bogoliubovKinetic mass hbar k + gint * s ^ 2 : ℝ) : ℂ) * v +
          ((gint * s ^ 2 : ℝ) : ℂ) * u) = 0 := by linear_combination h0
    have hsum : (((hbar * omega - bogoliubovKinetic mass hbar k - gint * s ^ 2 : ℝ) : ℂ) * u -
        ((gint * s ^ 2 : ℝ) : ℂ) * v) +
        star (((hbar * omega + bogoliubovKinetic mass hbar k + gint * s ^ 2 : ℝ) : ℂ) * v +
          ((gint * s ^ 2 : ℝ) : ℂ) * u) = 0 := by
      have h1' : Complex.I *
          ((((hbar * omega - bogoliubovKinetic mass hbar k - gint * s ^ 2 : ℝ) : ℂ) * u -
            ((gint * s ^ 2 : ℝ) : ℂ) * v) +
            star (((hbar * omega + bogoliubovKinetic mass hbar k + gint * s ^ 2 : ℝ) : ℂ) * v +
              ((gint * s ^ 2 : ℝ) : ℂ) * u)) = 0 := by linear_combination h1
      exact (mul_eq_zero.mp h1').resolve_left Complex.I_ne_zero
    have hX : (((hbar * omega - bogoliubovKinetic mass hbar k - gint * s ^ 2 : ℝ) : ℂ) * u -
        ((gint * s ^ 2 : ℝ) : ℂ) * v) = 0 := by linear_combination (hdiff + hsum) / 2
    have hY : star (((hbar * omega + bogoliubovKinetic mass hbar k + gint * s ^ 2 : ℝ) : ℂ) * v +
        ((gint * s ^ 2 : ℝ) : ℂ) * u) = 0 := by linear_combination (hsum - hdiff) / 2
    have hY' : ((hbar * omega + bogoliubovKinetic mass hbar k + gint * s ^ 2 : ℝ) : ℂ) * v +
        ((gint * s ^ 2 : ℝ) : ℂ) * u = 0 := by
      rw [← star_star (((hbar * omega + bogoliubovKinetic mass hbar k + gint * s ^ 2 : ℝ) : ℂ) * v +
        ((gint * s ^ 2 : ℝ) : ℂ) * u), hY, star_zero]
    refine ⟨sub_eq_zero.mp hX, ?_⟩
    linear_combination hY'
  · rintro ⟨h1, h2⟩ p
    have e1 : (((hbar * omega - bogoliubovKinetic mass hbar k - gint * s ^ 2 : ℝ) : ℂ) * u -
        ((gint * s ^ 2 : ℝ) : ℂ) * v) = 0 := sub_eq_zero.mpr h1
    have e2 : ((hbar * omega + bogoliubovKinetic mass hbar k + gint * s ^ 2 : ℝ) : ℂ) * v +
        ((gint * s ^ 2 : ℝ) : ℂ) * u = 0 := by linear_combination h2
    rw [linearizedResidual_bogoliubovPlaneWave, e1, e2]
    simp

/-- The determinant condition of the two amplitude equations. -/
private theorem det_eq_zero {R : Type*} [CommRing R] [NoZeroDivisors R] {A B C u v : R}
    (h1 : A * u = C * v) (h2 : B * v = -C * u) (huv : u ≠ 0 ∨ v ≠ 0) : A * B + C ^ 2 = 0 := by
  have hu : (A * B + C ^ 2) * u = 0 := by
    calc (A * B + C ^ 2) * u = B * (A * u) + C * (C * u) := by ring
      _ = B * (C * v) + C * (C * u) := by rw [h1]
      _ = C * (B * v) + C * (C * u) := by ring
      _ = C * (-C * u) + C * (C * u) := by rw [h2]
      _ = 0 := by ring
  have hv : (A * B + C ^ 2) * v = 0 := by
    calc (A * B + C ^ 2) * v = A * (B * v) + C * (C * v) := by ring
      _ = A * (-C * u) + C * (C * v) := by rw [h2]
      _ = A * (-C * u) + C * (A * u) := by rw [← h1]
      _ = 0 := by ring
  rcases huv with h | h
  · exact (mul_eq_zero.mp hu).resolve_right h
  · exact (mul_eq_zero.mp hv).resolve_right h

/-- A nonzero plane wave solves the linearized equation only for wave numbers
and frequencies on the Bogoliubov branch. -/
theorem bogoliubovRelation_of_linearizedPlaneWave (mass gint hbar s k omega : ℝ) (u v : ℂ)
    (hk : k ≠ 0) (huv : u ≠ 0 ∨ v ≠ 0)
    (h : ∀ p, linearizedResidual mass gint hbar s (bogoliubovPlaneWave k omega u v) p = 0) :
    hbar ^ 2 * omega ^ 2 =
      bogoliubovKinetic mass hbar k * (bogoliubovKinetic mass hbar k + 2 * gint * s ^ 2) := by
  obtain ⟨h1, h2⟩ := (linearized_bogoliubovPlaneWave_iff mass gint hbar s k omega u v hk).mp h
  have hkey := det_eq_zero h1 h2 huv
  have hreal : (hbar * omega - bogoliubovKinetic mass hbar k - gint * s ^ 2) *
      (hbar * omega + bogoliubovKinetic mass hbar k + gint * s ^ 2) + (gint * s ^ 2) ^ 2 = 0 := by
    have h' : (((hbar * omega - bogoliubovKinetic mass hbar k - gint * s ^ 2) *
        (hbar * omega + bogoliubovKinetic mass hbar k + gint * s ^ 2) + (gint * s ^ 2) ^ 2 : ℝ) : ℂ) = 0 := by
      push_cast at hkey ⊢
      exact hkey
    exact_mod_cast h'
  linear_combination hreal

/-- Every wave number and frequency on the branch has a nonzero amplitude pair
with zero linearized residual. At zero wave number and frequency the two
terms of the parametrization coincide and may cancel. -/
theorem exists_bogoliubovPlaneWave (mass gint hbar s k omega : ℝ)
    (h : hbar ^ 2 * omega ^ 2 =
      bogoliubovKinetic mass hbar k * (bogoliubovKinetic mass hbar k + 2 * gint * s ^ 2)) :
    ∃ u v : ℂ, (u ≠ 0 ∨ v ≠ 0) ∧
      ∀ p, linearizedResidual mass gint hbar s (bogoliubovPlaneWave k omega u v) p = 0 := by
  rcases eq_or_ne (gint * s ^ 2) 0 with hg | hg
  · have hg' : 2 * gint * s ^ 2 = 0 := by rw [mul_assoc, hg, mul_zero]
    rw [hg', add_zero] at h
    have hK : (hbar * omega - bogoliubovKinetic mass hbar k) *
        (hbar * omega + bogoliubovKinetic mass hbar k) = 0 := by
      nlinarith [h]
    have hC : ((gint * s ^ 2 : ℝ) : ℂ) = 0 := by
      rw [hg]
      norm_num
    rcases mul_eq_zero.mp hK with h1 | h1
    · have hA : ((hbar * omega - bogoliubovKinetic mass hbar k - gint * s ^ 2 : ℝ) : ℂ) = 0 := by
        have : hbar * omega - bogoliubovKinetic mass hbar k - gint * s ^ 2 = 0 := by
          rw [h1, hg]
          ring
        exact_mod_cast this
      refine ⟨1, 0, Or.inl one_ne_zero, fun p => ?_⟩
      rw [linearizedResidual_bogoliubovPlaneWave]
      simp [hA, hC]
    · have hB : ((hbar * omega + bogoliubovKinetic mass hbar k + gint * s ^ 2 : ℝ) : ℂ) = 0 := by
        have : hbar * omega + bogoliubovKinetic mass hbar k + gint * s ^ 2 = 0 := by
          rw [h1, hg]
          ring
        exact_mod_cast this
      refine ⟨0, 1, Or.inr one_ne_zero, fun p => ?_⟩
      rw [linearizedResidual_bogoliubovPlaneWave]
      simp [hB, hC]
  · have h0 : (hbar * omega - bogoliubovKinetic mass hbar k - gint * s ^ 2) *
        (hbar * omega + bogoliubovKinetic mass hbar k + gint * s ^ 2) + (gint * s ^ 2) ^ 2 = 0 := by
      nlinarith [h]
    have hkey : ((hbar * omega - bogoliubovKinetic mass hbar k - gint * s ^ 2 : ℝ) : ℂ) *
          ((hbar * omega + bogoliubovKinetic mass hbar k + gint * s ^ 2 : ℝ) : ℂ) +
          ((gint * s ^ 2 : ℝ) : ℂ) ^ 2 = 0 := by
      have h' : ((((hbar * omega - bogoliubovKinetic mass hbar k - gint * s ^ 2) *
          (hbar * omega + bogoliubovKinetic mass hbar k + gint * s ^ 2) + (gint * s ^ 2) ^ 2 : ℝ) : ℂ)) = 0 := by
        exact_mod_cast h0
      push_cast at h' ⊢
      exact h'
    refine ⟨((gint * s ^ 2 : ℝ) : ℂ),
      ((hbar * omega - bogoliubovKinetic mass hbar k - gint * s ^ 2 : ℝ) : ℂ), Or.inl ?_, fun p => ?_⟩
    · exact_mod_cast hg
    · rw [linearizedResidual_bogoliubovPlaneWave]
      have e2 : ((hbar * omega + bogoliubovKinetic mass hbar k + gint * s ^ 2 : ℝ) : ℂ) *
            ((hbar * omega - bogoliubovKinetic mass hbar k - gint * s ^ 2 : ℝ) : ℂ) +
          ((gint * s ^ 2 : ℝ) : ℂ) * ((gint * s ^ 2 : ℝ) : ℂ) = 0 := by
        linear_combination hkey
      have e1 : (((hbar * omega - bogoliubovKinetic mass hbar k - gint * s ^ 2 : ℝ) : ℂ) *
            ((gint * s ^ 2 : ℝ) : ℂ) -
          ((gint * s ^ 2 : ℝ) : ℂ) *
            ((hbar * omega - bogoliubovKinetic mass hbar k - gint * s ^ 2 : ℝ) : ℂ)) = 0 := by
        ring
      rw [e1, e2]
      simp

/-- A Bogoliubov plane wave perturbs the uniform condensate while leaving the
free equation satisfied up to the explicit quadratic remainder. -/
theorem gpeResidual_perturbedCondensate_bogoliubovPlaneWave {hbar : ℝ} (hℏ : hbar ≠ 0)
    (mass gint s k omega : ℝ) (u v : ℂ)
    (h : ∀ p, linearizedResidual mass gint hbar s (bogoliubovPlaneWave k omega u v) p = 0)
    (p : GPESpacetime) :
    gpeResidual mass gint hbar (fun _ => 0)
        (perturbedCondensate hbar s (gint * s ^ 2) (bogoliubovPlaneWave k omega u v)) p =
      -(gint : ℂ) * rotatingPhase hbar (gint * s ^ 2) p *
        quadraticRemainder s (bogoliubovPlaneWave k omega u v p) := by
  rw [gpeResidual_perturbedCondensate hℏ mass gint s
    (contDiff_bogoliubovPlaneWave (n := 2) k omega u v) p, h p]
  ring

/-! ### The long-wave sound speed -/

/-- The Bogoliubov frequency on the nonnegative branch when `hbar` is positive. -/
def bogoliubovFrequency (mass gint hbar s k : ℝ) : ℝ :=
  Real.sqrt (bogoliubovKinetic mass hbar k * (bogoliubovKinetic mass hbar k + 2 * gint * s ^ 2)) / hbar

/-- The kinetic scale is nonnegative for positive mass. -/
theorem bogoliubovKinetic_nonneg {mass : ℝ} (hm : 0 < mass) (hbar k : ℝ) :
    0 ≤ bogoliubovKinetic mass hbar k := by
  unfold bogoliubovKinetic
  positivity

/-- The defined frequency lies on the Bogoliubov branch. -/
theorem bogoliubovFrequency_relation {mass hbar : ℝ} (hm : 0 < mass) (hℏ : hbar ≠ 0) {gint s : ℝ}
    (hg : 0 ≤ gint) (k : ℝ) :
    hbar ^ 2 * bogoliubovFrequency mass gint hbar s k ^ 2 =
      bogoliubovKinetic mass hbar k * (bogoliubovKinetic mass hbar k + 2 * gint * s ^ 2) := by
  unfold bogoliubovFrequency
  have hK := bogoliubovKinetic_nonneg hm hbar k
  have hX : 0 ≤ bogoliubovKinetic mass hbar k * (bogoliubovKinetic mass hbar k + 2 * gint * s ^ 2) :=
    mul_nonneg hK (add_nonneg hK (mul_nonneg (mul_nonneg (by norm_num) hg) (sq_nonneg s)))
  rw [div_pow, Real.sq_sqrt hX]
  field_simp

/-- The long-wave phase speed of the Bogoliubov branch is the sound speed
`√(gρ/m)` with `ρ = s²`, the square root of the local sound speed squared. -/
theorem tendsto_bogoliubovPhaseSpeed {mass hbar : ℝ} (hm : 0 < mass) (hℏ : 0 < hbar) {gint s : ℝ}
    (hg : 0 ≤ gint) :
    Tendsto (fun k : ℝ => bogoliubovFrequency mass gint hbar s k / k) (𝓝[>] (0 : ℝ))
      (𝓝 (Real.sqrt (localSoundSpeedSq gint mass (s ^ 2)))) := by
  have hK := bogoliubovKinetic_nonneg hm hbar
  have hX : ∀ k, 0 ≤ bogoliubovKinetic mass hbar k * (bogoliubovKinetic mass hbar k + 2 * gint * s ^ 2) :=
    fun k => mul_nonneg (hK k) (add_nonneg (hK k) (mul_nonneg (mul_nonneg (by norm_num) hg) (sq_nonneg s)))
  have heq : ∀ k : ℝ, 0 < k → bogoliubovFrequency mass gint hbar s k / k =
      Real.sqrt (localSoundSpeedSq gint mass (s ^ 2) + hbar ^ 2 * k ^ 2 / (4 * mass ^ 2)) := by
    intro k hk
    have hX' := hX k
    unfold bogoliubovFrequency bogoliubovKinetic at hX' ⊢
    unfold localSoundSpeedSq
    rw [div_div, ← Real.sqrt_sq (mul_nonneg hℏ.le hk.le), ← Real.sqrt_div hX']
    congr 1
    field_simp [hℏ.ne', hk.ne', ne_of_gt hm]
    ring
  have hcont : Continuous (fun k : ℝ =>
      Real.sqrt (localSoundSpeedSq gint mass (s ^ 2) + hbar ^ 2 * k ^ 2 / (4 * mass ^ 2))) := by
    fun_prop
  have h0 : (fun k : ℝ =>
      Real.sqrt (localSoundSpeedSq gint mass (s ^ 2) + hbar ^ 2 * k ^ 2 / (4 * mass ^ 2))) 0 =
      Real.sqrt (localSoundSpeedSq gint mass (s ^ 2)) := by simp
  refine Tendsto.congr' ?_ (Filter.Tendsto.mono_left (hcont.tendsto' 0 _ h0) nhdsWithin_le_nhds)
  have hioi : Set.Ioi (0 : ℝ) ∈ 𝓝[>] (0 : ℝ) := self_mem_nhdsWithin
  filter_upwards [hioi] with k hk
  exact (heq k hk).symm

end Qatlib.Papers.SuperfoilLift19.GPEModel
