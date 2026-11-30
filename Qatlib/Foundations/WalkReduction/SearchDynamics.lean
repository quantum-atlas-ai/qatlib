/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Compressed two-level search dynamics

For a real symmetric two-level compression, subtract the common energy so that the
diagonal entries are `δ` and `-δ`. The marked amplitude evolves with angular frequency
`√(δ² + g²)`. Truncation and frequency errors enter the observed success bound through
separate amplitude budgets.
-/

@[expose] public noncomputable section

namespace Qatlib.Foundations.WalkReduction.SearchDynamics

/-- The trace-free two-level Hamiltonian in the initial and marked coordinate basis. -/
def hamiltonian (δ g : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![δ, g; g, -δ]

/-- The Hamiltonian compression centered at the mean of its two diagonal entries. -/
def centeredCompression {ι : Type*} (H : Matrix ι ι ℝ) (initial marked : ι) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  let indices : Fin 2 → ι := ![initial, marked]
  H.submatrix indices indices - ((H initial initial + H marked marked) / 2) • 1

/-- The entries of a symmetric compression give its detuning and transition coupling. -/
theorem centeredCompression_eq {ι : Type*} (H : Matrix ι ι ℝ) (i j : ι)
    (h : H j i = H i j) :
    centeredCompression H i j = hamiltonian ((H i i - H j j) / 2) (H i j) := by
  apply Matrix.ext
  intro a b
  simp only [centeredCompression, Matrix.sub_apply, Matrix.smul_apply, Matrix.submatrix_apply,
    Matrix.one_apply, smul_eq_mul]
  fin_cases a <;> fin_cases b <;> norm_num [hamiltonian, h] <;> ring

/-- The positive eigenfrequency of the centered Hamiltonian. -/
def frequency (δ g : ℝ) : ℝ := √(δ ^ 2 + g ^ 2)

/-- The square of the frequency is the sum of squared detuning and coupling. -/
theorem frequency_sq (δ g : ℝ) : frequency δ g ^ 2 = δ ^ 2 + g ^ 2 :=
  Real.sq_sqrt (by positivity)

/-- The two spectral roots are the positive and negative eigenfrequencies. -/
theorem det_sub_scalar (δ g energy : ℝ) :
    (hamiltonian δ g - energy • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det =
      (energy - frequency δ g) * (energy + frequency δ g) := by
  rw [Matrix.det_fin_two]
  simp [hamiltonian, Matrix.sub_apply, Matrix.smul_apply]
  nlinarith [frequency_sq δ g]

/-- Spectral splitting is strictly positive when the transition coupling is nonzero. -/
theorem frequency_pos (δ : ℝ) {g : ℝ} (hg : g ≠ 0) : 0 < frequency δ g :=
  Real.sqrt_pos.2 (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hg))

/-- The amplitude in the initially populated coordinate at time `t`. -/
def initialAmplitude (δ g t : ℝ) : ℂ :=
  (Real.cos (frequency δ g * t) : ℂ) -
    Complex.I * ((δ / frequency δ g * Real.sin (frequency δ g * t) : ℝ) : ℂ)

/-- The marked amplitude with specified frequency and mixing coefficient. -/
def markedAmplitude (mix ω t : ℝ) : ℂ :=
  -Complex.I * ((mix * Real.sin (ω * t) : ℝ) : ℂ)

/-- The exact marked amplitude for the compressed Hamiltonian. -/
def searchAmplitude (δ g t : ℝ) : ℂ :=
  markedAmplitude (g / frequency δ g) (frequency δ g) t

/-- At time zero the compressed state is the initial basis vector. -/
theorem amplitudes_zero (δ g : ℝ) :
    initialAmplitude δ g 0 = 1 ∧ searchAmplitude δ g 0 = 0 := by
  simp [initialAmplitude, searchAmplitude, markedAmplitude]

/-- Each complex coordinate satisfies its row of the Schrödinger equation. -/
theorem schrodinger (δ g t : ℝ) (hω : frequency δ g ≠ 0) :
    HasDerivAt (initialAmplitude δ g)
      (-Complex.I * (δ * initialAmplitude δ g t + g * searchAmplitude δ g t)) t ∧
    HasDerivAt (searchAmplitude δ g)
      (-Complex.I * (g * initialAmplitude δ g t - δ * searchAmplitude δ g t)) t := by
  let ω := frequency δ g
  have hlin : HasDerivAt (fun s : ℝ => ω * s) ω t := by
    simpa using (hasDerivAt_id t).const_mul ω
  have hs : HasDerivAt (fun s => Real.sin (ω * s)) (Real.cos (ω * t) * ω) t :=
    (Real.hasDerivAt_sin (ω * t)).comp t hlin
  have hc : HasDerivAt (fun s => Real.cos (ω * s)) (-Real.sin (ω * t) * ω) t :=
    (Real.hasDerivAt_cos (ω * t)).comp t hlin
  have hsq : ω ^ 2 = δ ^ 2 + g ^ 2 := frequency_sq δ g
  have hne : ω ≠ 0 := hω
  constructor
  · have h := hc.ofReal_comp.sub ((hs.const_mul (δ / ω)).ofReal_comp.const_mul Complex.I)
    convert h using 1 <;> try rfl
    apply Complex.ext <;>
      simp only [initialAmplitude, searchAmplitude, markedAmplitude, Complex.mul_re,
        Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.neg_re,
        Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        zero_mul, mul_zero, one_mul, sub_zero, zero_sub, add_zero, zero_add,
        neg_zero, neg_mul, neg_neg, show frequency δ g = ω from rfl] <;> field_simp [hne]
    all_goals nlinarith [congrArg (fun z : ℝ => z * Real.sin (ω * t)) hsq]
  · have h := (hs.const_mul (g / ω)).ofReal_comp.const_mul (-Complex.I)
    convert h using 1 <;> try rfl
    apply Complex.ext <;>
      simp only [initialAmplitude, searchAmplitude, markedAmplitude, Complex.mul_re,
        Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, zero_mul,
        mul_zero, one_mul, sub_zero, zero_sub, add_zero, zero_add, neg_zero,
        neg_mul, neg_neg, show frequency δ g = ω from rfl] <;> field_simp [hne]
    all_goals ring

/-- The Born probability of the marked coordinate is the squared mixing coefficient
times the sine squared of the spectral phase. -/
theorem marked_probability (δ g t : ℝ) :
    ‖searchAmplitude δ g t‖ ^ 2 =
      (g / frequency δ g) ^ 2 * Real.sin (frequency δ g * t) ^ 2 := by
  rw [Complex.sq_norm]
  rw [searchAmplitude, markedAmplitude, Complex.normSq_mul, Complex.normSq_neg,
    Complex.normSq_I, one_mul, Complex.normSq_ofReal]
  ring

/-- The initial and marked probabilities sum to one for a nondegenerate compression. -/
theorem probabilities_add (δ g t : ℝ) (hω : frequency δ g ≠ 0) :
    ‖initialAmplitude δ g t‖ ^ 2 + ‖searchAmplitude δ g t‖ ^ 2 = 1 := by
  rw [marked_probability, Complex.sq_norm]
  have hweight : (δ / frequency δ g) ^ 2 + (g / frequency δ g) ^ 2 = 1 := by
    rw [div_pow, div_pow, ← add_div, ← frequency_sq, div_self (pow_ne_zero _ hω)]
  simp only [initialAmplitude, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, zero_mul, mul_zero, one_mul, sub_self, sub_zero, zero_add, zero_sub]
  nlinarith [Real.sin_sq_add_cos_sq (frequency δ g * t),
    congrArg (fun z : ℝ => z * Real.sin (frequency δ g * t) ^ 2) hweight]

/-- At the first maximum the exact marked probability is the squared mixing coefficient. -/
theorem marked_probability_first_peak (δ g : ℝ) (hω : frequency δ g ≠ 0) :
    ‖searchAmplitude δ g (Real.pi / (2 * frequency δ g))‖ ^ 2 = (g / frequency δ g) ^ 2 := by
  rw [marked_probability]
  rw [show frequency δ g * (Real.pi / (2 * frequency δ g)) = Real.pi / 2 by field_simp]
  simp

/-- When detuning is at most `κ` times the coupling, the first peak succeeds with
probability at least `1 / (1 + κ²)`. -/
theorem peak_success_lower (δ g κ : ℝ) (hg : g ≠ 0)
    (hdetuning : |δ| ≤ κ * |g|) :
    1 / (1 + κ ^ 2) ≤ ‖searchAmplitude δ g (Real.pi / (2 * frequency δ g))‖ ^ 2 := by
  rw [marked_probability_first_peak δ g (frequency_pos δ hg).ne', div_pow, frequency_sq]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  have hsq := pow_le_pow_left₀ (abs_nonneg δ) hdetuning 2
  rw [mul_pow, sq_abs, sq_abs] at hsq
  nlinarith only [hsq]

/-- A frequency error contributes at most the error times elapsed time and mixing magnitude. -/
theorem frequency_error (mix ω ν t : ℝ) :
    ‖markedAmplitude mix ν t - markedAmplitude mix ω t‖ ≤ |mix| * |t| * |ν - ω| := by
  have hd : markedAmplitude mix ν t - markedAmplitude mix ω t =
      -Complex.I * ((mix * (Real.sin (ν * t) - Real.sin (ω * t)) : ℝ) : ℂ) := by
    simp [markedAmplitude, Complex.ofReal_mul, Complex.ofReal_sub]
    ring
  rw [hd, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
  calc
    _ ≤ |mix| * |ν * t - ω * t| :=
      mul_le_mul_of_nonneg_left (Real.abs_sin_sub_sin_le _ _) (abs_nonneg _)
    _ = _ := by rw [← sub_mul, abs_mul]; ring

/-- Truncation and spectral drift reduce the first-peak amplitude by their separate
budgets. The positive part gives a Born-probability lower bound even at long times. -/
theorem truncated_peak_success_lower (δ g ν : ℝ) {ε : ℝ} (actual : ℂ)
    (hω : frequency δ g ≠ 0)
    (htrunc : ‖actual - markedAmplitude (g / frequency δ g) ν
      (Real.pi / (2 * frequency δ g))‖ ≤ ε) :
    (max (|g / frequency δ g| - ε -
      |g / frequency δ g| * |Real.pi / (2 * frequency δ g)| * |ν - frequency δ g|) 0) ^ 2
        ≤ ‖actual‖ ^ 2 := by
  let time := Real.pi / (2 * frequency δ g)
  let fitted := markedAmplitude (g / frequency δ g) ν time
  let target := searchAmplitude δ g time
  have ht : ‖target‖ = |g / frequency δ g| := by
    dsimp [target, searchAmplitude, markedAmplitude, time]
    rw [show frequency δ g * (Real.pi / (2 * frequency δ g)) = Real.pi / 2 by field_simp]
    simp [abs_div]
  have herror : ‖actual - target‖ ≤
      ε + |g / frequency δ g| * |time| * |ν - frequency δ g| := by
    calc
      _ = ‖(actual - fitted) + (fitted - target)‖ := by congr 1; ring
      _ ≤ ‖actual - fitted‖ + ‖fitted - target‖ := norm_add_le _ _
      _ ≤ _ := add_le_add htrunc (frequency_error _ _ _ _)
  have hreverse := norm_sub_norm_le target actual
  rw [ht, norm_sub_rev] at hreverse
  change (max (|g / frequency δ g| - ε -
    |g / frequency δ g| * |time| * |ν - frequency δ g|) 0) ^ 2 ≤ ‖actual‖ ^ 2
  apply pow_le_pow_left₀ (le_max_right _ _)
  apply max_le _ (norm_nonneg _)
  have hsum := hreverse.trans herror
  linarith only [hsum]

end Qatlib.Foundations.WalkReduction.SearchDynamics
