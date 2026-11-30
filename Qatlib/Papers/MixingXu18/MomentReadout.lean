/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

/-!
# Finite-grid mixing states and moment readout

We formalize the pair update of [XuDaleyGiviSomma2018], Section III, and the
finite-state readout in equations (38)–(46)
([DOI](https://doi.org/10.2514/1.J055896)).
For zero-mean binary mixing, the moment observable is a diagonal average of powers of
the particle values. The finite-grid masses and normalized work registers are supplied
as in the state preparation specification. The readout analysis keeps the grid observable
error, the simulation-law error, and the phase estimation error explicit.
-/

namespace Qatlib.Papers.MixingXu18

open scoped BigOperators

/-- Apply the symmetric two-particle coalescence/dispersion update of Section III. -/
def mixPair (α x y : ℝ) : ℝ × ℝ :=
  ((1 - α) * x + α * (x + y) / 2, (1 - α) * y + α * (x + y) / 2)

/-- The pair update conserves total scalar and shrinks the difference by `1 - α`. -/
theorem mix_pair_invariants (α x y : ℝ) :
    (mixPair α x y).1 + (mixPair α x y).2 = x + y ∧
      (mixPair α x y).1 - (mixPair α x y).2 = (1 - α) * (x - y) := by
  constructor <;> simp only [mixPair] <;> ring

/-- A particle configuration assigns each particle a value label on the finite grid. -/
abbrev Configuration (Grid : Type*) (particles : ℕ) := Fin particles → Grid

/-- The prepared state in equation (38) has a square-root mass times a workspace amplitude. -/
def gridAmplitude {I W : Type*} (mass : I → ℝ) (scratch : I → W → ℂ) (c : I) (w : W) : ℂ :=
  (Real.sqrt (mass c) : ℂ) * scratch c w

/-- Discarding the normalized work register leaves the exact configuration mass of
equation (39). No independence of the particle values is required. -/
theorem grid_born_marginal {I W : Type*} [Fintype W] (mass : I → ℝ) (scratch : I → W → ℂ)
    (c : I) (hmass : 0 ≤ mass c) (hscratch : ∑ w, Complex.normSq (scratch c w) = 1) :
    ∑ w, Complex.normSq (gridAmplitude mass scratch c w) = mass c := by
  simp only [gridAmplitude, Complex.normSq_mul, Complex.normSq_ofReal, Real.mul_self_sqrt hmass]
  rw [← Finset.mul_sum, hscratch, mul_one]

/-- The full configuration/workspace state is normalized whenever the configuration law is. -/
theorem grid_amplitude_normalized {I W : Type*} [Fintype I] [Fintype W]
    (mass : I → ℝ) (scratch : I → W → ℂ)
    (hmass : ∀ c, 0 ≤ mass c) (hnorm : ∑ c, mass c = 1)
    (hscratch : ∀ c, ∑ w, Complex.normSq (scratch c w) = 1) :
    ∑ c, ∑ w, Complex.normSq (gridAmplitude mass scratch c w) = 1 := by
  simp_rw [fun c => grid_born_marginal mass scratch c (hmass c) (hscratch c)]
  exact hnorm

/-- Equation (43)'s diagonal moment value for zero-mean mixing. -/
def particleMoment {Grid : Type*} {n : ℕ} (value : Grid → ℝ) (power : ℕ)
    (config : Configuration Grid n) : ℝ :=
  (∑ i, value (config i) ^ power) / n

/-- The diagonal moment value fits in the unit interval in magnitude when every
grid value does. -/
theorem particle_moment_abs_le_one {Grid : Type*} {n : ℕ} (value : Grid → ℝ) (power : ℕ)
    (config : Configuration Grid n) (hn : 0 < n) (hgrid : ∀ a, |value a| ≤ 1) :
    |particleMoment value power config| ≤ 1 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  unfold particleMoment
  rw [abs_div, abs_of_pos hn', div_le_iff₀ hn', one_mul]
  calc
    _ ≤ ∑ i, |value (config i) ^ power| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin n, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro i _
      simpa only [abs_pow, one_pow] using
        pow_le_pow_left₀ (abs_nonneg (value (config i))) (hgrid (config i)) power
    _ = _ := by simp

/-- On the scalar unit interval, raising to the given natural power amplifies
an absolute grid error by at most that power. -/
theorem power_error_le {x y : ℝ} (power : ℕ) (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    |x ^ power - y ^ power| ≤ (power : ℝ) * |x - y| := by
  induction power with
  | zero => simp
  | succ p ih =>
    have hp : |x ^ p| ≤ 1 := by
      simpa only [abs_pow, one_pow] using pow_le_pow_left₀ (abs_nonneg x) hx p
    calc
      _ = |x ^ p * (x - y) + (x ^ p - y ^ p) * y| := by
        rw [pow_succ, pow_succ]
        congr 1
        ring
      _ ≤ |x ^ p * (x - y)| + |(x ^ p - y ^ p) * y| := abs_add_le _ _
      _ = |x ^ p| * |x - y| + |x ^ p - y ^ p| * |y| := by rw [abs_mul, abs_mul]
      _ ≤ 1 * |x - y| + ((p : ℝ) * |x - y|) * 1 :=
        add_le_add (mul_le_mul_of_nonneg_right hp (abs_nonneg _))
          (mul_le_mul ih hy (abs_nonneg _) (by positivity))
      _ = _ := by push_cast; ring

/-- A uniform scalar discretization error contributes at most the moment order
times that error to each configuration's diagonal value. -/
theorem particle_moment_grid_error_le {Grid : Type*} {n : ℕ}
    (reference grid : Grid → ℝ) (power : ℕ) (config : Configuration Grid n) (e : ℝ)
    (hn : 0 < n) (href : ∀ a, |reference a| ≤ 1) (hgrid : ∀ a, |grid a| ≤ 1)
    (herror : ∀ a, |grid a - reference a| ≤ e) :
    |particleMoment grid power config - particleMoment reference power config| ≤ (power : ℝ) * e := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  unfold particleMoment
  rw [← sub_div, abs_div, abs_of_pos hn', div_le_iff₀ hn', ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i, |grid (config i) ^ power - reference (config i) ^ power| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin n, (power : ℝ) * e := by
      apply Finset.sum_le_sum
      intro i _
      exact (power_error_le power (hgrid (config i)) (href (config i))).trans
        (mul_le_mul_of_nonneg_left (herror (config i)) (Nat.cast_nonneg _))
    _ = _ := by simp [mul_comm]

/-- The real two-level ancilla block of equation (45) for a diagonal value. -/
def readoutBlock (a : ℝ) (v : ℝ × ℝ) : ℝ × ℝ :=
  (a * v.1 + Real.sqrt (1 - a ^ 2) * v.2, Real.sqrt (1 - a ^ 2) * v.1 - a * v.2)

/-- The readout block squares to the identity for a bounded observable value. -/
theorem readout_block_involutive (a : ℝ) (ha : |a| ≤ 1) :
    Function.Involutive (readoutBlock a) := by
  have ha2 : a ^ 2 ≤ 1 := by
    simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg a) ha 2
  let b := Real.sqrt (1 - a ^ 2)
  have hb : a ^ 2 + b ^ 2 = 1 := by
    dsimp only [b]
    rw [Real.sq_sqrt (sub_nonneg.mpr ha2)]
    ring
  intro v
  apply Prod.ext
  · change a * (a * v.1 + b * v.2) + b * (b * v.1 - a * v.2) = v.1
    rw [show a * (a * v.1 + b * v.2) + b * (b * v.1 - a * v.2) =
      (a ^ 2 + b ^ 2) * v.1 by ring, hb, one_mul]
  · change b * (a * v.1 + b * v.2) - a * (b * v.1 - a * v.2) = v.2
    rw [show b * (a * v.1 + b * v.2) - a * (b * v.1 - a * v.2) =
      (a ^ 2 + b ^ 2) * v.2 by ring, hb, one_mul]

/-- The zero-ancilla matrix element equals the encoded diagonal value. -/
theorem readout_zero_amplitude (a : ℝ) : (readoutBlock a (1, 0)).1 = a := by
  simp [readoutBlock]

/-- The expectation of a real observable under a finite law. -/
def expectation {I : Type*} [Fintype I] (mass observable : I → ℝ) : ℝ :=
  ∑ c, mass c * observable c

/-- The work-register trace of the diagonal ancilla readout is the finite moment
expectation in equation (46). -/
theorem moment_readout_eq {Grid W : Type*} {n : ℕ} [Fintype Grid] [Fintype W]
    (mass : Configuration Grid n → ℝ) (scratch : Configuration Grid n → W → ℂ)
    (value : Grid → ℝ) (power : ℕ) (hmass : ∀ c, 0 ≤ mass c)
    (hscratch : ∀ c, ∑ w, Complex.normSq (scratch c w) = 1) :
    (∑ c, ∑ w, Complex.normSq (gridAmplitude mass scratch c w) *
      (readoutBlock (particleMoment value power c) (1, 0)).1) =
        expectation mass (particleMoment value power) := by
  unfold expectation
  apply Finset.sum_congr rfl
  intro c _
  rw [readout_zero_amplitude, ← Finset.sum_mul, grid_born_marginal mass scratch c (hmass c) (hscratch c)]

/-- A uniform pointwise grid approximation bound transports to the expectation. -/
theorem expectation_grid_error_le {I : Type*} [Fintype I] (mass reference grid : I → ℝ) (e : ℝ)
    (hmass : ∀ c, 0 ≤ mass c) (hnorm : ∑ c, mass c = 1) (hgrid : ∀ c, |grid c - reference c| ≤ e) :
    |expectation mass grid - expectation mass reference| ≤ e := by
  unfold expectation
  rw [← Finset.sum_sub_distrib]
  simp only [← mul_sub]
  calc
    _ ≤ ∑ c, |mass c * (grid c - reference c)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ c, mass c * e := by
      apply Finset.sum_le_sum
      intro c _
      rw [abs_mul, abs_of_nonneg (hmass c)]
      exact mul_le_mul_of_nonneg_left (hgrid c) (hmass c)
    _ = _ := by rw [← Finset.sum_mul, hnorm, one_mul]

/-- A law approximation changes a unit-bounded observable by at most the
unhalved sum of absolute mass errors. -/
theorem expectation_law_error_le {I : Type*} [Fintype I] (p q observable : I → ℝ)
    (hunit : ∀ c, |observable c| ≤ 1) :
    |expectation q observable - expectation p observable| ≤ ∑ c, |q c - p c| := by
  unfold expectation
  rw [← Finset.sum_sub_distrib]
  simp only [← sub_mul]
  calc
    _ ≤ ∑ c, |(q c - p c) * observable c| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro c _
      rw [abs_mul]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (hunit c) (abs_nonneg (q c - p c))

/-- A phase error in the cosine-half-angle readout gives at most half as much
observable error. -/
theorem phase_readout_error_le (phase estimate : ℝ) :
    |Real.cos (estimate / 2) - Real.cos (phase / 2)| ≤ |estimate - phase| / 2 := by
  have h := Real.abs_cos_sub_cos_le (estimate / 2) (phase / 2)
  rwa [← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h

/-- Estimating the complementary observable preserves absolute error under conversion back. -/
theorem complement_readout_error (value estimate : ℝ) :
    |(1 - estimate) - value| = |estimate - (1 - value)| := by
  rw [show (1 - estimate) - value = -(estimate - (1 - value)) by ring, abs_neg]

/-- Grid error, simulation-law error and observable estimation error add in the
comparison with the reference moment. -/
theorem total_moment_error_le {I : Type*} [Fintype I] (referenceLaw simulatedLaw reference grid : I → ℝ)
    (estimate gridError simulationError readoutError : ℝ)
    (hnorm : ∑ c, referenceLaw c = 1) (hmass : ∀ c, 0 ≤ referenceLaw c)
    (hgrid : ∀ c, |grid c - reference c| ≤ gridError) (hunit : ∀ c, |grid c| ≤ 1)
    (hsim : (∑ c, |simulatedLaw c - referenceLaw c|) ≤ simulationError)
    (hreadout : |estimate - expectation simulatedLaw grid| ≤ readoutError) :
    |estimate - expectation referenceLaw reference| ≤ gridError + simulationError + readoutError := by
  have hg := expectation_grid_error_le referenceLaw reference grid gridError hmass hnorm hgrid
  have hs := (expectation_law_error_le referenceLaw simulatedLaw grid hunit).trans hsim
  calc
    _ ≤ |estimate - expectation simulatedLaw grid| +
      |expectation simulatedLaw grid - expectation referenceLaw reference| := abs_sub_le _ _ _
    _ ≤ |estimate - expectation simulatedLaw grid| +
      (|expectation simulatedLaw grid - expectation referenceLaw grid| +
        |expectation referenceLaw grid - expectation referenceLaw reference|) :=
          add_le_add le_rfl (abs_sub_le _ _ _)
    _ ≤ readoutError + (simulationError + gridError) := add_le_add hreadout (add_le_add hs hg)
    _ = _ := by ring

/-- For the particle moment, the three errors are the scalar grid error times the
moment order, the simulation-law error, and one half of the phase error. The phase
correspondence and phase estimator accuracy enter as premises. -/
theorem particle_readout_total_error_le {Grid : Type*} {n : ℕ} [Fintype Grid]
    (referenceLaw simulatedLaw : Configuration Grid n → ℝ) (reference grid : Grid → ℝ) (power : ℕ)
    (phase estimate scalarError simulationError phaseError : ℝ) (hn : 0 < n)
    (hnorm : ∑ c, referenceLaw c = 1) (hmass : ∀ c, 0 ≤ referenceLaw c)
    (href : ∀ a, |reference a| ≤ 1) (hgrid : ∀ a, |grid a| ≤ 1)
    (hscalar : ∀ a, |grid a - reference a| ≤ scalarError)
    (hsim : (∑ c, |simulatedLaw c - referenceLaw c|) ≤ simulationError)
    (hphase : Real.cos (phase / 2) = expectation simulatedLaw (particleMoment grid power))
    (hestimate : |estimate - phase| ≤ phaseError) :
    |Real.cos (estimate / 2) - expectation referenceLaw (particleMoment reference power)| ≤
      (power : ℝ) * scalarError + simulationError + phaseError / 2 := by
  refine total_moment_error_le referenceLaw simulatedLaw (particleMoment reference power)
    (particleMoment grid power) _ _ _ _ hnorm hmass ?_ ?_ hsim ?_
  · intro c
    exact particle_moment_grid_error_le reference grid power c scalarError hn href hgrid hscalar
  · intro c
    exact particle_moment_abs_le_one grid power c hn hgrid
  · rw [← hphase]
    exact (phase_readout_error_le phase estimate).trans (div_le_div_of_nonneg_right hestimate (by norm_num))

end Qatlib.Papers.MixingXu18
