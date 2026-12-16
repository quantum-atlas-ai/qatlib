/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Dynamics.Products.TrotterFormula.MatrixLog.BCHConvergence
public import Qatlib.Papers.CommutLCHS26.MainResults.BCHFormal
public import Qatlib.Papers.CommutLCHS26.MainResults.PerturbationDyson
public import Mathlib.Analysis.Analytic.ChangeOrigin

@[expose] public section

/-!
# Convergence of matrix BCH logarithms

This module evaluates matrix power series and proves multiplication, exponential, and logarithm
identities under norm-summability hypotheses. For an exponential word `ws`, the condition `‖z‖ *
suzukiMass ws < log 2` ensures convergence and analyticity of its logarithm and recovers the
product by exponentiation, providing analytic foundations for [AftabAnTrivisa2026].

For palindromic words of skew-adjoint matrices, the logarithm at controlled real times is
skew-adjoint. The construction `strangPerturbation` expresses repeated Strang steps as one
perturbed exponential, with a finite Dyson expansion and a factorial remainder bound.

## Main statements

* `exp_word_log`: Under `‖z‖ * suzukiMass ws < log 2`, exponentiating the evaluated formal word
  logarithm recovers the ordered exponential product.
* `word_log_analyticAt`: The evaluated word logarithm is complex analytic at every `z`
  satisfying `‖z‖ * suzukiMass ws < log 2`.
* `strang_repetitions_eq_exp`: Under the stated strict mass bound, the `q` repeated Strang steps
  equal the exponential of `t • (X + Y) + strangPerturbation X Y q t`.
* `strang_perturbation_expansion`: For skew-adjoint generators under the stated mass bound and
  `p > 0`, repeated Strang steps have the displayed finite Dyson expansion with remainder norm
  at most `‖strangPerturbation X Y q t‖^p / p!`.

## References

* [Aftab et al., 2026][AftabAnTrivisa2026]
-/

set_option backward.isDefEq.respectTransparency false

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.CommutLCHS26.MainResults.BCHConvergence

open Matrix
open scoped BigOperators Matrix.Norms.L2Operator NNReal ENNReal
open BCHFormal SubdivisionPolynomial
open Qatlib.Concepts.TrotterFormula.SuzukiFourth

variable {I : Type} [Fintype I] [DecidableEq I]
local instance : NormedAlgebra ℚ (Matrix I I ℂ) := .restrictScalars ℚ ℝ _
section Analytic

local instance (n : ℕ) : Norm (ContinuousMultilinearMap ℂ (fun _ : Fin n => ℂ) (Matrix I I ℂ)) :=
  ContinuousMultilinearMap.hasOpNorm'

/-- The formal multilinear series associated with the logarithm coefficients of the exponential
word. -/
def analyticSeries (ws : List (Matrix I I ℂ)) : FormalMultilinearSeries ℂ ℂ (Matrix I I ℂ) :=
  fun n => ContinuousMultilinearMap.mkPiRing ℂ (Fin n) (logCoefficient (wordSeries ws) n)

/-- The sum function of `analyticSeries ws` equals evaluation of the formal word logarithm. -/
theorem analyticSeries_sum (ws : List (Matrix I I ℂ)) :
    (analyticSeries ws).sum = evaluate (logSeries (wordSeries ws)) := by
  funext z
  apply tsum_congr
  intro n
  simp only [analyticSeries, ContinuousMultilinearMap.mkPiRing_apply,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, scaled, logSeries,
    PowerSeries.coeff_mk]

/-- Summability of the radius-weighted logarithm coefficient norms gives that radius as a lower
bound for `analyticSeries ws`. -/
theorem analyticSeries_radius_of_summable (ws : List (Matrix I I ℂ)) (r : ℝ≥0)
    (hs : Summable fun n => (r : ℝ) ^ n * ‖logCoefficient (wordSeries ws) n‖) :
    (r : ℝ≥0∞) ≤ (analyticSeries ws).radius := by
  have hc (n : ℕ) : ‖analyticSeries ws n‖ = ‖logCoefficient (wordSeries ws) n‖ :=
    ContinuousMultilinearMap.norm_mkPiRing _
  apply FormalMultilinearSeries.le_radius_of_summable_norm
  apply hs.congr
  intro n
  calc
    _ = (r : ℝ) ^ n * ‖analyticSeries ws n‖ :=
      congrArg (fun v : ℝ => (r : ℝ) ^ n * v) (hc n).symm
    _ = _ := mul_comm _ _

/-- If `r * suzukiMass ws < log 2`, the radius of the formal multilinear logarithm series is at
least `r`. -/
theorem analyticSeries_radius (ws : List (Matrix I I ℂ)) (r : ℝ≥0)
    (hr : (r : ℝ) * suzukiMass ws < Real.log 2) :
    (r : ℝ≥0∞) ≤ (analyticSeries ws).radius := by
  have hrz : ‖((r : ℝ) : ℂ)‖ = (r : ℝ) := by
    exact (Complex.norm_real (r : ℝ)).trans (Real.norm_of_nonneg r.2)
  have hs := word_log_norm_summable ws ((r : ℝ) : ℂ) (by rw [hrz]; exact hr)
  apply analyticSeries_radius_of_summable ws r
  simpa only [scaled, logSeries, PowerSeries.coeff_mk, norm_smul, norm_pow, hrz] using! hs

/-- The evaluated word logarithm is complex analytic at every `z` satisfying `‖z‖ * suzukiMass
ws < log 2`. -/
theorem word_log_analyticAt (ws : List (Matrix I I ℂ)) (z : ℂ)
    (hz : ‖z‖ * suzukiMass ws < Real.log 2) :
    AnalyticAt ℂ (evaluate (logSeries (wordSeries ws))) z := by
  let d := (Real.log 2 - ‖z‖ * suzukiMass ws) / (2 * (suzukiMass ws + 1))
  have hm : 0 ≤ suzukiMass ws := by
    apply List.sum_nonneg
    intro r hr
    rcases List.mem_map.mp hr with ⟨X, _, rfl⟩
    exact norm_nonneg _
  have hd : 0 < d := div_pos (sub_pos.mpr hz) (by positivity)
  have he : d * (2 * (suzukiMass ws + 1)) = Real.log 2 - ‖z‖ * suzukiMass ws := by
    dsimp only [d]
    exact div_mul_cancel₀ _ (by positivity)
  let r : ℝ≥0 := ⟨‖z‖ + d, by positivity⟩
  have hr : (r : ℝ) * suzukiMass ws < Real.log 2 := by
    change (‖z‖ + d) * suzukiMass ws < Real.log 2
    nlinarith
  have hmem : z ∈ Metric.eball (0 : ℂ) (analyticSeries ws).radius := by
    apply lt_of_lt_of_le _ (analyticSeries_radius ws r hr)
    rw [edist_dist, dist_zero_right, ENNReal.ofReal_lt_coe_iff (norm_nonneg z)]
    change ‖z‖ < ‖z‖ + d
    linarith
  have ha := (analyticSeries ws).analyticOnNhd z hmem
  exact (analyticSeries_sum ws) ▸ ha

end Analytic

/-- For a palindromic word of skew-adjoint generators and real `t` satisfying the strict `log 2`
mass bound, the logarithm series is norm-summable and its sum is skew-adjoint. -/
theorem real_word_log_skew (ws : List (Matrix I I ℂ)) (hws : ws.reverse = ws)
    (hskew : ∀ X ∈ ws, Xᴴ = -X) (t : ℝ)
    (ht : |t| * suzukiMass ws < Real.log 2) :
    (Summable fun n => ‖scaled (logSeries (wordSeries ws)) (t : ℂ) n‖) ∧
    (evaluate (logSeries (wordSeries ws)) (t : ℂ))ᴴ =
      -evaluate (logSeries (wordSeries ws)) (t : ℂ) := by
  refine ⟨word_log_norm_summable ws (t : ℂ) (by
    simpa only [Complex.norm_real, Real.norm_eq_abs] using! ht), ?_⟩
  have hs (n : ℕ) : (scaled (logSeries (wordSeries ws)) (t : ℂ) n)ᴴ =
      -scaled (logSeries (wordSeries ws)) (t : ℂ) n := by
    simp only [scaled, logSeries, PowerSeries.coeff_mk, ← Complex.ofReal_pow,
      Complex.coe_smul, Matrix.conjTranspose_smul, star_trivial,
      symmetric_logCoefficient_skew ws hws hskew, smul_neg]
  simp only [evaluate, Matrix.conjTranspose_tsum, hs, tsum_neg]

/-- The difference between `q` times the Strang logarithm evaluated at `t / q` and the target
generator `t • (X + Y)`. -/
def strangPerturbation (X Y : Matrix I I ℂ) (q : ℕ) (t : ℝ) : Matrix I I ℂ :=
  (q : ℝ) • evaluate (logSeries (strangSeries X Y)) ((t / q : ℝ) : ℂ) - t • (X + Y)

/-- For skew-adjoint `X` and `Y`, the Strang perturbation is skew-adjoint under the stated
strict mass bound at `t / q`. -/
theorem strangPerturbation_skew (X Y : Matrix I I ℂ)
    (hX : Xᴴ = -X) (hY : Yᴴ = -Y) (q : ℕ) (t : ℝ)
    (ht : |t / q| * suzukiMass [(1 / 2 : ℝ) • X, Y, (1 / 2 : ℝ) • X] < Real.log 2) :
    (strangPerturbation X Y q t)ᴴ = -strangPerturbation X Y q t := by
  have hs := real_word_log_skew [(1 / 2 : ℝ) • X, Y, (1 / 2 : ℝ) • X] rfl (by
    intro A hA
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hA
    rcases hA with rfl | rfl | rfl <;> simp [Matrix.conjTranspose_smul, hX, hY]) (t / q) ht
  have hlog := hs.2
  change (evaluate (logSeries (strangSeries X Y)) ((t / q : ℝ) : ℂ))ᴴ =
    -evaluate (logSeries (strangSeries X Y)) ((t / q : ℝ) : ℂ) at hlog
  simp only [strangPerturbation, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
    star_trivial, hlog, Matrix.conjTranspose_add, hX, hY, smul_neg, smul_add]
  abel

/-- Under the stated strict mass bound, the `q` repeated Strang steps equal the exponential of
`t • (X + Y) + strangPerturbation X Y q t`. -/
theorem strang_repetitions_eq_exp (X Y : Matrix I I ℂ) (q : ℕ) (t : ℝ)
    (ht : |t / q| * suzukiMass [(1 / 2 : ℝ) • X, Y, (1 / 2 : ℝ) • X] < Real.log 2) :
    suzukiExponentialWord [(1 / 2 : ℝ) • X, Y, (1 / 2 : ℝ) • X] (t / q) ^ q =
      NormedSpace.exp (t • (X + Y) + strangPerturbation X Y q t) := by
  have he := exp_word_log [(1 / 2 : ℝ) • X, Y, (1 / 2 : ℝ) • X]
    ((t / q : ℝ) : ℂ) (by simpa only [Complex.norm_real, Real.norm_eq_abs] using! ht)
  have hw : complexWord [(1 / 2 : ℝ) • X, Y, (1 / 2 : ℝ) • X] ((t / q : ℝ) : ℂ) =
      suzukiExponentialWord [(1 / 2 : ℝ) • X, Y, (1 / 2 : ℝ) • X] (t / q) := by
    simp only [complexWord, suzukiExponentialWord, Complex.coe_smul]
  rw [hw] at he
  calc
    _ = NormedSpace.exp (evaluate (logSeries (strangSeries X Y)) ((t / q : ℝ) : ℂ)) ^ q := by
      exact (congrArg (fun A : Matrix I I ℂ => A ^ q) he).symm
    _ = NormedSpace.exp (q • evaluate (logSeries (strangSeries X Y)) ((t / q : ℝ) : ℂ)) :=
      (NormedSpace.exp_nsmul q _).symm
    _ = _ := by
      congr 1
      rw [← Nat.cast_smul_eq_nsmul ℝ]
      simp only [strangPerturbation]
      abel

/-- For skew-adjoint generators under the stated mass bound and `p > 0`, repeated Strang steps
have the displayed finite Dyson expansion with remainder norm at most `‖strangPerturbation X
Y q t‖^p / p!`. -/
theorem strang_perturbation_expansion (X Y : Matrix I I ℂ)
    (hX : Xᴴ = -X) (hY : Yᴴ = -Y) (q : ℕ) (t : ℝ)
    (ht : |t / q| * suzukiMass [(1 / 2 : ℝ) • X, Y, (1 / 2 : ℝ) • X] < Real.log 2)
    (p : ℕ) (hp : 0 < p) :
    let A := t • (X + Y)
    let B := strangPerturbation X Y q t
    suzukiExponentialWord [(1 / 2 : ℝ) • X, Y, (1 / 2 : ℝ) • X] (t / q) ^ q =
      NormedSpace.exp A + (∑ j ∈ Finset.range (p - 1), PerturbationDyson.term A B (j + 1) 1) +
        PerturbationDyson.remainder A B p 1 ∧
      ‖PerturbationDyson.remainder A B p 1‖ ≤ ‖B‖ ^ p / (p.factorial : ℝ) := by
  have hA : (t • (X + Y))ᴴ = -(t • (X + Y)) := by
    simp only [Matrix.conjTranspose_smul, star_trivial, Matrix.conjTranspose_add, hX, hY,
      smul_add, smul_neg]
    abel
  have h := PerturbationDyson.unit_interval_expansion (t • (X + Y))
    (strangPerturbation X Y q t) hA (strangPerturbation_skew X Y hX hY q t ht) p hp
  (try dsimp only)
  rw [← strang_repetitions_eq_exp X Y q t ht] at h
  exact h

end Qatlib.Papers.CommutLCHS26.MainResults.BCHConvergence
