/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Partition estimates for Gibbs cooling

For [ChakrabartiEtAl2019VolEst], Lemmas 4.2 and 4.6
([arXiv v3](https://arxiv.org/abs/1908.03903v3)), the partition function integrates
an exponential of the height over a common reference measure. The square-root overlap
and the density-ratio second moment are evaluated by shifting inverse temperatures.
The cooling bound assumes concavity of the logarithm of the dimension-scaled partition
function. The geometric theorem that supplies this concavity for the pencil is external.
-/

@[expose] public section

open MeasureTheory

namespace Qatlib.Papers.ConvexVolEst19.GibbsCooling

variable {X : Type*} [MeasurableSpace X]

/-- The unnormalized Gibbs mass at inverse temperature `a`. -/
noncomputable def partition (μ : Measure X) (height : X → ℝ) (a : ℝ) : ℝ :=
  ∫ x, Real.exp (-a * height x) ∂μ

/-- The Gibbs density with respect to the common reference measure. -/
noncomputable def gibbsDensity (μ : Measure X) (height : X → ℝ) (a : ℝ) (x : X) : ℝ :=
  Real.exp (-a * height x) / partition μ height a

/-- The overlap of two square-root Gibbs densities is the midpoint partition value divided
by the geometric mean of their normalizers, as in equation (4.14). -/
theorem gibbs_overlap_eq (μ : Measure X) (height : X → ℝ) (a b : ℝ)
    (ha : 0 < partition μ height a) (hb : 0 < partition μ height b) :
    (∫ x, Real.sqrt (gibbsDensity μ height a x) * Real.sqrt (gibbsDensity μ height b x) ∂μ) =
      partition μ height ((a + b) / 2) /
        (Real.sqrt (partition μ height a) * Real.sqrt (partition μ height b)) := by
  rw [partition, ← integral_div]
  apply integral_congr_ae
  filter_upwards with x
  rw [gibbsDensity, gibbsDensity, Real.sqrt_div' _ ha.le,
    Real.sqrt_div' _ hb.le, div_mul_div_comm, ← Real.exp_half, ← Real.exp_half,
    ← Real.exp_add]
  congr 2
  ring

/-- The second moment of the Gibbs likelihood ratio under the old density is the shifted
partition quotient of equation (4.43). -/
theorem gibbs_ratio_second_moment_eq (μ : Measure X) (height : X → ℝ) (a b : ℝ)
    (ha : 0 < partition μ height a) (hb : 0 < partition μ height b) :
    (∫ x, gibbsDensity μ height b x ^ 2 / gibbsDensity μ height a x ∂μ) =
      partition μ height (2 * b - a) * partition μ height a / partition μ height b ^ 2 := by
  rw [partition, ← integral_mul_const, ← integral_div]
  apply integral_congr_ae
  filter_upwards with x
  rw [gibbsDensity, gibbsDensity, div_pow, ← Real.exp_nat_mul]
  have he : Real.exp (-(2 * b - a) * height x) * Real.exp (-a * height x) =
      Real.exp ((2 : ℕ) * (-b * height x)) := by rw [← Real.exp_add]; congr 1; push_cast; ring
  rw [← he]
  field_simp [(Real.exp_pos (-a * height x)).ne', ha.ne', hb.ne']

/-- For dimensions `d ≤ n + 1` and `n ≥ 16`, a cooling step from `a` to
`a * (1 - 1/√n)` has Gibbs likelihood-ratio second moment bounded uniformly by `exp 3`.
The dimension-scaled log-partition function must be concave on positive temperatures. -/
theorem cooling_ratio_second_moment_le (μ : Measure X) (height : X → ℝ)
    (d n : ℕ) (hn : 16 ≤ n) (hd : d ≤ n + 1)
    (hpos : ∀ a > 0, 0 < partition μ height a)
    (hconc : ConcaveOn ℝ (Set.Ioi 0)
      (fun a => Real.log (a ^ d * partition μ height a)))
    (a : ℝ) (ha : 0 < a) :
    let b := a * (1 - 1 / Real.sqrt n)
    (∫ x, gibbsDensity μ height b x ^ 2 / gibbsDensity μ height a x ∂μ) ≤ Real.exp 3 := by
  let s : ℝ := 1 / Real.sqrt n
  let b := a * (1 - s)
  let c := 2 * b - a
  change (∫ x, gibbsDensity μ height b x ^ 2 / gibbsDensity μ height a x ∂μ) ≤ _
  have hnR : (16 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : 0 < (n : ℝ) := by linarith
  have hsqrt : 4 ≤ Real.sqrt n := (Real.le_sqrt (by norm_num) hnpos.le).2 (by linarith)
  have hs : 0 ≤ s := by dsimp [s]; positivity
  have hsq : s ^ 2 = 1 / (n : ℝ) := by dsimp [s]; rw [div_pow, one_pow, Real.sq_sqrt hnpos.le]
  have hsle : s ≤ 1 / 4 := by
    dsimp [s]
    apply (div_le_iff₀ (by positivity)).2
    linarith
  have hc_eq : c = a * (1 - 2 * s) := by dsimp [c, b]; ring
  have hb : 0 < b := mul_pos ha (by linarith)
  have hc : 0 < c := hc_eq.symm ▸ mul_pos ha (by linarith)
  rw [gibbs_ratio_second_moment_eq μ height a b (hpos a ha) (hpos b hb)]
  let F : ℝ → ℝ := fun t => t ^ d * partition μ height t
  have hF (t : ℝ) (ht : 0 < t) : 0 < F t := mul_pos (pow_pos ht _) (hpos t ht)
  unfold ConcaveOn at hconc
  obtain ⟨_, hconcave⟩ := hconc
  have hm := hconcave (x := c) (y := a) hc ha
    (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
  simp only [smul_eq_mul] at hm
  rw [show 1 / 2 * c + 1 / 2 * a = b by dsimp [c]; ring] at hm
  change 1 / 2 * Real.log (F c) + 1 / 2 * Real.log (F a) ≤ Real.log (F b) at hm
  have hmid : F c * F a ≤ F b ^ 2 := by
    have hlog : Real.log (F c) + Real.log (F a) ≤ 2 * Real.log (F b) := by linarith
    simpa only [Real.exp_add, two_mul, Real.exp_log (hF c hc), Real.exp_log (hF a ha),
      Real.exp_log (hF b hb), pow_two] using Real.exp_le_exp.mpr hlog
  have hratio : partition μ height c * partition μ height a / partition μ height b ^ 2 ≤
      (b ^ 2 / (c * a)) ^ d := by
    rw [div_pow, mul_pow c a d, ← pow_mul, Nat.mul_comm 2 d, pow_mul]
    apply (div_le_div_iff₀ (pow_pos (hpos b hb) 2)
      (mul_pos (pow_pos hc d) (pow_pos ha d))).2
    simpa only [F, mul_pow, mul_assoc, mul_left_comm, mul_comm] using hmid
  change partition μ height c * partition μ height a / partition μ height b ^ 2 ≤ _
  apply hratio.trans
  have hden : 0 < 1 - 2 * s := by linarith
  have hbase : b ^ 2 / (c * a) = 1 + s ^ 2 / (1 - 2 * s) := by
    rw [hc_eq]
    dsimp only [b]
    rw [mul_pow, show a * (1 - 2 * s) * a = a ^ 2 * (1 - 2 * s) by ring,
      mul_div_mul_left _ _ (pow_ne_zero _ ha.ne')]
    apply (div_eq_iff hden.ne').2
    rw [add_mul, div_mul_cancel₀ _ hden.ne']
    ring
  rw [hbase]
  have hstep : s ^ 2 / (1 - 2 * s) ≤ 2 / (n : ℝ) := by
    rw [hsq, div_div]
    apply (div_le_div_iff₀ (mul_pos hnpos hden) hnpos).2
    nlinarith [mul_nonneg hnpos.le (show 0 ≤ 1 - 4 * s by linarith)]
  have hdR : (d : ℝ) ≤ n + 1 := by exact_mod_cast hd
  calc
    (1 + s ^ 2 / (1 - 2 * s)) ^ d ≤ (1 + 2 / (n : ℝ)) ^ d := by
      exact pow_le_pow_left₀ (by positivity) (by linarith) _
    _ ≤ Real.exp (2 / (n : ℝ)) ^ d :=
      pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (2 / (n : ℝ))]) _
    _ ≤ Real.exp 3 := by
      rw [← Real.exp_nat_mul]
      apply Real.exp_le_exp.mpr
      rw [← mul_div_assoc]
      exact (div_le_iff₀ hnpos).2 (by linarith)

end Qatlib.Papers.ConvexVolEst19.GibbsCooling
