/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Analysis.Normed.Ring.Lemmas
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-!
# Strong pricing payoff error on finite grids

[SPDEPricingLi26], Proposition 3 of
[arXiv:2606.31076v1](https://arxiv.org/abs/2606.31076v1) combines strong errors of
the forward state, multiplicative weight, and accumulated integral. The proof below
starts with these component estimates. The grid maximum uses the finite product norm,
and the norm on each state can be the Euclidean norm. Construction of the component
schemes and their stochastic stability estimates are separate obligations.
-/

public section

open Filter MeasureTheory
open scoped ENNReal NNReal

namespace Qatlib.Papers.SPDEPricingLi26.PayoffError

/-- The grid payoff is the weighted terminal function plus the accumulated integral,
evaluated at each grid point. -/
@[expose] def gridPayoff {ι E : Type*} (G : E → ℝ) (X : ι → E)
    (φ Y : ι → ℝ) : ι → ℝ :=
  fun k => φ k * G (X k) + Y k

/-- Uniform component bounds imply a joint L² grid-maximum error bound for the price.
The grids can grow with the level. The two integral errors represent the exact-input
discretization error and the accumulated effect of using approximate inputs. The common
rate can be obtained by bounding each component by the slowest rate. -/
theorem strong_grid_payoff_error_le {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (μ : Measure Ω)
    (N : ℕ → ℕ) (G : E → ℝ) (L : ℝ≥0) (hG : LipschitzWith L G)
    (X X' : (n : ℕ) → Ω → Fin (N n + 1) → E)
    (φ φ' Y Ymid Y' : (n : ℕ) → Ω → Fin (N n + 1) → ℝ)
    (M Cx Cφ Ci Cs : ℝ≥0) (rate : ℕ → ℝ≥0)
    (hX : ∀ n, AEStronglyMeasurable (X n) μ)
    (hX' : ∀ n, AEStronglyMeasurable (X' n) μ)
    (hφ : ∀ n, AEStronglyMeasurable (φ n) μ)
    (hφ' : ∀ n, AEStronglyMeasurable (φ' n) μ)
    (hGmom : ∀ n, eLpNorm (fun ω k => G (X n ω k)) 4 μ ≤ M)
    (hφmom : ∀ n, eLpNorm (φ' n) 4 μ ≤ M)
    (hxerr : ∀ n, eLpNorm (X n - X' n) 4 μ ≤ Cx * (rate n : ℝ≥0∞))
    (hφerr : ∀ n, eLpNorm (φ n - φ' n) 4 μ ≤ Cφ * (rate n : ℝ≥0∞))
    (hierr : ∀ n, eLpNorm (Y n - Ymid n) 2 μ ≤ Ci * (rate n : ℝ≥0∞))
    (hserr : ∀ n, eLpNorm (Ymid n - Y' n) 2 μ ≤ Cs * (rate n : ℝ≥0∞)) :
    ∀ n, eLpNorm (fun ω =>
        gridPayoff G (X n ω) (φ n ω) (Y n ω) -
        gridPayoff G (X' n ω) (φ' n ω) (Y' n ω)) 2 μ ≤
      (Cφ * M + M * L * Cx + Ci + Cs) * (rate n : ℝ≥0∞) := by
  intro n
  let payoff (x : Fin (N n + 1) → E) : Fin (N n + 1) → ℝ := fun k => G (x k)
  have hpay : LipschitzWith L payoff := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    refine (dist_pi_le_iff (by positivity)).2 fun k => ?_
    exact (hG.dist_le_mul (x k) (y k)).trans
      (mul_le_mul_of_nonneg_left (dist_le_pi_dist x y k) L.2)
  let g : Ω → Fin (N n + 1) → ℝ := payoff ∘ X n
  let g' : Ω → Fin (N n + 1) → ℝ := payoff ∘ X' n
  have hg : AEStronglyMeasurable g μ := hpay.continuous.comp_aestronglyMeasurable (hX n)
  have hg' : AEStronglyMeasurable g' μ := hpay.continuous.comp_aestronglyMeasurable (hX' n)
  have hdiff : eLpNorm (g - g') 4 μ ≤ (L : ℝ≥0∞) * eLpNorm (X n - X' n) 4 μ := by
    calc
      _ ≤ eLpNorm ((L : ℝ) • (X n - X' n)) 4 μ := by
        apply eLpNorm_mono (hg.sub hg')
        intro ω
        simpa [g, g', dist_eq_norm, norm_smul, Real.norm_of_nonneg L.2] using
          hpay.dist_le_mul (X n ω) (X' n ω)
      _ = _ := by rw [eLpNorm_const_smul]; simp
  let : ENNReal.HolderTriple 4 4 2 := ⟨by
    have hfour : (4 : ℝ≥0∞) = 2 * 2 := by norm_num
    rw [hfour, ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by simp))]
    simpa only [div_eq_mul_inv] using ENNReal.add_halves ((2 : ℝ≥0∞)⁻¹)⟩
  have holder (f h : Ω → Fin (N n + 1) → ℝ)
      (hf : AEStronglyMeasurable f μ) (hh : AEStronglyMeasurable h μ) :
      eLpNorm (f * h) 2 μ ≤ eLpNorm f 4 μ * eLpNorm h 4 μ := by
    change eLpNorm (fun ω => f ω * h ω) 2 μ ≤ _
    simpa using eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm
      (· * ·) 1 continuous_mul hf hh (Eventually.of_forall fun ω => by
        simpa using norm_mul_le (f ω) (h ω))
  let A := (φ n - φ' n) * g
  let B := φ' n * (g - g')
  let D := Y n - Ymid n
  let S := Ymid n - Y' n
  have hsplit : (fun ω =>
        gridPayoff G (X n ω) (φ n ω) (Y n ω) -
        gridPayoff G (X' n ω) (φ' n ω) (Y' n ω)) = A + B + D + S := by
    funext ω k
    dsimp [gridPayoff, A, B, D, S, g, g', payoff]
    ring
  rw [hsplit]
  have ht : (1 : ℝ≥0∞) ≤ 2 := by norm_num
  calc
    _ ≤ eLpNorm (A + B + D) 2 μ + eLpNorm S 2 μ := eLpNorm_add_le ht
    _ ≤ (eLpNorm (A + B) 2 μ + eLpNorm D 2 μ) + eLpNorm S 2 μ :=
      add_le_add (eLpNorm_add_le ht) le_rfl
    _ ≤ eLpNorm A 2 μ + eLpNorm B 2 μ + eLpNorm D 2 μ + eLpNorm S 2 μ :=
      add_le_add (add_le_add (eLpNorm_add_le ht) le_rfl) le_rfl
    _ ≤ (Cφ * (rate n : ℝ≥0∞)) * M + M * (L * (Cx * (rate n : ℝ≥0∞))) +
        Ci * (rate n : ℝ≥0∞) + Cs * (rate n : ℝ≥0∞) :=
      add_le_add (add_le_add (add_le_add
        ((holder _ _ ((hφ n).sub (hφ' n)) hg).trans (mul_le_mul' (hφerr n) (hGmom n)))
        ((holder _ _ (hφ' n) (hg.sub hg')).trans
          (mul_le_mul' (hφmom n) (hdiff.trans (mul_le_mul_right (hxerr n) ↑L)))))
        (hierr n)) (hserr n)
    _ = _ := by ring

end Qatlib.Papers.SPDEPricingLi26.PayoffError
