/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical.SmoothReadout
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Quantitative passage to a uniform degree and range budget

Adiabatic optimization without local minima, after Jarret and Jordan,
arXiv:1405.7552v2.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical

open Matrix Filter Set Qatlib.Papers.AdiabNoLocMin14.MainResults
open Qatlib.Papers.UnstrRandom10.MainResults Qatlib.Papers.UnstrRandom10.MainResults.Physical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {W u v w f g ψ : V → ℝ} {a b c d E F s t : ℝ} {x y z : V}


namespace Runtime

open Qatlib.Papers.SwitchAdiab12.MainResults Spectral
open Qatlib.Papers.AdiabVsAnn02.MainResults.LinearEvolution
open scoped Matrix.Norms.L2Operator
variable {T ε g M : ℝ}

namespace Smooth

open Qatlib.Papers.SwitchAdiab12.MainResults.Interpolation

open scoped Topology

/-- A sufficiently large inverse gap makes the explicit failure probability small. -/
theorem cutoff (he : 0 < ε) :
    ∃ r : ℝ, ∀ z ≥ r, (tolerance z⁻¹)^2 < ε := by
  have ht : Tendsto (fun z : ℝ => (tolerance z⁻¹)^2) atTop (𝓝 0) := by
    simpa only [zero_pow (by decide : (2:ℕ) ≠ 0),Function.comp_def] using
      (tolerance_limit.comp tendsto_inv_atTop_nhdsGT_zero).pow 2
  exact eventually_atTop.1 (ht.eventually (gt_mem_nhds he))

/-- Once N dominates c, a normalized inverse gap between N and cN²
has logarithm no larger than three times the size logarithm. -/
theorem log_size {N c z : ℝ} (hN : 1 ≤ N) (hc : c ≤ N) (hl : N ≤ z)
    (hu : z ≤ c*N^2) : |Real.log z| ≤ 3*Real.log N := by
  have hz : 0 < z := by linarith
  rw [abs_of_nonneg (Real.log_nonneg (by linarith))]
  have hh : z ≤ N^3 :=
    hu.trans ((mul_le_mul_of_nonneg_right hc (sq_nonneg N)).trans_eq (by ring))
  simpa using Real.log_le_log hz hh

/-- A single finite cutoff works for all graphs of bounded degree and range. -/
theorem uniform_price {N c U S : ℝ} (hN : 1 ≤ N) (hc : c ≤ N) (hU : 1 ≤ U)
    (hl : N ≤ U*S) (hu : U*S ≤ c*N^2) :
    factor*U*S^2*|Real.log (U*S)|^(12:ℕ) ≤
      (factor*c^2*3^12)*N^4*Real.log N^(12:ℕ) := by
  have hz : 0 ≤ U*S := by linarith
  have hf := factor_pos
  have hs : U*S^2 ≤ (c*N^2)^2 := by
    apply le_trans _ (pow_le_pow_left₀ hz hu 2)
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
  have ht := log_size hN hc hl hu
  have hb := mul_le_mul (mul_le_mul_of_nonneg_left hs hf.le)
    (pow_le_pow_left₀ (abs_nonneg _) ht 12) (by positivity) (by positivity)
  rw [← mul_assoc factor U] at hb
  exact hb.trans_eq (by ring)

variable [Nontrivial V]

omit [DecidableEq V] in
/-- On bounded instances the normalized inverse-gap certificate lies between N and 432 C⁴ N². -/
theorem size_bounds (hc : G.Connected) (hx : AtLeast W x 1)
    (hk : (G.maxDegree:ℝ) ≤ M) (hw : width W ≤ M) :
    1 ≤ units G W ∧
    (Fintype.card V:ℝ) ≤ units G W*scale G W ∧
    units G W*scale G W ≤ (432*M^4)*(Fintype.card V:ℝ)^2 := by
  have hn : 1 ≤ (Fintype.card V:ℝ) := by exact_mod_cast (Fintype.one_lt_card (α := V)).le
  have hd := degree_one hc
  have hb := lower_width hx
  have hm : 1 ≤ M := by linarith
  have hh : 1 ≤ units G W := by rw [units]; linarith
  have hu : units G W ≤ 3*M := by rw [units]; linarith
  have hv : 1 ≤ 144*(G.maxDegree:ℝ)^2*width W := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hd)) hb
  refine ⟨hh,?_,?_⟩
  · have h : 1 ≤ units G W*(144*(G.maxDegree:ℝ)^2*width W) :=
      one_le_mul_of_one_le_of_one_le hh hv
    rw [scale,← mul_assoc (units G W)]
    exact le_trans (by nlinarith : (Fintype.card V:ℝ) ≤ (Fintype.card V:ℝ)^2)
      (le_mul_of_one_le_left (sq_nonneg _) h)
  · have hs : 0 ≤ width W := by linarith
    have ht := mul_le_mul hu
      (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hk 2)
        (by norm_num : (0:ℝ) ≤ 144)) hw hs (by positivity)) (by positivity) (by positivity)
    rw [scale,← mul_assoc (units G W)]
    exact mul_le_mul_of_nonneg_right (ht.trans_eq (by ring)) (sq_nonneg _)

end Smooth

end Runtime

end Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical
