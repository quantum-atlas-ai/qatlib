/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Critical.Grid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Uniform and interior estimates for the transverse drift
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Critical

open Real Coherent Tunneling Matrix Finset BushGap
variable {n i j k : ℕ} {s t u v : ℝ}

open Filter
open scoped Topology
variable {l : Filter ℕ} {U : Ultrafilter ℕ} {a b r h d z p ε δ : ℝ}
  {S : ℕ → ℝ} {I J : ℕ → ℕ}
variable {w y : ℝ}

/-- The signed gradient of the transverse edge length. -/
def drift (n i : ℕ) := |prevEdge n i-edge n i|

/-- Defect of the arithmetic mean of the two edge lengths. -/
def deficit (n i : ℕ) := middle n i-(prevEdge n i+edge n i)/2

/-- The drift times the sum of the lengths is at most the size. -/
theorem drift_product (hi : i ≤ n) :
    drift n i*(prevEdge n i+edge n i) ≤ N n := by
  have ha : 0 ≤ prevEdge n i := sqrt_nonneg _
  have hb : 0 ≤ edge n i := sqrt_nonneg _
  rw [drift,← abs_of_nonneg (add_nonneg ha hb),← abs_mul,mul_comm,← sq_sub_sq]
  exact (link_moments hi).2

/-- The drift can grow at most as the square root of the size at the boundary. -/
theorem drift_square (hi : i ≤ n) : drift n i^2 ≤ N n := by
  have ha : 0 ≤ prevEdge n i := sqrt_nonneg _
  have hb : 0 ≤ edge n i := sqrt_nonneg _
  have hh : drift n i ≤ prevEdge n i+edge n i := abs_le.mpr
    ⟨by linarith only [ha],by linarith only [hb]⟩
  rw [sq]
  exact (mul_le_mul_of_nonneg_left hh (abs_nonneg _)).trans (drift_product hi)

/-- In the interior the drift stays bounded independently of the size. -/
theorem drift_span (hn : 1 ≤ n) (hi : i ≤ n) : drift n i * span (pos n i) ≤ 1 := by
  have hh := mul_le_mul_of_nonneg_left (link_comparison hn hi).1
    (show 0 ≤ drift n i from abs_nonneg _)
  apply le_of_mul_le_mul_left _ (size_pos n)
  unfold middle at hh
  linarith only [hh,drift_product hi]

/-- Cancellation of the first-order edge corrections, including the endpoint rows. -/
theorem deficit_small (hn : 1 ≤ n) (hi : i ≤ n) :
    0 ≤ deficit n i ∧ deficit n i*N n*span (pos n i)^3 ≤ 1 := by
  have hr := span_pos (pos_range hi)
  have hb := span_le (Set.Ioo_subset_Icc_self (pos_range hi))
  have hp : 0 ≤ deficit n i := by
    rw [deficit];linarith only [(link_comparison hn hi).2]
  refine ⟨hp,?_⟩
  have he : 4*deficit n i*middle n i ≤ 1+drift n i^2 := by
    have ht := mul_nonneg hp (add_nonneg (show 0 ≤ prevEdge n i from sqrt_nonneg _)
      (show 0 ≤ edge n i from sqrt_nonneg _))
    rw [drift,sq_abs,deficit]
    unfold deficit at ht
    linarith only [(link_moments hi).1,ht]
  have hu := mul_le_mul_of_nonneg_right he (sq_nonneg (span (pos n i)))
  have hv := pow_le_one₀ (mul_nonneg (abs_nonneg _) hr.le) (drift_span hn hi) (n := 2)
  rw [mul_pow] at hv
  unfold middle at hu
  linarith only [hu,hv,pow_le_one₀ hr.le (hb.trans (by norm_num)) (n := 2)]

end Qatlib.Papers.AdiabVsAnn02.MainResults.Critical
