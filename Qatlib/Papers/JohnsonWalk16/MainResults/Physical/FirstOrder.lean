/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.JohnsonWalk16.MainResults.Physical.Inverse
public import Qatlib.Papers.JohnsonWalk16.MainResults.Physical.Conversion
public import Qatlib.Papers.JohnsonWalk16.MainResults.Physical.Limits
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Failure of the first-order estimate at every measurement time

We study the continuous-time search of [Wong2016].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.JohnsonWalk16.MainResults.Physical

open Qatlib.Papers.JohnsonWalk16.GraphSearch
open Qatlib.Foundations.WalkReduction
open Matrix Filter Set Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
variable {n : ℕ} {v w : JohnsonVertex n 3} {t γ E β δ ε a b : ℝ}

/-- The rate selected by the old leading diagonal in Section 2.3. -/
def crude (n : ℕ) := 1/(3*(n:ℝ))

/-- The two-term scale is missed by a growing factor. -/
theorem crude_error (hn : 6 ≤ n) : offset n (crude n) = 7*Real.sqrt n/6 := by
  have hp : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  rw [offset,crude,CubicSpectrum.gammaC,← sub_sub,sub_self,zero_sub,abs_neg,
    abs_of_pos (by positivity : 0 < 7/(6*(n:ℝ)^2))]
  field_simp

/-- More directly, the relative mismatch is bounded below by one over n. -/
theorem crude_relative (hn : 6 ≤ n) : 1/(n:ℝ) ≤ |crude n / refRate n - 1| := by
  have hp : (6:ℝ) ≤ n := by exact_mod_cast hn
  have ha : (0:ℝ) < n := by linarith
  have hm := mass_pos n
  have hN : (n.choose 3:ℝ) = (n:ℝ)*(n-1)*(n-2)/6 := by
    linarith only [three_count (n:=n) (by omega)]
  refine le_trans ?_ (neg_le_abs _)
  rw [crude,refRate,hN,div_div_eq_mul_div]
  field_simp
  unfold mass
  nlinarith only [ha,hp,sq_nonneg ((n:ℝ)-6)]

/-- Scaling by the square root of the graph size now gives an unbounded error. -/
theorem crude_miss (hn : 6 ≤ n) : Real.sqrt n/4 ≤ detuning n (crude n) := by
  have h : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  unfold detuning
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (crude_relative hn) (Real.sqrt_nonneg _))
  field_simp
  linarith only [(count_scale hn).1]

/-- A bound valid at every time. In particular, adding time does not
salvage the leading estimate. -/
theorem crude_amplitude (hn : 16 ≤ n) (w : JohnsonVertex n 3) (t : ℝ) :
    ‖outputState w (crude n) t w‖ ≤ 17*ρ n := by
  have hx : 6 ≤ n := by omega
  have ha := obstruction hx w (crude n) t
  have hb := crude_miss hx
  have hc := (overlap_bounds hn).2
  have hp := rho_pos (m:=n) (by omega)
  have h : 0 < Real.sqrt (n:ℝ) := by positivity
  by_cases hs : ‖outputState w (crude n) t w‖ ≤ ρ (n.choose 3)
  · linarith
  have he := (mul_le_mul_of_nonneg_right hb (sub_nonneg.mpr (le_of_not_ge hs))).trans ha
  have hh := mul_le_mul_of_nonneg_left he hp.le
  have hr : ρ n * Real.sqrt n = 1 := inv_mul_cancel₀ h.ne'
  rw [← mul_assoc,← mul_div_assoc,hr] at hh
  linarith

/-- For any family of times and marks, the old rate gives asymptotically zero success. -/
theorem crude_fails {p time : ℕ → ℝ} (h : samples p crude time) :
    Tendsto p atTop (𝓝 0) := by
  have hup : Tendsto (fun n => (17*ρ n)^2) atTop (𝓝 0) := by
    simpa using (rho_limit.const_mul 17).pow 2
  apply squeeze_zero' _ _ hup
  · filter_upwards [h] with n hn
    obtain ⟨w,hw⟩ := hn
    rw [hw,hit]
    exact sq_nonneg _
  filter_upwards [h,eventually_ge_atTop 16] with n hn hl
  obtain ⟨w,hw⟩ := hn
  rw [hw]
  exact pow_le_pow_left₀ (norm_nonneg _) (crude_amplitude hl w _) 2

end Qatlib.Papers.JohnsonWalk16.MainResults.Physical
