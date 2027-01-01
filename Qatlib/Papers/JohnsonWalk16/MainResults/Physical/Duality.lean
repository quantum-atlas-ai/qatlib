/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.JohnsonWalk16.MainResults.Physical.Angles
public import Qatlib.Papers.JohnsonWalk16.MainResults.Physical.Window
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A time-independent identity for the detuned search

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

/-- Commutation gives a second test of the evolved uniform vector. -/
theorem dual (hn : 6 ≤ n) (w : JohnsonVertex n 3) (γ t : ℝ) :
    op (shifted (search w γ) (refEnergy n 3 γ)) (outputState w γ t) =
      -((ρ (n.choose 3):ℂ) • companion w γ t) := by
  have he := start_action hn w γ
  rw [shifted_eval] at he
  rw [outputState,shifted_eval,commute_walk,← map_smul,← map_sub,he,map_neg,map_smul]
  rfl

/-- Exact balance between detuning, measured amplitude and two diagonal overlaps.
No truncation of the spectrum occurs. -/
theorem balance (hn : 6 ≤ n) (w : JohnsonVertex n 3) (γ t : ℝ) :
    let q := γ / refRate n
    ((q-1:ℝ):ℂ) * (outputState w γ t w -
      (ρ (n.choose 3):ℂ) * ⟪start n 3,outputState w γ t⟫_ℂ) =
      (ρ (n.choose 3):ℂ) * (⟪start n 3,outputState w γ t⟫_ℂ -
      ⟪corrected w,companion w γ t⟫_ℂ) := by
  have h := test_hermitian (shifted_hermitian (hermitian w γ) (refEnergy n 3 γ))
    (outputState w γ t) (corrected w)
  rw [detuned hn,dual hn,inner_sub_left,inner_smul_left,inner_smul_left,inner_smul_left,
    ket_inner,inner_neg_right,inner_smul_right] at h
  simp only [Complex.conj_ofReal] at h
  dsimp only
  rw [Complex.ofReal_sub,Complex.ofReal_one] at h ⊢
  linear_combination h

/-- Quantitative, time-uniform test for a mistuned rate. -/
theorem test (hn : 6 ≤ n) (w : JohnsonVertex n 3) (γ t : ℝ) :
    detuning n γ * (‖outputState w γ t w‖ - ρ (n.choose 3)) ≤
      ‖⟪start n 3,outputState w γ t⟫_ℂ‖ + ‖⟪corrected w,companion w γ t⟫_ℂ‖ := by
  have hp := rho_pos (m:=n.choose 3) (Nat.choose_pos (by omega))
  have hu := start_norm (show 3 ≤ n by omega)
  have hx : ‖outputState w γ t‖ = 1 := (walk_norm (hermitian w γ) t _).trans hu
  have hb := norm_inner_le_norm (𝕜:=ℂ) (start n 3) (outputState w γ t)
  rw [hu,hx,mul_one] at hb
  have he := congrArg norm (balance hn w γ t)
  rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_pos hp] at he
  have hc : ρ (n.choose 3) * detuning n γ = |γ/refRate n-1| := by
    have hk : (0:ℝ) < Real.sqrt (n.choose 3) := Real.sqrt_pos.mpr (count_pos (by omega))
    rw [detuning,ρ,mul_left_comm,inv_mul_cancel₀ hk.ne',mul_one]
  apply le_of_mul_le_mul_left _ hp
  rw [← mul_assoc,hc]
  refine le_trans ?_ (he.le.trans (mul_le_mul_of_nonneg_left (norm_sub_le _ _) hp.le))
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  refine le_trans ?_ (norm_sub_norm_le _ _)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp]
  linarith only [mul_le_mul_of_nonneg_left hb hp.le]

end Qatlib.Papers.JohnsonWalk16.MainResults.Physical
