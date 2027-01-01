/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabPower02.MainResults.Physical.TrackingTime
import Qatlib.Papers.AdiabaticFail05.DriverBounds.StructuredDecoupled
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Matching upper and lower runtime orders for full-register tracking

How Powerful is Adiabatic Quantum Computation?, arXiv:quant-ph/0206003v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabPower02.MainResults.Physical

open Qatlib.Papers.AdiabPower02.MainResults
open Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Papers.AdiabaticFail05.MainResults
open Qatlib.Papers.AdiabLimit07.MainResults
open Qatlib.Papers.AdiabPower02.GapExamples
open Set Filter
variable {n : ℕ} {t s T a b ε d M : ℝ} {f : Reg n → ℝ}


namespace Bloch

open Motion

open Real

/-- For any fixed error tolerance, a single square-root multiplier controls
every time along the path and every positive register size. -/
theorem sufficient (hd : 0 < d) (hd' : d < 1) :
    ∃ A : ℝ, 0 < A ∧ ∀ n : ℕ, 0 < n → ∀ T ≥ A*sqrt n, Tracks n T d := by
  obtain ⟨C,hc,h⟩ := Motion.interior IndependentBit.path
  have hp := sub_pos.mpr hd'
  refine ⟨sqrt (C^2/(1-d)),by positivity,?_⟩
  intro n hn T hT s hs
  have ht : 0 < T := lt_of_lt_of_le (by positivity) hT
  have hh := h T ht (bit T) (solves T).1 ((solves T).2.trans IndependentBit.initial.symm) s hs
  have hl : leakage T s ^ 2 ≤ C^2/T^2 :=
    (pow_le_pow_left₀ (norm_nonneg _) hh 2).trans_eq (div_pow C T 2)
  have he : (n:ℝ) * leakage T s ^ 2 ≤ 1 - d := by
    have hw := pow_le_pow_left₀ (by positivity) hT 2
    rw [mul_pow,sq_sqrt (by positivity),sq_sqrt (Nat.cast_nonneg _),
      div_mul_eq_mul_div,div_le_iff₀ hp] at hw
    refine (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg n)).trans ?_
    rw [← mul_div_assoc,div_le_iff₀ (by positivity : 0 < T^2)]
    linarith
  have hu : leakage T s ^ 2 ≤ 1 := by
    linarith [parseval T hs,sq_nonneg ‖QInner (IndependentBit.path.ground s) (bit T s)‖]
  rw [product n ht hs]
  have h0 := Qatlib.Papers.AdiabaticFail05.DriverBounds.constant_success n _ (1-d)
    (sq_nonneg _) hu he (by linarith)
  linarith

/-- For fixed nontrivial fidelity the necessary and sufficient orders match.
No monotonicity of success as a function of duration is presumed. -/
theorem sharp (hd : 0 < d) (hd' : d < 1) :
    ∃ a A : ℝ, 0 < a ∧ 0 < A ∧ ∀ᶠ n : ℕ in atTop, ∀ T > 0,
      (Tracks n T d → a*sqrt n ≤ T) ∧ (A*sqrt n ≤ T → Tracks n T d) := by
  let L := sqrt (2304*(-log d))
  have hh : 0 < -log d := neg_pos.mpr (log_neg hd hd')
  have hp : 0 < L := by unfold L; positivity
  have hc : Tendsto (fun n : ℕ => sqrt (n:ℝ)) atTop atTop :=
    tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨A,hA,h⟩ := sufficient hd hd'
  refine ⟨1/(2*L),A,by positivity,hA,?_⟩
  filter_upwards [eventually_gt_atTop 0,hc.eventually (eventually_ge_atTop (2*L))]
    with n hn hu
  intro T ht
  refine ⟨fun hv => ?_,h n hn T⟩
  have hw : sqrt n ≤ L*(T+1) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_sqrt (Nat.cast_nonneg _),mul_pow,show L^2 = 2304*(-log d) by
      exact sq_sqrt (by positivity)]
    exact required ht hd hv
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity : 0 < 2*L)]
  linarith

end Bloch

end Qatlib.Papers.AdiabPower02.MainResults.Physical
