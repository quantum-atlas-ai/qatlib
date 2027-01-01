/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Endpoint.Correction
public import Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow.TrapTracking
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Tracking the physical state to a polynomially close endpoint
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Endpoint

open Qatlib.Papers.AdiabVsAnn02.MainResults Coherent LinearEvolution Tunneling
open Qatlib.Papers.SwitchAdiab12.MainResults Spectral
open Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow Trap
open Finset Real Set Matrix
open scoped Matrix.Norms.L2Operator
variable {n w : ℕ} {s δ : ℝ}

open Evolution
variable {T : ℝ}

/-- Numerator of the time-dependent part of the prefix estimate. -/
def price (n : ℕ) (δ : ℝ) :=
  4*invGap n δ^2*(7*(n:ℝ)^3)+48*invGap n δ^3*(7*(n:ℝ)^3)^2

/-- The adiabatic cost includes the inverse gap factors of the new interval. -/
theorem longRun_price (hr : Prepared n) (hδ : δ ∈ Ioo (0:ℝ) 1) :
    Data.cost (longRun hr hδ).g ‖(longRun hr hδ).B‖ ≤ price n δ := by
  have hn := longRun_velocity hr hδ
  have hd := hδ.1
  have hh : 0 ≤ invGap n δ := by unfold invGap; positivity
  rw [Data.cost,price,show (longRun hr hδ).g = clearance n δ by rfl,(clear_pos hr hd).2]
  gcongr

/-- Explicit error bound through the moving cutoff. -/
def tracking (n : ℕ) (δ T : ℝ) :=
  (1-δ)*T*leak n + leak n*charge n δ +
    price n δ/((1-δ)*T) + √(400/(n:ℝ))

/-- The auxiliary ground vector at the end of a strict prefix controls the
physical state. This only uses the gap of the auxiliary matrix. -/
theorem tracked (hr : Prepared n) (hδ : δ ∈ Ioo (0:ℝ) 1) (hT : 0 < T) :
    ∃ z : Sector n, ‖z‖ ≤ 1 ∧
      aux n (1-δ) z = groundEnergy (aux n (1-δ)) • z ∧
      ‖side n z-evolved n T (1-δ)‖ ≤ tracking n δ T := by
  let D := longRun hr hδ
  let r := 1-δ
  let v := QuantumSpike.initial n
  let H := fun s => actual n (r*s)
  let u := Evolution.state D.H (r*T) v 1
  have hd := hδ.1
  have ht : 0 < r*T := mul_pos (sub_pos.mpr hδ.2) hT
  have hu : ‖u‖ = 1 := (state_norm D.smooth.continuous D.self _ v _).trans
    (QuantumSpike.initial_norm n)
  have hc : Continuous H := (actual_continuous n).comp (continuous_const.mul continuous_id)
  have hh : ∀ t, IsSelfAdjoint (H t) := fun _ => actual_self _ _
  have hx := D.isolated 1 (right_mem_Icc.mpr zero_le_one)
  have hi : ‖D.P 1‖ = 1 := hx.proj_norm
  refine ⟨D.P 1 u,(le_trans ((D.P 1).le_opNorm u) (by rw [hi,hu,mul_one])),?_,?_⟩
  · have hz := (hx.fixes_iff (D.P 1 u)).mp
      (show D.P 1 (D.P 1 u) = D.P 1 u from DFunLike.congr_fun hx.idempotent u)
    have he : D.H 1 = aux n (1-δ) := by unfold D;rw [longRun_eq,mul_one]
    rw [← he]
    exact hz
  have h₁ (s : ℝ) (hs : s ∈ Ioo (0:ℝ) 1) :
      ‖(H s*side n-side n*D.H s)*D.P s‖ ≤ leak n := by
    change ‖(H s*side n-side n*(longRun hr hδ).H s)*D.P s‖ ≤ _
    rw [longRun_eq]
    exact longRun_leak hr hδ ⟨hs.1.le,hs.2.le⟩
  have h₂ (s : ℝ) (hs : s ∈ Ioo (0:ℝ) 1) :
      ‖(H s*side n-side n*D.H s)*D.X s‖ ≤ leak n*charge n δ := by
    change ‖(H s*side n-side n*(longRun hr hδ).H s)*D.X s‖ ≤ _
    rw [longRun_eq]
    exact correction_cost hr hδ ⟨hs.1.le,hs.2.le⟩
  have he := transfer_state D hc hh (side_bound n) ht (leak_nonneg n)
    (mul_nonneg (leak_nonneg n) (charge_nonneg n hd)) h₁ h₂
    (QuantumSpike.initial_norm n) (longRun_start hr hδ)
  have hh' : Evolution.state H (r*T) v 1 = evolved n T (1-δ) := prefix_state n r T v
  change ‖side n (D.P 1 u)-Evolution.state H (r*T) v 1‖ ≤ _ at he
  rw [hh'] at he
  have hn := hr.large
  exact he.trans (add_le_add (add_le_add le_rfl
    (div_le_div_of_nonneg_right (longRun_price hr hδ) ht.le))
    (le_sqrt_of_sq_le (initial_side (by omega : 0 < n))))

end Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Endpoint
