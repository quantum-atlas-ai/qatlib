/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow.TrapFastBudget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The improved tracking estimate in physical time
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow.Trap

open Qatlib.Papers.AdiabVsAnn02.MainResults Coherent LinearEvolution Tunneling
open Qatlib.Papers.SwitchAdiab12.MainResults Spectral
open Finset Real Set Matrix
open scoped Matrix.Norms.L2Operator
variable {n : ℕ} {s δ : ℝ}


open Evolution
variable {T : ℝ}

/-- Finite upper bound with the curvature-controlled physical
time numerator. The interface errors are unchanged. -/
def fastError (n : ℕ) (δ T : ℝ) :=
  (1-δ)*T*leak n + leak n*((12/δ+21)*(n:ℝ)^3) +
    (prefixFactor δ/√(n:ℝ))/((1-δ)*T) + √(400/(n:ℝ))

/-- Uniform state control through the prefix, including durations
that stay constant or decrease sufficiently slowly with n. -/
theorem fast_prefix (hr : Ready n δ) (hδ : δ ∈ Ioo (0:ℝ) 1) (hT : 0 < T) :
    ∃ z : Sector n, ‖z‖ ≤ 1 ∧
      aux n (1-δ) z = groundEnergy (aux n (1-δ)) • z ∧
      ‖side n z-evolved n T (1-δ)‖ ≤ fastError n δ T := by
  let D := early hr hδ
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
    have he : D.H 1 = aux n (1-δ) := by unfold D;rw [early_eq,mul_one]
    rw [← he]
    exact hz
  have h₁ (s : ℝ) (hs : s ∈ Ioo (0:ℝ) 1) :
      ‖(H s*side n-side n*D.H s)*D.P s‖ ≤ leak n := by
    change ‖(H s*side n-side n*(early hr hδ).H s)*D.P s‖ ≤ _
    rw [early_eq]
    exact ground_leak hr hδ ⟨hs.1.le,hs.2.le⟩
  have h₂ (s : ℝ) (hs : s ∈ Ioo (0:ℝ) 1) :
      ‖(H s*side n-side n*D.H s)*D.X s‖ ≤ leak n*((12/δ+21)*(n:ℝ)^3) := by
    change ‖(H s*side n-side n*(early hr hδ).H s)*D.X s‖ ≤ _
    rw [early_eq]
    exact correction_leak hr hδ ⟨hs.1.le,hs.2.le⟩
  have hn := hr.1
  have hz : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have he := sharp_state D hc hh (side_bound n) ht (sqrt_pos.mpr hz) (leak_nonneg n)
    (mul_nonneg (leak_nonneg n) (by positivity)) h₁ h₂
    (QuantumSpike.initial_norm n) (early_start hr hδ)
  have hh' : Evolution.state H (r*T) v 1 = evolved n T (1-δ) := prefix_state n r T v
  change ‖side n (D.P 1 u)-Evolution.state H (r*T) v 1‖ ≤ _ at he
  rw [hh'] at he
  exact he.trans (add_le_add (add_le_add le_rfl
    (div_le_div_of_nonneg_right (fast_budget hr hδ) ht.le))
    (le_sqrt_of_sq_le (initial_side (by omega : 0 < n))))

end Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow.Trap
