/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow.TrapFilterVelocity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The whole terminal spectral window has exponentially small cut amplitudes
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow.Trap

open Qatlib.Papers.AdiabVsAnn02.MainResults Coherent LinearEvolution Tunneling
open Qatlib.Papers.SwitchAdiab12.MainResults Spectral
open Finset Real Set Matrix
open scoped Matrix.Norms.L2Operator
variable {n : ℕ} {s δ : ℝ}


/-- The actual filter is a contraction uniformly along the path. -/
theorem window_bound (hn : 4 ≤ n) (hs : s ∈ Icc (0:ℝ) 1) :
    ‖window n s‖ ≤ 1 := by
  have h := (CStarAlgebra.norm_posPart_le _).trans (shifted_bound hn hs)
  rw [window_eq]
  exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) h).trans h)

private theorem zero_above (hn : 0 < n) {x : ℝ} (hx : (n:ℝ)^3/5 ≤ x) :
    scalarWindow n x = 0 := by
  have h : 1/40 ≤ stretch n*x := by
    rw [stretch,← div_eq_inv_mul,le_div_iff₀ (by positivity)]
    linarith only [hx]
  unfold scalarWindow
  rw [max_eq_right (sub_nonpos.mpr h),zero_pow (by decide : 2 ≠ 0)]

/-- The filter annihilates the excess above a fixed low-energy
threshold. Its action commutes with the auxiliary Hamiltonian. -/
theorem window_action (hn : 0 < n) (s : ℝ) :
    let b := cfc (fun x : ℝ => min x ((n:ℝ)^3/5)) (aux n s)
    aux n s*window n s = window n s*b ∧ aux n s*window n s = window n s*aux n s := by
  let f (x : ℝ) := min x ((n:ℝ)^3/5)
  have ha : IsSelfAdjoint (aux n s) := lift_self (well_self _ _)
  have hi := cfc_id ℝ (aux n s) ha
  have hu := cfc_mul id (scalarWindow n) (aux n s) (spectral_continuous _ _ _)
    (spectral_continuous _ _ _)
  have hv := cfc_mul (scalarWindow n) id (aux n s) (spectral_continuous _ _ _)
    (spectral_continuous _ _ _)
  rw [hi] at hu hv
  refine ⟨?_,?_⟩
  · change aux n s*window n s = window n s*cfc f (aux n s)
    rw [window,← hu,← cfc_mul _ _ _ (spectral_continuous _ _ _) (spectral_continuous _ _ _)]
    apply cfc_congr
    intro x _
    change x*scalarWindow n x = scalarWindow n x*min x ((n:ℝ)^3/5)
    rcases le_total x ((n:ℝ)^3/5) with h|h
    · rw [min_eq_left h,mul_comm]
    · rw [zero_above hn h,mul_zero,zero_mul]
  · rw [window,← hu,← hv]
    exact cfc_congr fun _ _ => mul_comm _ _

/-- All spectral components passed by the filter have exponentially
small rows at the physical cut, even as the terminal gap closes. -/
theorem window_local (hn : 10000 ≤ n) (hs : s ∈ Icc (9/10:ℝ) 1) :
    Localized (window n s) 1 := by
  have h₀ : s ∈ Icc (0:ℝ) 1 := ⟨by linarith [hs.1],hs.2⟩
  have h₁ : 4 ≤ n := by omega
  let b := cfc (fun x : ℝ => min x ((n:ℝ)^3/5)) (aux n s)
  have hb : ‖b‖ ≤ (n:ℝ)^3/5 := by
    apply norm_cfc_le (by positivity)
    intro x hx
    have hl := (aux_range h₁ h₀ hx).1
    rw [Real.norm_eq_abs,abs_of_nonneg (le_min hl (by positivity))]
    exact min_le_right _ _
  have he : aux n s*window n s = window n s*b+0 := by
    rw [add_zero]
    exact (window_action (by omega : 0 < n) s).1
  exact localize hn h₀ he (hb.trans (late_window hn hs.1))
    (window_bound h₁ h₀) (local_zero zero_le_one)

end Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow.Trap
