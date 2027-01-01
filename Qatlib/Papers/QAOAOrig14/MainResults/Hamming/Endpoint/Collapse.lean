/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Endpoint.Twin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Approaching the terminal line through the one-dimensional branch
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

variable {u v : Sector n}

/-- Both members of the minimum pair are kept by the spatial cutoff. -/
theorem kept (hn : 10000 ≤ n) (u : Sector n) (i : Fin (n+1)) (hi : paired n i.val) :
    side n u i = u i := by
  rw [side_apply,ite_eq_left]
  unfold paired at hi
  unfold cut
  omega

/-- The coefficient used to approximate both layers may be taken
from either one, even at finite size. -/
theorem pair_difference (hn : 10000 ≤ n) (hs : s ∈ Ico (0:ℝ) 1)
    (he : aux n s u = groundEnergy (aux n s) • u)
    (i j : Fin (n+1)) (hi : paired n i.val) (hj : paired n j.val) :
    ‖u i-u j‖ ≤ 16*(n:ℝ)^6*(1-s)*‖u‖ := by
  have ht := sub_nonneg.mpr hs.2.le
  by_cases h : i=j
  · rw [h,sub_self,norm_zero]
    positivity
  have heq (k : Fin (n+1)) (hk : paired n k.val) : k=Fin.last n ∨ k=penult n :=
    hk.imp (fun a => Fin.ext a) (fun a => Fin.ext a)
  rcases heq i hi with rfl|rfl <;> rcases heq j hj with rfl|rfl
  · exact False.elim (h rfl)
  · exact balance hn hs he
  · rw [norm_sub_rev]
    exact balance hn hs he
  · exact False.elim (h rfl)

/-- Weighted error for replacing the restricted ground vector by the tied line. -/
theorem collapse (hn : 10000 ≤ n) (hs : s ∈ Ico (0:ℝ) 1)
    (he : aux n s u = groundEnergy (aux n s) • u) (hu : ‖u‖ ≤ 1)
    (i : Fin (n+1)) (hi : paired n i.val) :
    ‖side n u-twin n (u i)‖ ≤ ((n:ℝ)+1)*(16*(n:ℝ)^6*(1-s)) := by
  have ht := sub_nonneg.mpr hs.2.le
  apply uniform_norm (by positivity)
  intro k
  rw [PiLp.sub_apply]
  by_cases hk : paired n k.val
  · rw [kept hn u k hk,twin_in hn _ k hk]
    exact (pair_difference hn hs he k i hk hi).trans (mul_le_of_le_one_right (by positivity) hu)
  rw [twin_out n _ k hk,sub_zero,side_apply]
  split
  · have hx : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    have hp : 8*(n:ℝ)^3 ≤ 16*(n:ℝ)^6 := by
      linarith only [pow_le_pow_right₀ hx (by omega : 3 ≤ 6),show 0 ≤ (n:ℝ)^6 by positivity]
    exact (off_ground hn hs he k hk).trans ((mul_le_of_le_one_right
      (by positivity) hu).trans (mul_le_mul_of_nonneg_right hp ht))
  rw [norm_zero]
  positivity

/-- Replacement by an equal-amplitude vector, anchored at the physical
amplitude itself, costs at most three times the tracking error. -/
theorem recenter (hn : 10000 ≤ n) (i : Fin (n+1)) (hi : paired n i.val) (z : ℂ) :
    ‖v-twin n (v i)‖ ≤ 3*‖v-twin n z‖ := by
  have hx := PiLp.norm_apply_le (v-twin n z) i
  rw [PiLp.sub_apply,twin_in hn _ _ hi] at hx
  have he : twin n z-twin n (v i) = twin n (z-v i) := by
    apply WithLp.ofLp_injective
    funext j
    rw [PiLp.sub_apply]
    by_cases h : paired n j.val
    · rw [twin_in hn _ j h,twin_in hn _ j h,twin_in hn _ j h]
    rw [twin_out n _ j h,twin_out n _ j h,twin_out n _ j h,sub_zero]
  have hb : ‖twin n (z-v i)‖ ≤ 2*‖v i-z‖ := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [twin_norm hn,norm_sub_rev z]
    nlinarith only [sq_nonneg ‖v i-z‖]
  have hh := dist_triangle v (twin n z) (twin n (v i))
  simp only [dist_eq_norm,he] at hh
  linarith only [hh,hx,hb]

end Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Endpoint
