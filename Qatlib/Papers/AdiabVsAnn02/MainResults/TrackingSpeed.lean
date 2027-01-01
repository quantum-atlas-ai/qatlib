/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.TrackingError
public import Qatlib.Papers.AdiabVsAnn02.MainResults.TrackingWindow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A lower bound on physical time from observable motion

The Schrödinger equation bounds the speed of the cost observable.
Tracking requires a constant change on the short interval found
by variational comparison. This argument uses the actual linear
schedule and no converse of an adiabatic sufficient condition.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Tracking

open Finset Real Tunneling
variable {n : ℕ} {a b T : ℝ} {ψ : ℝ → Fin (n+1) → ℂ}

private theorem mass_motion (hn : 1000000 ≤ n) (he : Evolution T ψ)
    (ha : a ∈ Set.Icc (0:ℝ) 1) (hb : b ∈ Set.Icc (0:ℝ) 1) (i : Fin (n+1)) :
    |‖ψ b i‖^2-‖ψ a i‖^2| ≤ 12*T*(n:ℝ)^4*|b-a| := by
  have hp := he.1
  rw [sq_sub_sq,abs_mul,abs_of_nonneg (by positivity : 0 ≤ ‖ψ b i‖+‖ψ a i‖)]
  have hx : ‖ψ b i‖+‖ψ a i‖ ≤ 2 := by linarith [amplitude_le he ha i,amplitude_le he hb i]
  have hy := (abs_norm_sub_norm_le _ _).trans (amplitude_motion hn he ha hb i)
  exact (mul_le_mul hx hy (abs_nonneg _) (by norm_num)).trans_eq (by ring)

/-- The scaled final-cost observable changes at most polynomially
fast per unit of physical time. -/
theorem observed_motion (hn : 1000000 ≤ n) (he : Evolution T ψ)
    (ha : a ∈ Set.Icc (0:ℝ) 1) (hb : b ∈ Set.Icc (0:ℝ) 1) :
    |observed (ψ b)-observed (ψ a)| ≤ 432*T*(n:ℝ)^5*|b-a| := by
  have hp := he.1
  rw [observed,observed,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  have hh (i : Fin (n+1)) : |‖ψ b i‖^2*problemLayer n i.val -
      ‖ψ a i‖^2*problemLayer n i.val| ≤ 12*T*(n:ℝ)^4*|b-a| * 18 := by
    have hx := problem_bounds hn (Nat.le_of_lt_succ i.isLt)
    rw [← sub_mul,abs_mul,abs_of_nonneg hx.1]
    exact mul_le_mul (mass_motion hn he ha hb i) hx.2 hx.1 (by positivity)
  apply (sum_le_sum (s := univ) (fun i _ => hh i)).trans
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_succ]
  have hx : (n:ℝ)+1 ≤ 2*n := by
    linarith [show (1000000:ℝ) ≤ n by exact_mod_cast hn]
  exact (mul_le_mul_of_nonneg_right hx (by positivity :
    0 ≤ 12*T*(n:ℝ)^4*|b-a| * 18)).trans_eq (by ring)

/-- A trajectory whose measurement statistics follow the instantaneous
ground state at all times must traverse the short interval. -/
theorem time_product (hn : 1000000 ≤ n) (hd : width n ≤ 1/10000)
    (he : Evolution T ψ) (ht : TracksProbabilities ψ (1/1000)) :
    1 ≤ 40000*T*(n:ℝ)^5*width n := by
  obtain ⟨a,b,ha,hb,hw,hc⟩ := rapid_change hn hd
  obtain ⟨x,hx,hdx⟩ := ht a ha
  obtain ⟨y,hy,hdy⟩ := ht b hb
  have h := observed_motion hn he ha hb
  have hp := (width_bounds (by omega : 10000 ≤ n)).1
  rw [hw,abs_of_pos (by positivity : 0 < 2*width n)] at h
  linarith only [hc _ _ hx hy,(abs_le.mp (observable_error hn hdx)).1,
    (abs_le.mp (observable_error hn hdy)).2,(abs_le.mp h).1]

/-- Explicit finite physical-time lower bound at q = 3. This is for
uniformly accurate tracking on the linear path, with no gate-count
claim or inference from terminal success alone. -/
theorem finite_time (hn : 1000000 ≤ n) (hd : width n ≤ 1/10000)
    (he : Evolution T ψ) (ht : TracksProbabilities ψ (1/1000)) :
    exp ((n:ℝ)/8160102) ≤ 40000*T*(n:ℝ)^5 := by
  have hp := he.1
  have hw := (width_bounds (by omega : 10000 ≤ n)).2
  rw [neg_div,exp_neg] at hw
  have hu := (time_product hn hd he ht).trans
    (mul_le_mul_of_nonneg_left hw (by positivity))
  rw [← div_eq_mul_inv,le_div_iff₀ (exp_pos _),one_mul] at hu
  exact hu

end Qatlib.Papers.AdiabVsAnn02.MainResults.Tracking
