/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.ActionRate.Balance
public import Qatlib.Papers.AdiabVsAnn02.MainResults.ActionRate.Maxima
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Large sites must avoid the two rows at the auxiliary cut
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.ActionRate

open Real Coherent Tunneling Matrix Finset Triple
variable {n i j k q : ℕ} {s t u v : ℝ}

open StrongField (clip)
open Tracking (position factor scale)
variable {x : ℕ → ℝ}
open Filter
open scoped Topology
variable {l : Filter ℕ} {U : Ultrafilter ℕ} {a b : ℝ} {I J : ℕ → ℕ}
  {S : ℕ → ℝ} {X : ℕ → ℕ → ℝ}
variable {L R P : ℕ → ℕ} {θ φ ε δ : ℝ}

/-- A sufficiently deep site in the auxiliary forbidden region cannot
satisfy the polynomial lower bound on a peak. -/
theorem small_cut :
    ∀ᶠ n : ℕ in atTop, ∀ q s x, Mode q n s x → ∀ i ≤ n, Interior n i (n/100) →
      ¬ Large n x i := by
  have ht := absorb le_rfl tendsto_const_nhds (show (-1/8160102:ℝ) < 0 by norm_num) 8 1
  filter_upwards [eventually_ge_atTop 10000,ht] with n hn hh
  intro q s x h i hi hh' hl
  have hu := h.ground.2 _ (normalized n (π/2))
  rw [uniform_mean] at hu
  have hv := decay h.2.1 hn ⟨h.time.1,h.time.2.le⟩ h.eigen h.ground.1 hu (n/100)
    (⟨i,by omega⟩ : Fin (n+1)) hh'
  have hz : x i ≤ Tracking.width n := (le_abs_self _).trans hv
  have he : x i^2 ≤ exp (-(n:ℝ)/8160102) := by
    apply le_trans _ (hz.trans (Tracking.width_bounds hn).2)
    rw [sq]
    exact mul_le_of_le_one_right (h.pos hi).le (h.unit hi)
  rw [pow_one,mul_zero,exp_zero,show (n:ℝ)*(-1/8160102)= -(n:ℝ)/8160102 by ring] at hh
  have hr : 2*((n:ℝ)+1) ≤ 4*n := by
    linarith only [show (10000:ℝ) ≤ n by exact_mod_cast hn]
  unfold Large at hl
  linarith only [hl,hh,mul_le_mul hr he (sq_nonneg (x i)) (by positivity)]

/-- A finite physical parameter with large local maxima on opposite sides of
the auxiliary cut. The condition is proved from probability balancing. -/
def Pair (q n : ℕ) (s : ℝ) (x : ℕ → ℝ) (i j : ℕ) :=
  Mode q n s x ∧ Peak n x i ∧ Peak n x j ∧ i ≤ cut n ∧ cut n < j ∧
  Large n x i ∧ Large n x j

/-- Such a pair exists at every sufficiently large size. -/
theorem pair_exists (hq : 3 ≤ q) :
    ∀ᶠ n in atTop, ∃ s x i j, Pair q n s x i j := by
  filter_upwards [eventually_ge_atTop 10000,small_cut] with n hn hs
  obtain ⟨s,x,h,hb⟩ := balanced_mode hq hn
  obtain ⟨ha,ha',ht⟩ := cut_inside hn
  have hk : cut n < n := by omega
  obtain ⟨i,hi,hi',h₁⟩ := left_max x hk
  obtain ⟨j,hj,hj',hj'',h₂⟩ := right_max x hk
  have hl := h.left_large hb hk.le h₁
  have hr := h.right_large hb h₂
  refine ⟨s,x,i,j,h,hi'.resolve_left ?_,hj''.resolve_left ?_,hi,hj',hl,hr⟩
  · rintro rfl
    exact hs _ _ _ h _ hk.le ha hl
  · rintro rfl
    exact hs _ _ _ h _ hk ha' hr

end Qatlib.Papers.AdiabVsAnn02.MainResults.ActionRate
