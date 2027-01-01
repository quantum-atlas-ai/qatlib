/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Detuning.NoCut
public import Qatlib.Papers.AdiabVsAnn02.MainResults.SpikeRange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The logarithmic gap rate at the fixed q=3 scalar transition is zero
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Detuning

open Real Coherent Tunneling Matrix Finset Triple ActionRate
variable {n i j k q : ℕ} {s t u v : ℝ}

open StrongField (clip)
open Tracking (position factor scale)
variable {x : ℕ → ℝ}
open Filter
open scoped Topology
variable {l : Filter ℕ} {U : Ultrafilter ℕ} {a b : ℝ} {I J : ℕ → ℕ}
  {S : ℕ → ℝ} {X : ℕ → ℕ → ℝ}
variable {L R P : ℕ → ℕ} {θ φ ε δ : ℝ}
variable {p d z α β r : ℝ}

/-- A coarse finite upper estimate in the original physical normalization. -/
theorem polynomial_cap (hn : 4 ≤ n) (hs : s ∈ Set.Ico (0:ℝ) 1) :
    symGapAt 3 n s ≤ 7*(n:ℝ)^3 := by
  obtain ⟨v,w,_,hv,_,hw,_,he⟩ := positive_pair hn (le_refl 3) hs.2
  have hg := energy_lower hn (le_refl 3) hs hv
  have h₀ : (4:ℝ) ≤ n := by exact_mod_cast hn
  have hf : field n s*n ≤ (n:ℝ)^3 := by
    have hh : (Nat.choose (n-1) 2:ℝ) ≤ (n:ℝ)^2 := by
      rw [Nat.cast_choose_two ℝ,Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one]
      nlinarith
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_right
      ((mul_le_of_le_one_left (Nat.cast_nonneg _) (sub_le_self _ hs.1)).trans hh)
      (Nat.cast_nonneg _)
  have hp : mean w (symHP 3 n) ≤ 5*(n:ℝ)^3 := by
    rw [symHP,mean_diag]
    have hh (i : Fin (n+1)) : cost13 3 n i.val ≤ 5*(n:ℝ)^3 := by
      have hi := Nat.le_of_lt_succ i.isLt
      apply (cubic_upper 3 hi).trans
      norm_num only [Nat.cast_ofNat]
      linarith only [mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hi) (sq_nonneg (n:ℝ))]
    refine (sum_le_sum (s := univ) fun i _ =>
      mul_le_mul_of_nonneg_left (hh i) (sq_nonneg (w i))).trans_eq ?_
    rw [← sum_mul,hw,one_mul]
  have hd := mul_le_mul_of_nonneg_left (QuantumSpike.driver_range w hw).2
    ((field_lower hn hs.2).1.trans_le (field_lower hn hs.2).2).le
  have hz := (mul_le_mul_of_nonneg_left hp hs.1).trans
    (mul_le_of_le_one_left (by positivity) hs.2.le)
  rw [← he]
  nth_rw 1 [symH]
  rw [mean_add,mean_smul,mean_smul,spinH0,mean_smul]
  unfold field at *
  linarith only [hd,hz,hf,hg,pow_nonneg (Nat.cast_nonneg (α := ℝ) n) 3]

/-- The fixed-time gap has no positive exponential decay rate. -/
theorem fixed_rate (hw : Wells 3 s θ φ) :
    Tendsto (fun n : ℕ => -log (symGapAt 3 n s)/n) atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨?_,?_⟩
  · intro a ha
    have ht := absorb le_rfl tendsto_const_nhds (half_pos (neg_pos.mpr ha)) 7 3
    filter_upwards [eventually_ge_atTop 4,ht] with n hn hh
    rw [mul_zero,exp_zero,mul_one] at hh
    have hg := log_le_log (symmetric_positive_at (le_refl 3) (by omega : 3 ≤ n) hw.1.2.le)
      ((polynomial_cap hn ⟨hw.1.1.le,hw.1.2⟩).trans hh)
    rw [log_exp] at hg
    exact (lt_div_iff₀ (by positivity : (0:ℝ) < n)).mpr
      (by linarith only [hg,mul_neg_of_pos_of_neg (by positivity : (0:ℝ) < n) ha])
  intro b hb
  filter_upwards [eventually_ge_atTop 4,fixed_lower hw (half_pos hb)] with n hn he
  have hh := log_le_log (exp_pos _) he
  rw [log_exp] at hh
  exact (div_lt_iff₀ (by positivity : (0:ℝ) < n)).mpr
    (by linarith only [hh,mul_pos (by positivity : (0:ℝ) < n) hb])

end Qatlib.Papers.AdiabVsAnn02.MainResults.Detuning
