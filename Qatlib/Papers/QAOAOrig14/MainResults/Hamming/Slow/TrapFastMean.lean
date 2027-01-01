/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow.TrapFastLimit
public import Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow.TrapMean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The stronger final-time estimate on the unchanged physical trajectory
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow.Trap

open Qatlib.Papers.AdiabVsAnn02.MainResults Coherent LinearEvolution Tunneling
open Qatlib.Papers.SwitchAdiab12.MainResults Spectral
open Finset Real Set Matrix
open scoped Matrix.Norms.L2Operator
variable {n : ℕ} {s δ : ℝ}


variable {T : ℝ}

private theorem filter_peak (hn : 4 ≤ n) (hδ : δ ∈ Ioc (0:ℝ) (1/10)) :
    let e := groundEnergy (aux n (1-δ))
    scalarWindow n e ∈ Icc (0:ℝ) 1 ∧ peak-δ ≤ scalarWindow n e := by
  have hs : 1-δ ∈ Icc (0:ℝ) 1 := ⟨by linarith [hδ.2],by linarith [hδ.1]⟩
  let e := groundEnergy (aux n (1-δ))
  have ha : IsSelfAdjoint (aux n (1-δ)) := lift_self (well_self _ _)
  have h₀ : 0 ≤ stretch n*e :=
    mul_nonneg (by unfold stretch;positivity) (aux_range hn hs (ground_isLeast ha).1).1
  have h₁ : stretch n*e ≤ (δ+1/6)/8 := by
    have hp : 0 < n := by omega
    rw [stretch,← div_eq_inv_mul,div_le_iff₀ (by positivity)]
    unfold e
    linarith only [near_terminal hn hs]
  let z := max (1/40-stretch n*e) 0
  have hz : 0 ≤ z := le_max_right _ _
  have hu : z ≤ 1 := max_le (by linarith) zero_le_one
  have hl : 1/240-δ/8 ≤ z := le_trans (by linarith only [h₁]) (le_max_left _ _)
  have hv : peak-δ ≤ z^2 := by
    unfold peak
    linarith only [sq_nonneg (z-1/240),hl,hδ.1]
  exact ⟨⟨sq_nonneg z,(pow_le_pow_left₀ hz hu 2).trans_eq (one_pow _)⟩,hv⟩

/-- Improved finite signal lower bound. The same terminal filter
controls the tied final layers with no gap requirement there. -/
theorem fast_signal (hr : Ready n δ) (hδ : δ ∈ Ioc (0:ℝ) (1/10)) (ht : 0 < T) :
    peak-4*δ-(fastError n δ T+δ*(T*leak n)) ≤ signal n T 1 := by
  have hn := hr.1
  obtain ⟨z,hz,he,hp⟩ := fast_prefix hr ⟨hδ.1,by linarith [hδ.2]⟩ ht
  obtain ⟨hc,hl⟩ := filter_peak (by omega : 4 ≤ n) hδ
  have hm := functional_apply n (1-δ) (scalarWindow n) z he
  have hi := (sub_le_sub hl hp).trans
    (observed (window_self _ _) (side_self n) (evolved_norm n T _) hz hc.1 hc.2 hm)
  have hf := filter_motion hr.1 hδ ht
  unfold signal
  linarith only [hi,hf]

/-- Fully explicit finite bound with the new decaying time
numerator, valid for every positive physical duration. -/
theorem fast_displacement (hr : Ready n δ) (hδ : δ ∈ Ioc (0:ℝ) (1/10)) (ht : 0 < T) :
    peak^2*displacement n T ≤ 2/n +
      2*peak*(4*δ+(fastError n δ T + δ*(T*leak n))) := by
  have hp : 0 ≤ peak := by unfold peak;positivity
  have he := mul_le_mul_of_nonneg_left (fast_signal hr hδ ht) hp
  linarith only [he,moment hr.1 T,sq_nonneg (signal n T 1-peak)]

open Filter
open scoped Topology

/-- Terminal relative weight still converges to one in mean square
if only the square-root-scaled duration tends to infinity, with a
zero exponential rate for the physical duration. -/
theorem TimeRange.concentrated {T : ℕ → ℝ} (hT : TimeRange T) :
    Tendsto (fun n => displacement n (T n)) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hp : 0 < peak := by unfold peak;positivity
  let δ := min (ε*peak/16) (1/10)
  have hd : δ ∈ Ioc (0:ℝ) (1/10) := ⟨by unfold δ;positivity,min_le_right _ _⟩
  have hr : δ ∈ Ioo (0:ℝ) 1 := ⟨hd.1,by linarith [hd.2]⟩
  have h₀ := (tendsto_const_nhds (x := (2:ℝ))).div_atTop
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have h₁ := (hT.prefix_error hr).add (hT.vanish.const_mul δ)
  have h₂ := h₀.add ((h₁.const_add (4*δ)).const_mul (2*peak))
  have h₃ : 0 + 2*peak*(4*δ+(0+δ*0)) < peak^2*ε := by
    have hh : δ ≤ ε*peak/16 := min_le_left _ _
    linarith only [mul_le_mul_of_nonneg_left hh hp.le,
      show 0 < peak^2*ε by positivity]
  filter_upwards [eventually_ready hd.1,hT.positive,
    h₂.eventually (gt_mem_nhds h₃)] with n hn ht he
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (displacement_nonneg _ _)]
  apply lt_of_mul_lt_mul_left _ (sq_nonneg peak)
  exact (fast_displacement hn hd ht).trans_lt he

end Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow.Trap
