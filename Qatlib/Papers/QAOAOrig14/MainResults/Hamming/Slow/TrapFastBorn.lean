/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow.TrapFastMean
public import Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow.TrapSeparation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Full terminal measurement and separation beyond growing physical times
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow.Trap

open Qatlib.Papers.AdiabVsAnn02.MainResults Coherent LinearEvolution Tunneling
open Qatlib.Papers.SwitchAdiab12.MainResults Spectral
open Finset Real Set Matrix
open scoped Matrix.Norms.L2Operator
variable {n : ℕ} {s δ : ℝ}


open Filter
open scoped Topology
variable {T : ℕ → ℝ}

/-- Full-space mean-square concentration for the enlarged time range. -/
theorem TimeRange.measured_limit (ht : TimeRange T) :
    Tendsto (fun n => measured n (T n)) atTop (𝓝 0) := by
  simp only [measured_eq]
  exact ht.concentrated

/-- The full terminal Born law concentrates at *relative* weight one.
The two endpoint layers of the right well are not distinguished. -/
theorem TimeRange.trapping (ht : TimeRange T) {ε : ℝ} (he : 0 < ε) :
    Tendsto (fun n => outsideRight n (T n) ε) atTop (𝓝 0) := by
  have h := ht.measured_limit.div_const (ε^2)
  rw [zero_div] at h
  exact squeeze_zero (fun _ => sum_nonneg fun _ _ => sq_nonneg _)
    (fun _ => measured_tail _ _ he) h

/-- The rightmost quarter gets asymptotically all the mass. -/
theorem TimeRange.high_one (ht : TimeRange T) :
    Tendsto (fun n => high n (T n)) atTop (𝓝 1) := by
  have h := (tendsto_const_nhds (x := (1:ℝ))).sub
    (ht.trapping (show (0:ℝ) < 1/4 by norm_num))
  rw [sub_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le h tendsto_const_nhds ?_ ?_
  · intro n
    let p := fun z : Fin n → Bool => 3*n ≤ 4*hammingWeight z
    have hc : (∑ z : Fin n → Bool with ¬p z, mass n (T n) 1 z) ≤
        outsideRight n (T n) (1/4) := by
      apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => sq_nonneg _)
      intro z hz
      have hp : 4*hammingWeight z < 3*n := lt_of_not_ge (mem_filter.mp hz).2
      have hn : 0 < n := by omega
      have hw : 4*(hammingWeight z:ℝ) < 3*n := by exact_mod_cast hp
      exact mem_filter.mpr ⟨Finset.mem_univ _,(div_le_iff₀ (by positivity)).mpr (by linarith)⟩
    have hm := sum_filter_add_sum_filter_not Finset.univ p (mass n (T n) 1)
    rw [mass_total] at hm
    exact sub_le_iff_le_add.mpr (hm.symm.le.trans (add_le_add le_rfl hc))
  intro n
  apply le_trans _ (mass_total n (T n) 1).le
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => sq_nonneg _

/-- The probability of the lower quarter vanishes. -/
theorem TimeRange.low_zero (ht : TimeRange T) :
    Tendsto (fun n => low n (T n)) atTop (𝓝 0) := by
  refine squeeze_zero (fun _ => sum_nonneg fun _ _ => sq_nonneg _) ?_
    (ht.trapping (show (0:ℝ) < 1/2 by norm_num))
  intro n
  apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => sq_nonneg _)
  intro z hz
  have hw : 4*(hammingWeight z:ℝ) ≤ n := by exact_mod_cast (mem_filter.mp hz).2
  refine mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
  rcases Nat.eq_zero_or_pos n with h|h
  · simp [h]
    norm_num
  · exact (div_le_iff₀ (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])

/-- The measured all-zero optimum has vanishing probability. -/
theorem TimeRange.optimum (ht : TimeRange T) :
    Tendsto (fun n => mass n (T n) 1 (fun _ => false)) atTop (𝓝 0) := by
  refine squeeze_zero (fun _ => sq_nonneg _) ?_ ht.low_zero
  intro n
  apply single_le_sum (f := mass n (T n) 1) (fun _ _ => sq_nonneg _)
  exact mem_filter.mpr ⟨Finset.mem_univ _,by rw [(weight_zero_iff _).mpr rfl];simp⟩

/-- The contrast in Section VI holds as soon as the square-root-scaled
duration tends to infinity and the exponential rate is zero.
The left and right tails use the two actual bit-string laws on the
same cubic objective. -/
theorem scaled_separation (ht : Tendsto (fun n : ℕ => √(n:ℝ)*T n) atTop atTop)
    (hr : Tendsto (fun n => log (T n)/n) atTop (𝓝 0)) {ε : ℝ} (he : 0 < ε) :
    Tendsto (fun n => outsideRight n (T n) ε) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => tail n (ε*n)) atTop (𝓝 0) ∧
    Tendsto (fun n => mass n (T n) 1 (fun _ => false)) atTop (𝓝 0) :=
  ⟨TimeRange.trapping ⟨ht,hr⟩ he,near_minimum he,TimeRange.optimum ⟨ht,hr⟩⟩

/-- Every fixed positive duration suffices in the physical units
of the original, unrescaled objective and driver. -/
theorem constant_trapping {t ε : ℝ} (ht : 0 < t) (he : 0 < ε) :
    Tendsto (fun n : ℕ => ∑ z : Fin n → Bool with (hammingWeight z:ℝ)/n ≤ 1-ε,
      ‖run n t 1 z‖^2) atTop (𝓝 0) :=
  (constant_duration ht).trapping he

end Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow.Trap
