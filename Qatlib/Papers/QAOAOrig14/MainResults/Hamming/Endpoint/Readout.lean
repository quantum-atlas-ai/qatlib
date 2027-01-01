/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Endpoint.Variation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Moving events and two explicit full-register probability laws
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

open Filter
open scoped Topology
variable {T : ℕ → ℝ}

/-- The comparison law is a genuine nonnegative mass function. -/
theorem target_nonneg (n : ℕ) (z : Fin n → Bool) : 0 ≤ target n z := by
  unfold target
  split_ifs <;> positivity

/-- An arbitrary family of events may be chosen after specifying the register size.
The two-layer formula approximates its Born probability in absolute error. -/
theorem Window.event (h : Window T) (A : (n : ℕ) → Finset (Fin n → Bool)) :
    Tendsto (fun n => (∑ z ∈ A n, Slow.mass n (T n) 1 z) - ∑ z ∈ A n, target n z)
      atTop (𝓝 0) := by
  have hb := h.variation_zero.const_mul 2
  rw [mul_zero] at hb
  refine squeeze_zero_norm (fun n => ?_) hb
  rw [Real.norm_eq_abs,← sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hp := Finset.sum_le_sum_of_subset_of_nonneg
    (show A n ⊆ Finset.univ from subset_univ _) (fun z _ _ =>
      abs_nonneg (Slow.mass n (T n) 1 z-target n z))
  unfold variation
  linarith only [hp]

/-- A normalized formula for each one-flip string at a varying size. -/
theorem Window.flip (h : Window T) {z : (n : ℕ) → Fin n → Bool}
    (hz : ∀ᶠ n : ℕ in atTop, hammingWeight (z n) = n-1) :
    Tendsto (fun n => n*Slow.mass n (T n) 1 (z n)) atTop (𝓝 (1/2:ℝ)) := by
  refine h.split.2.1.congr' ?_
  filter_upwards [hz,eventually_ge_atTop 1] with n hn hk
  exact (one_flip hk hn _).symm

/-- The relative phase also converges, in the precise sense that the
signed difference of the two complex layer amplitudes tends to zero.
This statement does not fix a common global phase. -/
theorem Window.coherence (h : Window T) :
    Tendsto (fun n => evolved n (T n) 1 (Fin.last n)-evolved n (T n) 1 (penult n))
      atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let a := ε/10000
  have ha : 0 < a := by unfold a; positivity
  have hb : 3*(2640*a) < ε := by unfold a; linarith only [hε]
  have hh := (h.total_limit ha).const_mul 3
  filter_upwards [eventually_ready (show (0:ℝ) < 1/10000 by norm_num),stop_inside ha,
    h.slow.1.eventually (eventually_gt_atTop 0),hh.eventually (gt_mem_nhds hb)]
    with n hn hd ht hl
  rw [dist_zero_right]
  have hx := (PiLp.norm_apply_le _ (Fin.last n)).trans
    (terminal (show Prepared n from hn) hd ht (penult n) (Or.inr rfl))
  rw [PiLp.sub_apply,twin_in hn.1 _ (Fin.last n) (Or.inl rfl)] at hx
  exact hx.trans_lt hl

end Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Endpoint
