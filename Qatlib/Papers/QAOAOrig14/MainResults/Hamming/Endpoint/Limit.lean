/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Endpoint.Window
public import Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Endpoint.Outcome
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Individual terminal layer probabilities in the Schrödinger run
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
variable {a : ℝ} {T : ℕ → ℝ}

/-- The arbitrarily small residual comes solely from integrating the uniform
projection speed over the shrinking terminal segment. -/
theorem Window.total_limit (h : Window T) (ha : 0 < a) :
    Tendsto (fun n => total n (stop a n) (T n)) atTop (𝓝 (2640*a)) := by
  have h₀ := ((tendsto_const_nhds (x := (400:ℝ))).div_atTop
    tendsto_natCast_atTop_atTop).sqrt
  have hb := ((((h.slow.vanish.add (charge_zero ha)).add
    (h.price_zero ha)).add h₀).add_const (2640*a))
  simp only [zero_add,sqrt_zero] at hb
  refine hb.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hx : (n:ℝ)^10*stop a n = a := mul_div_cancel₀ _ (by positivity)
  unfold total tracking
  linarith only [hx]

/-- The same physical probability limit holds for any choice between
the two top weights, even one varying with n. -/
theorem Window.half (h : Window T) {w : ℕ → ℕ} (hw : ∀ n, paired n (w n)) :
    Tendsto (fun n => layer n (w n) (T n)) atTop (𝓝 (1/2)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let a := ε/20000
  have ha : 0 < a := by unfold a;positivity
  have hb : 9/2*(2640*a) < ε := by unfold a; linarith only [hε]
  have hh := (h.total_limit ha).const_mul (9/2)
  filter_upwards [eventually_ready (show (0:ℝ) < 1/10000 by norm_num),stop_inside ha,
    h.slow.1.eventually (eventually_gt_atTop 0),hh.eventually (gt_mem_nhds hb)]
    with n hn hd ht hl
  rw [Real.dist_eq]
  exact (born_bound (show Prepared n from hn) hd ht (hw n)).trans_lt hl

/-- The complete measured distribution is asymptotically supported
on the last two Hamming layers with probability one half each. -/
theorem Window.split (h : Window T) :
    Tendsto (fun n => layer n n (T n)) atTop (𝓝 (1/2)) ∧
    Tendsto (fun n => layer n (n-1) (T n)) atTop (𝓝 (1/2)) ∧
    Tendsto (fun n => lowerMass n (T n)) atTop (𝓝 0) := by
  have h₁ := h.half (w := fun n => n) (fun _ => Or.inl rfl)
  have h₂ := h.half (w := fun n => n-1) (fun _ => Or.inr rfl)
  refine ⟨h₁,h₂,?_⟩
  have he := (h₁.add h₂).const_sub 1
  norm_num at he
  refine he.congr' ?_
  filter_upwards [eventually_ge_atTop 10000] with n hn
  linarith only [three_masses hn (T n)]

end Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Endpoint
