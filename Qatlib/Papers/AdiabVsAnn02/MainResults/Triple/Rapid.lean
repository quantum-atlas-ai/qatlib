/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Triple.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Ground-state change on an exponentially short interval for every q
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Triple

open Real Coherent Tunneling Matrix Finset
variable {n q : ℕ} {s u v : ℝ}

open Tracking Filter
open scoped Topology

/-- For each fixed penalty a single positive separation constant
works at every sufficiently large n. -/
theorem rapid (hq : 3 ≤ q) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ n : ℕ in atTop, Window q n a := by
  obtain ⟨a,b,ha,hb,H⟩ := supports hq
  have h₁ : Tendsto (fun n => width n*((q:ℝ)/2+2)) atTop (𝓝 0) := by
    simpa only [zero_mul] using width_limit.mul_const ((q:ℝ)/2+2)
  have h₂ : Tendsto (fun n => 128*width n) atTop (𝓝 0) := by
    simpa only [mul_zero] using width_limit.const_mul 128
  refine ⟨a/2,half_pos ha,?_⟩
  filter_upwards [eventually_ge_atTop 1000000,
    width_limit.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/10000)),
    h₁.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/1000)),
    h₂.eventually (gt_mem_nhds ha),(loss_limit q b).eventually (gt_mem_nhds ha)]
    with n hn hw hu he hε
  exact finite_window hq hn ha hb H hw.le hu.le he.le hε.le

/-- The transfer is expressed in terms of the actual finite Hamiltonian
and its problem diagonal, independent of any choice of smooth eigenvectors. -/
theorem rapid_change (hq : 3 ≤ q) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ n : ℕ in atTop, ∃ s t : ℝ,
      s ∈ Set.Icc (0:ℝ) 1 ∧ t ∈ Set.Icc (0:ℝ) 1 ∧
      0 < t-s ∧ t-s ≤ 2*exp (-(n:ℝ)/8160102) ∧
      ∀ x y, Ground (symH q n s) x → Ground (symH q n t) y →
        a ≤ 8/(n:ℝ)^3*(mean x (symHP q n)-mean y (symHP q n)) := by
  obtain ⟨a,ha,h⟩ := rapid hq
  refine ⟨a,ha,?_⟩
  filter_upwards [h,eventually_ge_atTop 10000] with n hw hn
  obtain ⟨s,t,hs,ht,he,hc⟩ := hw
  have hh := width_bounds hn
  refine ⟨s,t,hs,ht,by linarith only [he,hh.1],by linarith only [he,hh.2],?_⟩
  intro x y hx hy
  rw [mul_sub]
  exact hc x y hx hy

end Qatlib.Papers.AdiabVsAnn02.MainResults.Triple
