/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.Eigen
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Lifting the finite clock and tuning bounds to families

We study the Hamiltonian and search guarantees of [ChakrabortyEtAl2016].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.SpatialWalk15.MainResults.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
variable {V : Type} [Fintype V] [DecidableEq V]
variable {H A B : Matrix V V ℂ} {s w x y z u v : EuclideanSpace ℂ V}
variable {a b c d r t ε σ δ η : ℝ}


open Asymptotics

variable {ι : Type*} {l : Filter ι}

/-- Select parameters on the tail where a pair is known to exist. -/
theorem choose_schedule {P : ι → ℝ → ℝ → Prop} (h : ∀ᶠ i in l, ∃ a t, P i a t) :
    ∃ a t : ι → ℝ, ∀ᶠ i in l, P i (a i) (t i) := by
  classical
  have ha : ∀ i, ∃ a t, (∃ b u, P i b u) → P i a t := by
    intro i
    by_cases hi : ∃ b u, P i b u
    · obtain ⟨b,u,hu⟩ := hi
      exact ⟨b,u,fun _ => hu⟩
    exact ⟨0,0,fun he => (hi he).elim⟩
  choose a t ht using ha
  exact ⟨a,t,h.mono ht⟩

/-- The shift by the unscaled generator is bounded. -/
theorem bounded_shift {f : ι → ℝ} (hc : 0 ≤ c)
    (h : ∀ᶠ i in l, 1/(1+c) ≤ f i ∧ f i ≤ 1/(1-c)) :
    (fun i => f i - 1) =O[l] (fun _ => (1:ℝ)) := by
  refine IsBigO.of_bound (1 + 1/(1-c)) ?_
  filter_upwards [h] with i hi
  have hp : 0 < f i := lt_of_lt_of_le (by positivity) hi.1
  rw [norm_one,mul_one,Real.norm_eq_abs,abs_le]
  constructor <;> linarith [hi.2]

/-- A positive lower bound and fixed upper bound on εt give the
two-sided inverse-overlap complexity, even along subsequences. -/
theorem inverse_clock {f g : ι → ℝ}
    (h : ∀ᶠ i in l, 0 < f i ∧ Real.pi/2 ≤ f i*g i ∧ f i*g i ≤ b) :
    g =Θ[l] (fun i => (f i)⁻¹) := by
  have hv : ∀ᶠ i in l, 0 < f i ∧ 0 < g i ∧ 1 ≤ f i*g i ∧ f i*g i ≤ b := by
    filter_upwards [h] with i hi
    obtain ⟨hf,ht,hu⟩ := hi
    have hs : 1 ≤ f i*g i := le_trans (by linarith [Real.pi_gt_three]) ht
    refine ⟨hf,?_,hs,hu⟩
    by_contra! he
    linarith [mul_nonpos_of_nonneg_of_nonpos hf.le he]
  constructor
  · refine IsBigO.of_bound b ?_
    filter_upwards [hv] with i hi
    rcases hi with ⟨hf,hg,_,hh⟩
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hg,abs_of_pos (inv_pos.mpr hf),
      ← div_eq_mul_inv,le_div_iff₀ hf,mul_comm]
    exact hh
  refine IsBigO.of_bound 1 ?_
  filter_upwards [hv] with i hi
  rcases hi with ⟨hf,hg,hh,_⟩
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hg,abs_of_pos (inv_pos.mpr hf),
    one_mul,← one_div,div_le_iff₀ hf,mul_comm]
  exact hh

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
