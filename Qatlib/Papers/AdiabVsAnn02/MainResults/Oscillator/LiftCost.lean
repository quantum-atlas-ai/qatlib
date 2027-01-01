/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Oscillator.Lift
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Finite and asymptotic kinetic charges of the moving spin direction
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Oscillator

open Real

open Critical Bifurcation BushGap Finset Filter
open scoped Topology

variable {n i j k m p : ℕ} {s a b h u v x y z α β d r e ε δ : ℝ}
open Coherent Tunneling Matrix
variable {f g c : ℕ → ℝ} {F G : ℕ → ℝ × ℝ} {A B : ℝ × ℝ}
variable {q : Bool} {B₀ E L μ T K R : ℝ}
variable {D : Grid}
variable {l o : ℕ}

variable {U : Ultrafilter ℕ} {S X Y : ℕ → ℝ} {I J : ℕ → ℕ}
open ActionRate (all_choices compact_limit select)

/-- Charging the mass of both ends of each edge counts each site at most twice. -/
theorem charge_mass (n : ℕ) (f : ℕ → ℝ) :
    (∑ i ∈ range n, (f i^2+f (i+1)^2)) ≤ 2*mass₁ n f := by
  have h₀ : (∑ i ∈ range n, f i^2) ≤ mass₁ n f := by
    rw [mass₁,sum_range_succ]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have h₁ : (∑ i ∈ range n, f (i+1)^2) ≤ mass₁ n f := by
    rw [mass₁,sum_range_succ']
    exact le_add_of_nonneg_right (sq_nonneg _)
  rw [sum_add_distrib,two_mul]
  exact add_le_add h₀ h₁

/-- Total physical energy of a lifted trial. The additional term is
controlled by its mass rather than the number of coarse intervals. -/
theorem lift_cost (hn : 1 ≤ n) (hs : s ∈ Set.Ioo (0:ℝ) 1) (β : ℝ) (f : ℕ → ℝ) :
    form n s β (lift n s f) ≤ weighted n (weight n s β) f+motion n s f+
      2*turn n s*mass₁ n f := by
  have hm := sum_le_sum (s := range n) fun i hi =>
    link_lift hn (mem_range.mp hi).le hs f
  rw [sum_add_distrib,← mul_sum] at hm
  have ht := mul_le_mul_of_nonneg_left (charge_mass n f)
    (show 0 ≤ turn n s by unfold turn;positivity)
  simp only [form,layer_lift,weighted,motion]
  linarith only [hm,ht]

/-- The scalar kinetic part is nonnegative on the physical time interval. -/
theorem motion_nonneg (hs : s ≤ 1) (n : ℕ) (f : ℕ → ℝ) : 0 ≤ motion n s f :=
  sum_nonneg fun i _ =>
    mul_nonneg (div_nonneg (tension_nonneg hs n i) (sq_nonneg _)) (sq_nonneg _)

/-- Lifting costs an arbitrarily small relative error along a critical sequence. -/
theorem Window.negligible (w : Window U S α β) (he : 0 < ε) :
    ∀ᶠ n in U, ∀ f, form n (S n) β (lift n (S n) f) ≤
      (1+ε)*(weighted n (weight n (S n) β) f+motion n (S n) f) := by
  filter_upwards [w.inside,w.mass_le,(eventually_ge_atTop 1).filter_mono w.large,
    w.turn_zero.eventually (gt_mem_nhds (half_pos he))] with n hs hm hn ht f
  have hh : 2*turn n (S n) ≤ ε := by linarith only [ht]
  have hv := mul_le_mul hh (hm f) (mass₁_nonneg n f) he.le
  linarith only [lift_cost hn hs β f,hv,mul_nonneg he.le (motion_nonneg hs.2.le n f)]

/-- Every scalar trial has a physical lift with uniform relative error. -/
theorem Window.refined (w : Window U S α β) (hc : D.Covers α β c) (he : 0 < ε) :
    ∀ᶠ n in U, ∀ l p, Fit D n l p → ∀ f, Dirichlet D.last f →
      form n (S n) β (lift n (S n) (sample D.last l p f)) ≤
        p*((1+ε)^2*D.cost c f) := by
  filter_upwards [w.negligible he,w.sample_weight hc he,w.sample_motion D he]
    with n hl hu hv l p d f hf
  refine (hl _).trans ((mul_le_mul_of_nonneg_left
    (add_le_add (hu l p d f hf) (hv l p d f hf)) (by positivity : 0 ≤ 1+ε)).trans_eq ?_)
  rw [Grid.cost]
  ring

end Qatlib.Papers.AdiabVsAnn02.MainResults.Oscillator
