/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Cavity.FieldsLimit
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The base limit after exposing finitely many sites

Only a normalized weighted mean is raised to a large power. The
number of sites remaining is n−r for a fixed r, while each edge
still uses the original normalization.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Cavity


open Definitions Message

variable {p : ℕ}

open Filter Topology

theorem power_limit (r : ℕ) {z : ℕ → ℂ} {v : ℂ}
    (h : Tendsto (fun n : ℕ => (n:ℂ) * (z n - 1)) atTop (𝓝 v)) :
    Tendsto (fun n => z n ^ (n-r)) atTop (𝓝 (Complex.exp v)) := by
  have hp : Tendsto (fun n => z n ^ n) atTop (𝓝 (Complex.exp v)) := by
    apply (Complex.tendsto_one_add_pow_exp_of_tendsto h).congr
    intro n
    simp
  have he := hp.div ((tends_one h).pow r) (by simp)
  rw [one_pow,div_one] at he
  refine he.congr' ?_
  filter_upwards [eventually_ge_atTop r,(tends_one h).eventually_ne one_ne_zero] with n hn hz
  change z n ^ n / z n ^ r = _
  rw [div_eq_mul_inv,← pow_sub₀ _ hz hn]

/-- All edge inputs needed for the finite alphabet. -/
def regular (γ : Fin p → ℝ) (g : ℕ → ℝ → ℂ) : Prop :=
  (∀ n, g n 0 = 1) ∧ (∀ n x y, ‖interaction γ (g n) x y‖ ≤ 1) ∧
    ∀ x, tangent (fun n => interaction γ (g n) x) (covariance γ x)

/-- The induction predicate permits any fixed number of exposed sites
and any contractive boundary sequence with a first-order limit. -/
def converges (β γ : Fin p → ℝ) (g : ℕ → ℝ → ℂ) (t : ℕ) : Prop :=
  ∀ (r : ℕ) (u : ℕ → Bits p → ℂ) (d : Bits p → ℂ),
    (∀ n x, ‖u n x‖ ≤ 1) → tangent u d →
    Tendsto (fun n => Z β γ (g n) t (n-r) (u n)) atTop (𝓝 (response β γ t d))

variable {g : ℕ → ℝ → ℂ} {γ : Fin p → ℝ}

theorem regular.bound (h : regular γ g) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ᶠ n in atTop, ∀ x, controlled n L (interaction γ (g n) x) := by
  obtain ⟨L,hL,he⟩ := eventually_bounded
    (z := fun n (a : Bits p × Bits p) => change n (interaction γ (g n) a.1) a.2)
    (u := fun a => covariance γ a.1 a.2) (fun a => h.2.2 a.1 a.2)
  exact ⟨L,hL,he.mono fun n hn x => ⟨h.2.1 n x,fun y => hn (x,y)⟩⟩

theorem limit_zero (β : Fin p → ℝ) (h : regular γ g) : converges β γ g 0 := by
  intro r u d _ hd
  simp only [partition_zero β γ (h.1 _),response_zero]
  apply power_limit
  have he := tendsto_finsetSum (histories p 0) fun x _ => (hd x).const_mul (f β x)
  refine he.congr fun n => ?_
  conv_rhs => rw [← total_zero β,← Finset.sum_sub_distrib,Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by simp only [change,field];ring

end Qatlib.Papers.QAOADepthCut22.MainResults.Cavity
