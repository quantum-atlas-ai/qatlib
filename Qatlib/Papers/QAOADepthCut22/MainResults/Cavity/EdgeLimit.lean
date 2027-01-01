/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Cavity.Convergence
public import Qatlib.Papers.QAOADepthCut22.MainResults.Message.Readout
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The averaged marked edge of the complete graph

Mark the two endpoints of the energy insertion. Their joint field
on the remaining sites has an additive first-order limit, so its
response factorizes into the two stabilized tree messages.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Cavity


open Definitions Message

variable {p : ℕ}

open Filter Topology

/-- Interaction of each remaining site with two fixed endpoints. -/
def boundary (γ : Fin p → ℝ) (g : ℝ → ℂ) (a b c : Bits p) :=
  interaction γ g a c * interaction γ g b c

variable {γ : Fin p → ℝ} {g : ℕ → ℝ → ℂ}

theorem two_limit (β : Fin p → ℝ) (h : regular γ g) (a b : Bits p) :
    Tendsto (fun n => Z β γ (g n) p (n-2) (boundary γ (g n) a b))
      atTop (𝓝 (H β γ p a * H β γ p b)) := by
  have hu (n : ℕ) (x : Bits p) : ‖boundary γ (g n) a b x‖ ≤ 1 := by
    rw [boundary,norm_mul]
    simpa only [one_mul] using mul_le_mul (h.2.1 n a x) (h.2.1 n b x) (norm_nonneg _) zero_le_one
  have he := all_levels β h p 2 _ _ hu ((h.2.2 a).mul (h.2.2 b))
  rw [response_add,response_vertex β γ ((depth_bound a).trans (Nat.le_succ p)),
    response_vertex β γ ((depth_bound b).trans (Nat.le_succ p))] at he
  exact he

/-- Rescale the single marked-edge response by √n before summing. -/
def marked (β γ : Fin p → ℝ) (n : ℕ) (g r : ℝ → ℂ) :=
  ∑ a, ∑ b, zz (a (middle p)) (b (middle p)) * f β a * f β b *
    interaction γ r a b * Z β γ g p (n-2) (boundary γ g a b)

/-- For n vertices there are choose(n,2) unordered pairs. The two
factors of √n come from the Hamiltonian scale and marked response. -/
def energyDensity (β γ : Fin p → ℝ) (n : ℕ) (g r : ℝ → ℂ) :=
  (n.choose 2 : ℂ) / (n:ℂ)^2 * marked β γ n g r

theorem marked_limit (β : Fin p → ℝ) (h : regular γ g) {r : ℕ → ℝ → ℂ}
    (hr : ∀ x, Tendsto (fun n => r n x) atTop (𝓝 (Complex.I * (x:ℂ)))) :
    Tendsto (fun n => marked β γ n (g n) (r n)) atTop
      (𝓝 (∑ a, ∑ b, Complex.I * (zz (a (middle p)) (b (middle p)) *
        weight β γ p a * weight β γ p b * (dot (Gamma γ) a b : ℂ)))) := by
  refine tendsto_finsetSum _ fun a _ => tendsto_finsetSum _ fun b _ => ?_
  have he := ((hr (dot (Gamma γ) a b)).const_mul
    (zz (a (middle p)) (b (middle p)) * f β a * f β b)).mul (two_limit β h a b)
  unfold interaction
  convert he using 2
  simp only [weight]
  ring

/-- The limit agrees with the infinite-degree readout for all fixed angles. -/
theorem energyDensity_limit (β : Fin p → ℝ) (h : regular γ g) {r : ℕ → ℝ → ℂ}
    (hr : ∀ x, Tendsto (fun n => r n x) atTop (𝓝 (Complex.I * (x:ℂ)))) :
    Tendsto (fun n => energyDensity β γ n (g n) (r n)) atTop (𝓝 (nuPInf β γ)) := by
  have he := (coefficient_limit 0 2).mul (marked_limit β h hr)
  simp only [Nat.sub_zero,Nat.factorial_two,Nat.cast_ofNat,← Finset.mul_sum] at he
  unfold energyDensity
  rw [infinite_readout]
  convert he using 2
  ring

end Qatlib.Papers.QAOADepthCut22.MainResults.Cavity
