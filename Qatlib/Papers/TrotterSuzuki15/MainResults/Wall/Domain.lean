/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Wall.Saw
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The punctured packet domain and norm convergence
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Wall

open Filter Set
open scoped Topology ContDiff
open DomainFlow DomainFlow.Gauge MeasureTheory UniformSpace
variable {δ x y t C ε : ℝ} {n m : ℕ} {v f g : Packet}


/-- Smooth packets supported away from the reset points.
The common operator domain imposes no condition on the
ambient initial state in the completion. -/
def domain (δ : ℝ) : Submodule ℂ Packet where
  carrier := {f | ∀ x : ℝ, detector δ x = 0 → ∀ᶠ y in 𝓝 x, f y = 0}
  zero_mem' := by simp
  add_mem' := by
    intro f g hf hg x hx
    filter_upwards [hf x hx,hg x hx] with y hy hy'
    simp [hy,hy']
  smul_mem' := by
    intro c f hf x hx
    filter_upwards [hf x hx] with y hy
    simp [hy]

/-- A vector in the common Lie domain. -/
abbrev Test (δ : ℝ) := ↥(domain δ)

/-- Differentiation preserves vanishing in a neighborhood
of each excluded location. -/
theorem diff_mem (hf : f ∈ domain δ) : diff f ∈ domain δ := by
  intro x hx
  filter_upwards [eventually_eventually_nhds.mpr (hf x hx)] with y hy
  exact (f.derivative y).unique ((hasDerivAt_const y (0:ℂ)).congr_of_eventuallyEq hy)

/-- Multiplication by a scalar function preserves the domain
whenever the product is a smooth packet. -/
theorem mul_mem (hf : f ∈ domain δ) {u : ℝ → ℂ}
    (he : ∀ x, g x = u x * f x) : g ∈ domain δ := by
  intro x hx
  filter_upwards [hf x hx] with y hy
  rw [he,hy,mul_zero]

/-- Integral formula for the inherited packet norm. -/
theorem square (f : Packet) : ‖f‖^2 = ∫ x : ℝ, ‖f x‖^2 := by
  change ‖embed f‖^2 = _
  rw [← real_inner_self_eq_norm_sq,MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [embed_ae f] with x hx
  rw [hx,real_inner_self_eq_norm_sq]

/-- Dominated packet errors converging pointwise off the countable
set of reset locations converge to zero in the Hilbert norm. -/
theorem dominated (hδ : 0 < δ) (f : Packet) (u : ℕ → Packet)
    (hb : ∀ n x, ‖u n x‖ ≤ ‖f x‖)
    (hv : ∀ x : ℝ, detector δ x ≠ 0 → ∀ᶠ n : ℕ in atTop, u n x = 0) :
    Tendsto (fun n => ‖u n‖) atTop (𝓝 0) := by
  have hn : ∀ᵐ x : ℝ, detector δ x ≠ 0 := by
    rw [ae_iff]
    simpa only [not_not] using (countable_resets hδ).measure_zero volume
  have h : Tendsto (fun n => ∫ x : ℝ, ‖u n x‖^2) atTop (𝓝 (∫ _ : ℝ, (0:ℝ))) := by
    refine tendsto_integral_of_dominated_convergence (fun x => ‖f x‖^2)
      (fun n => ((u n).smooth.continuous.norm.pow 2).aestronglyMeasurable)
      (f.mem.integrable_norm_pow (by decide)) ?_ ?_
    · intro n
      exact Eventually.of_forall (fun x => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hb n x) _)
    filter_upwards [hn] with x hx
    exact tendsto_const_nhds.congr' ((hv x hx).mono fun n he => by simp [he])
  simpa only [integral_zero,← square,Real.sqrt_zero,Real.sqrt_sq (norm_nonneg _)]
    using h.sqrt

end Qatlib.Papers.TrotterSuzuki15.MainResults.Wall
