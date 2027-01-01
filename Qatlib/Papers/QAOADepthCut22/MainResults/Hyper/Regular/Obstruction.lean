/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Regular.Coupling
public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Regular.Optimized

@[expose] public section

/-!
# A conditional regular-model obstruction for Section 8.6

The supplied gap and endpoint concern near-optimal classical
solutions of coupled regular instances. The assumed benchmark
M is in signed energy per vertex. The QAOA loss follows from
those classical hypotheses, with no premise about measured tails
or algorithmic success. The intended application is even arity
at least four. The deduction itself needs no parity restriction.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Regular

open Filter Topology Sampling

variable {k p D L : ℕ} [NeZero k] {P η ρ a b θ : ℝ}

/-- A single fixed mesh of sufficient fineness controls every
angle pair at its given degree and depth. -/
theorem coupled_bound {S : ℕ → Law k D L} (hD : 0 < D) (hab : a < b) (hb : b < 1)
    (hstep : 4 * ρ * (↑(((k+1)*(D+1))^p * (k+1)) : ℝ) ≤ b - a)
    (h : Coupling S p ρ a b θ) (β γ : Fin p → ℝ) :
    (finiteValue k β γ D).re ≤ θ / densityScale k D := by
  have ht := tree_bound β γ hD hab hb hstep (h.to_grids hD)
  have hs : 0 < scale k D := by unfold scale; positivity
  exact le_of_not_gt fun h' =>
    ht.not_gt (add_lt_add_right (mul_lt_mul_of_pos_right h' hs) _)

/-- A positive relative loss at the classical energy threshold
survives the degree limit and the optimization over fixed angles.
The mesh length L may depend on the edit allowance, depth and
degree, but is chosen before taking graph size to infinity. -/
theorem coupled_loss {M : ℕ → ℝ} (hP : 0 < P)
    (hM : Tendsto (fun D => M D / densityScale k D) atTop (𝓝 P))
    (hg : ∀ᶠ D in atTop, ∃ a b : ℝ, 0 < a ∧ a < b ∧ b < 1 ∧
      ∀ ρ : ℝ, 0 < ρ → ∃ (L : ℕ) (S : ℕ → Law k D L), Coupling S p ρ a b ((1-η)*M D)) :
    best k p / P ≤ 1 - η := by
  apply relative_loss hP hM
  filter_upwards [eventually_gt_atTop (0:ℕ),hg] with D hD h
  obtain ⟨a,b,ha,hab,hb,hpaths⟩ := h
  refine ⟨a,b,ha,hab,hb,fun ρ hρ => ?_⟩
  obtain ⟨L,S,hS⟩ := hpaths ρ hρ
  refine ⟨L,?_⟩
  rw [← mul_div_assoc]
  exact hS.to_grids hD

/-- Conditional conclusion at the end of Section 8.6. Neither a
regular analogue of the coupled gap nor the asymptotic classical
benchmark is proved here. The overlap interval and the grid can
change with the degree and depth. The relative loss η is fixed. -/
theorem regular_obstruction {M : ℕ → ℝ} (hP : 0 < P) (hη : 0 < η)
    (hM : Tendsto (fun D => M D / densityScale k D) atTop (𝓝 P))
    (hg : ∃ᶠ p : ℕ in atTop, ∀ᶠ D in atTop, ∃ a b : ℝ, 0 < a ∧ a < b ∧ b < 1 ∧
      ∀ ρ : ℝ, 0 < ρ → ∃ (L : ℕ) (S : ℕ → Law k D L), Coupling S p ρ a b ((1-η)*M D)) :
    ¬ Tendsto (fun p => best k p / P) atTop (𝓝 1) := by
  intro ht
  have hx : 1 - η < 1 := sub_lt_self _ hη
  obtain ⟨p,hpaths,hp⟩ := (hg.and_eventually (ht.eventually (Ioi_mem_nhds hx))).exists
  exact (coupled_loss hP hM hpaths).not_gt hp

end Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Regular
