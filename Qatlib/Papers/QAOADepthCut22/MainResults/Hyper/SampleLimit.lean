/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.JointScore
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

/-!
# From random regular samples to the high-girth coefficient

At fixed degree, arity and depth we can take the graph size to
infinity first. This respects any positive logarithmic cutoff.
The assumptions below concern an actual probability law and a tail
estimate for the measured objective. They are not a definition of an
overlap gap or an inference of the estimate from such a gap.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Sampling

open Filter Topology

variable {p k D : ℕ} (β γ : Fin p → ℝ)

/-- Any positive coefficient in a logarithmic depth cutoff suffices
when depth is held fixed and the number of sites grows without bound. -/
theorem cutoff (p : ℕ) {n : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ j in atTop, (p:ℝ) < ε * Real.log (n j : ℝ) := by
  have he : Tendsto (fun j => Real.log (n j : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hn)
  filter_upwards [he.eventually (eventually_gt_atTop ((p:ℝ)/ε))] with j hj
  exact (div_lt_iff₀' hε).mp hj

/-- Sampling hypotheses for one coefficient. Both the large-girth
mass and the measured upper tail refer to the same regular law.
The two positive constants may depend on the fixed degree and depth. -/
def sampleBound (k D : ℕ) (B : ℝ) : Prop :=
  ∃ (S : ℕ → Draw k D) (ε α : ℝ), 0 < ε ∧ 0 < α ∧
    Tendsto (fun j => (S j).sites) atTop atTop ∧
    (∃ᶠ j in atTop, α ≤ girthMass (S j) p) ∧
    ∀ δ : ℝ, 0 < δ → ∀ᶠ j in atTop, (p:ℝ) < ε * Real.log ((S j).sites : ℝ) →
      joint β γ (S j) (target k D B) < δ

variable [NeZero k]

/-- If measured upper tails become arbitrarily small relative to
the high-girth mass, the finite-degree coefficient obeys the cutoff.
No absolute lower bound on the mass is needed for this version. -/
theorem relative_bound (hD : 0 < D) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ δ : ℝ, 0 < δ → ∃ S : Draw k D,
      joint β γ S (target k D B) < girthMass S p * δ) :
    (finiteValue k β γ D).re ≤ B := by
  by_contra! hx
  have hs : 0 < scale k D := by unfold scale; positivity
  have ht : target k D B < target k D (finiteValue k β γ D).re :=
    add_lt_add_right (mul_lt_mul_of_pos_right hx hs) _
  obtain ⟨S,hS⟩ := h _ (sub_pos.mpr ht)
  exact (excess_le_joint β γ S hD (show 0 ≤ target k D B by unfold target; positivity)).not_gt hS

/-- A nonvanishing probability of large girth and a vanishing joint
tail below the logarithmic depth threshold imply a bound on the
coefficient shared by all large-girth regular instances of this degree. -/
theorem finite_bound (hD : 0 < D) {B : ℝ} (hB : 0 ≤ B)
    (h : sampleBound β γ k D B) : (finiteValue k β γ D).re ≤ B := by
  obtain ⟨S,ε,α,hε,hα,hn,hg,ht⟩ := h
  refine relative_bound β γ hD hB fun δ hδ => ?_
  obtain ⟨j,hg',hn',ht'⟩ := (hg.and_eventually
    ((cutoff p hn hε).and (ht (α*δ) (mul_pos hα hδ)))).exists
  exact ⟨S j,(ht' hn').trans_le (mul_le_mul_of_nonneg_right hg' hδ.le)⟩

end Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Sampling
