/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.CubicFlatness
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Identification of every microscopic limit with its Gaussian profile

Ground-state and gap estimates for [AdiabVsAnn02],
arXiv:quant-ph/0201031v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation

open Qatlib.Papers.AdiabVsAnn02.MainResults
open Matrix Finset Real Filter Coherent Tunneling Triple ActionRate
open Qatlib.Papers.AdiabVsAnn02.MainResults.Tracking (position factor scale)
open scoped Topology ContDiff
variable {n m k i j q : ℕ} {s t a b c d x y z θ φ u v E C h ε δ κ : ℝ} {f g : ℕ → ℝ}

namespace TunnelingRate

open Qatlib.Papers.AdiabVsAnn02.MainResults.StrongField (clip clip_dot extend_clip)
variable {J : Set ℝ} {L M R ζ E₀ E₁ : ℝ} {w χ : ℕ → ℝ}
variable {r : ℝ}
variable {l : Filter ℕ} {U : Ultrafilter ℕ} {I J₁ : ℕ → ℕ}
  {X Y : ℕ → ℕ → ℝ} {S T Z A B K₁ K₂ : ℕ → ℝ} {α β γ : ℝ}
open Qatlib.Papers.AdiabVsAnn02.MainResults.Prefactor
  (margin band nearest nearest_nonneg margin_bounds potential_change)
variable {P : ℕ → Finset ℕ} {F G : ℝ → ℝ}

/-- All bounded local coordinate limits of the scaled vector. -/
def ProfileAt (U : Ultrafilter ℕ) (a γ α : ℝ) (X : ℕ → ℕ → ℝ) :=
  ∀ I : ℕ → ℕ, ∀ z : ℝ, Tendsto (fun n => zoom n a (I n)) U (𝓝 z) →
    Tendsto (fun n => X n (I n)/unitAt n) U (𝓝 (α*bell γ z))

/-- Every bounded local coordinate sees the same limiting quotient. -/
theorem Branch.amplitude_limit (h : Branch U q t κ S A X) (hw : Wing q t a b)
    (hc : Tendsto (anchorValue q t a b S X) U (𝓝 α))
    (hz : Tendsto (fun n => zoom n a (I n)) U (𝓝 z)) :
    Tendsto (fun n => amplitude q t a b S X n (I n)) U (𝓝 α) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  have hp : 0 < |z|+1 := by positivity
  filter_upwards [h.flat hw hp (half_pos he),
    hz.abs.eventually (gt_mem_nhds (lt_add_of_pos_right _ zero_lt_one)),
    Metric.tendsto_nhds.mp hc _ (half_pos he)] with n ht hi hs
  rw [Real.dist_eq] at hs ⊢
  exact (abs_sub_le _ (anchorValue q t a b S X n) _).trans_lt
    (by linarith only [ht _ hi.le,hs])

/-- On each well scale the actual state is Gaussian, with its central
coefficient left free until orthogonality and normalization are imposed. -/
theorem Branch.profile (h : Branch U q t κ S A X) (hw : Wing q t a b)
    (hc : Tendsto (anchorValue q t a b S X) U (𝓝 α)) :
    ProfileAt U a (curvatureAt q t a b) α X := by
  intro I z hz
  have he := h.amplitude_limit hw hc hz
  have hg := hw.gaussian h.large h.shift (tendsto_const_nhds (x := (0:ℝ))) hz
  apply (he.mul hg).congr'
  filter_upwards with n
  rw [amplitude,quotientAt,div_mul_eq_mul_div,div_mul_cancel₀ _
    (sample_pos q n t a b (S n) 0 (I n)).ne']

/-- The limit exists at every well without making a choice of eigenvector signs. -/
theorem Branch.has_profile (h : Branch U q t κ S A X) (hw : Wing q t a b) :
    ∃ α : ℝ, ProfileAt U a (curvatureAt q t a b) α X := by
  obtain ⟨α,ha⟩ := h.center_limit hw
  exact ⟨α,h.profile hw ha⟩

end TunnelingRate

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
