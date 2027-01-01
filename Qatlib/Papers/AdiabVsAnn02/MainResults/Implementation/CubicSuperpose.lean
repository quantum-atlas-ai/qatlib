/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.CubicAnchor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Propagation of the two local amplitudes to an interior cut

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
variable {μ ν p l₀ r₀ : ℝ}
variable {σ D H G₀ W : ℝ} {I₁ I₂ : ℕ → ℕ}
variable {e : ℝ}

/-- At any moving interior sample the signed error is dominated by a
superposition of two slightly tilted comparison waves, with an arbitrarily
small coefficient and an exponentially small additive allowance. -/
theorem Branch.propagate (h : Branch U q t κ S A X) (hw : Wells q t θ φ) (hq : 3 ≤ q)
    (hl : Reach q t (weight θ) (weight φ) 1 d G₀)
    (hr : Reach q t (weight φ) (weight θ) (-1) e G₀)
    (ha : Accurate U q t (weight θ) (weight φ) S A)
    (hb : Accurate U q t (weight φ) (weight θ) S A)
    (hx : AtWell U q t (weight θ) (weight φ) α X)
    (hy : AtWell U q t (weight φ) (weight θ) β X)
    (hi : CutAt U (weight θ) (weight φ) I) (he : 0 < ε) :
    ∃ D H : ℝ, ∀ᶠ n in U,
      |difference n α β (X n)
        (capped q n t (weight θ) (weight φ) 1 d (S n) 0)
        (capped q n t (weight φ) (weight θ) (-1) e (S n) 0) (I n)| ≤
      cover n G₀ ε (capped q n t (weight θ) (weight φ) 1 d (S n) D)
        (capped q n t (weight φ) (weight θ) (-1) e (S n) H) (I n) := by
  obtain ⟨D,_,h₁⟩ := hl.comparison h.large h.shift ha α he
  obtain ⟨H,_,h₂⟩ := hr.comparison h.large h.shift hb β he
  obtain ⟨R,hR,hf⟩ := h.forbidden hw hq
  have hz := zoom_target h.large hl.start.1 (R+1)
  have hz' := zoom_target h.large hr.start.1 (-(R+1))
  have hp := zoom_position h.large hz
  have hp' := zoom_position h.large hz'
  refine ⟨D,H,?_⟩
  filter_upwards [h.low,h₁,h₂,hf,(eventually_ge_atTop 1).filter_mono h.large,
    (anchor_room hl.start hr.start hR).filter_mono h.large,
    hi.enclosed h.large hl.start.1 hr.start.1 R,
    hl.anchor h.large h.shift hx hz D he,hr.anchor h.large h.shift hy hz' H he,
    hr.remote hp S 0,hr.remote hp S H,hl.remote hp' S 0,hl.remote hp' S D]
    with n hn hu hv hg ht hm hk ha' hb' ha₀ ha₁ hb₀ hb₁
  refine compare_both hn.toState hn.time.2.le ht hm.1 (cover_left ha₀ ha₁ ha')
    (cover_right hb₀ hb₁ hb') ?_ hk.1.le hk.2.le
  intro i h₃ h₄
  have hn' := h₄.trans_le hm.1
  have hi' := Nat.zero_lt_of_lt h₃
  obtain ⟨h₅,h₆,h₇⟩ := hm.2 i h₃ h₄
  exact ⟨hg _ hn'.le h₅,hu _ ⟨hi',hn',h₆⟩,hv _ ⟨hi',hn',h₇⟩⟩

end TunnelingRate

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
