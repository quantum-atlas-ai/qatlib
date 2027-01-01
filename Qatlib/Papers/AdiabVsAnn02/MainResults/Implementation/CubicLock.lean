/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.CubicBasis
public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.CubicResonance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Matching of both finite energies and the unique limiting time displacement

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

/-- Each column has a nonzero coefficient, and the energy error is
transferable across the much smaller level splitting. -/
theorem Doublet.match_one (h : Doublet U q t κ S A B X Y) (hw : Wing q t a b)
    (hx : AtWell U q t a b α X) (hy : AtWell U q t a b μ Y)
    (he : α*α*wellArea q t a b+μ*μ*wellArea q t a b = 1) :
    Accurate U q t a b S A ∧ Accurate U q t a b S B := by
  have ht := h.close.mono fun n he => (abs_sub_comm (B n) (A n)).trans_le he
  by_cases ha : α = 0
  · have hm : μ ≠ 0 := by intro e; simp [ha,e] at he
    have hg := h.second.accurate hw hy hm
    exact ⟨hg.transfer ht,hg⟩
  have hf := h.first.accurate hw hx ha
  exact ⟨hf,hf.transfer h.close⟩

/-- Every one of the two eigenvalues agrees with the local expansions at
both ends to absolute error of order n⁻² in scaled units. -/
theorem Doublet.matching (h : Doublet U q t κ S A B X Y) (hw : Wells q t θ φ) (hq : 3 ≤ q) :
    (Accurate U q t (weight θ) (weight φ) S A ∧ Accurate U q t (weight θ) (weight φ) S B) ∧
    (Accurate U q t (weight φ) (weight θ) S A ∧ Accurate U q t (weight φ) (weight θ) S B) := by
  obtain ⟨α,β,μ,ν,hp⟩ := h.profiles hw hq
  obtain ⟨hl,hr⟩ := (h.orthogonal hw hq hp).columns
  exact ⟨h.match_one (wings hw hq).1 hp.xl hp.yl hl,h.match_one (wings hw hq).2 hp.xr hp.yr hr⟩

/-- Compare two simultaneously valid energy estimates at the same physical time. -/
theorem Accurate.shift (hl : Accurate U q t a b S A) (hr : Accurate U q t b a S A)
    (hd : Prefactor.drift q a < Prefactor.drift q b) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in U,
      |whenAt n t (S n)-whenAt n t (crossing q t a b)| ≤ C*step n^2 := by
  obtain ⟨L,hL,h₁⟩ := hl
  obtain ⟨R,hR,h₂⟩ := hr
  have he := sub_pos.mpr hd
  refine ⟨2*(L+R)/(Prefactor.drift q b-Prefactor.drift q a),by positivity,?_⟩
  filter_upwards [h₁,h₂] with n hn hm
  apply displacement (E := A n-bottom q t) hd
  · rw [← sub_add_eq_sub_sub]
    exact hn.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hR.le) (sq_nonneg _))
  rw [← sub_add_eq_sub_sub]
  exact hm.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hL.le) (sq_nonneg _))

/-- The first-order time displacement is independent of the selected
subsequence or of the balancing convention. -/
theorem Doublet.resonant (h : Doublet U q t κ S A B X Y) (hw : Wells q t θ φ) (hq : 3 ≤ q) :
    κ = crossing q t (weight θ) (weight φ) := by
  obtain ⟨⟨hl,_⟩,hr,_⟩ := h.matching hw hq
  obtain ⟨C,_,hc⟩ := hl.shift hr (drift_lt hw hq)
  have he := (step_limit.mono_left h.first.large).const_mul C
  rw [mul_zero] at he
  apply tendsto_nhds_unique h.first.shift
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hc,(eventually_ge_atTop 1).filter_mono h.first.large,
    he.eventually (gt_mem_nhds hε)] with n hn hi ht
  rw [whenAt,whenAt,add_sub_add_left_eq_sub,← mul_sub,abs_mul,abs_of_pos (step_pos hi),
    sq,mul_left_comm C] at hn
  rw [Real.dist_eq]
  exact lt_of_le_of_lt (le_of_mul_le_mul_left hn (step_pos hi)) ht

end TunnelingRate

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
