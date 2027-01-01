/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.CubicWall
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Orient the two barrier intervals past a common action cut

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

/-- A comparison wave from a traverses the cut and is removed at d
before reaching the other well b. -/
structure Reach (q : ℕ) (t a b σ d G₀ : ℝ) : Prop extends Wing q t a b where
  sign : σ = 1 ∨ σ = -1
  cap : d ∈ lane a b
  ahead : 0 < σ*(d-a)
  past : 0 < σ*(b-d)
  loss : G₀ < path q t a b d

/-- The directed bound on the grid is equivalent to membership in
the corresponding closed interval. -/
theorem Reach.between (h : Reach q t a b σ d G₀) (hx : 0 ≤ σ*(x-a))
    (hd : σ*(x-d) ≤ 0) : x ∈ Set.uIcc a d := by
  have he := h.ahead
  rcases h.sign with rfl|rfl
  · rw [Set.uIcc_of_le (by linarith only [he] : a ≤ d)]
    constructor <;> linarith only [hx,hd]
  rw [Set.uIcc_of_ge (by linarith only [he] : d ≤ a)]
  constructor <;> linarith only [hx,hd]

/-- Uniform analytic estimates are available up to the cap. -/
theorem Reach.zone (h : Reach q t a b σ d G₀) : Zone a b (Set.uIcc a d) :=
  ⟨isCompact_uIcc,Set.ordConnected_uIcc,(lane_convex _ _).uIcc_subset h.center h.cap⟩

/-- An absolute phase can be used at all inner points. -/
theorem lanes (hw : Wells q t θ φ) (hx : x ∈ Set.Ioo (weight θ) (weight φ)) :
    x ∈ lane (weight θ) (weight φ) ∧ x ∈ lane (weight φ) (weight θ) := by
  obtain ⟨hl,hr,he⟩ := locations hw
  have ht : x ∈ Set.Ioo (0:ℝ) 1 := ⟨hl.1.trans hx.1,hx.2.trans hr.2⟩
  refine ⟨⟨ht,?_⟩,⟨ht,?_⟩⟩
  · rw [turn,ite_eq_left he]
    exact sub_pos.mpr hx.2
  rw [turn,ite_eq_right he.not_gt]
  exact sub_pos.mpr hx.1

/-- Strict increase of the unsigned action inside the barrier. -/
theorem inner_strict (hw : Wells q t θ φ) (hx : weight θ < x) (hy : y < weight φ)
    (hxy : x < y) : primitive q t x < primitive q t y := by
  have hi (z : ℝ) (hz : z ∈ Set.Icc x y) :
      z ∈ Set.Ioo (weight θ) (weight φ) := ⟨hx.trans_le hz.1,hz.2.trans_lt hy⟩
  obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope (primitive q t) (momentum q t) hxy
    (fun u hu => (primitive_deriv q hw.1.2 (lanes hw (hi u hu)).1.1).continuousAt.continuousWithinAt)
    (fun u hu => primitive_deriv q hw.1.2 (lanes hw (hi u (Set.Ioo_subset_Icc_self hu))).1.1)
  rw [eq_div_iff (sub_pos.mpr hxy).ne'] at he
  exact sub_pos.mp ((mul_pos (core_positive hw (hi z (Set.Ioo_subset_Icc_self hz)))
    (sub_pos.mpr hxy)).trans_eq he)

/-- Place one cap on either side of a common median, with a strictly
larger action at each cap. -/
theorem reaches (hw : Wells q t θ φ) (hq : 3 ≤ q) :
    ∃ c d e : ℝ, c ∈ Set.Ioo (weight θ) (weight φ) ∧ c < d ∧ e < c ∧
      path q t (weight θ) (weight φ) c = instantonAction q t θ φ/2 ∧
      path q t (weight φ) (weight θ) c = instantonAction q t θ φ/2 ∧
      Reach q t (weight θ) (weight φ) 1 d (instantonAction q t θ φ/2) ∧
      Reach q t (weight φ) (weight θ) (-1) e (instantonAction q t θ φ/2) := by
  obtain ⟨c,hc,h₁,h₂⟩ := median hw
  obtain ⟨d,hd,hd'⟩ := exists_between hc.2
  obtain ⟨e,he,he'⟩ := exists_between hc.1
  obtain ⟨hl,hr⟩ := wings hw hq
  obtain ⟨hc₁,hc₂⟩ := lanes hw hc
  have hu := (lanes hw ⟨hc.1.trans hd,hd'⟩).1
  have hv := (lanes hw ⟨he,he'.trans hc.2⟩).2
  refine ⟨c,d,e,hc,hd,he',(hl.from_left hc₁ hc.1.le).trans h₁,
    (hr.from_right hc₂ hc.2.le).trans h₂,⟨hl,Or.inl rfl,hu,?_,?_,?_⟩,
    ⟨hr,Or.inr rfl,hv,?_,?_,?_⟩⟩
  · linarith only [hc.1,hd]
  · linarith only [hd']
  · rw [hl.from_left hu (hc.1.trans hd).le,← h₁]
    exact sub_lt_sub_right (inner_strict hw hc.1 hd' hd) _
  · linarith only [he',hc.2]
  · linarith only [he]
  rw [hr.from_right hv (he'.trans hc.2).le,← h₂]
  exact sub_lt_sub_left (inner_strict hw he hc.2 he') _

end TunnelingRate

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
