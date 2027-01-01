/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.CubicRiemann
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Regions containing one well and uniformly separated from the other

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

/-- A side of a moving cut, identified by a fixed margin to each well. -/
def Region (U : Ultrafilter ℕ) (a b : ℝ) (P : ℕ → Finset ℕ) :=
  ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ᶠ n in U,
    (∀ i ≤ n, |position n i-a| < δ → i ∈ P n) ∧
    ∀ i ∈ P n, i ≤ n ∧ δ ≤ |position n i-b|

/-- Every cut tending to a point strictly between a and b splits the
chain into two such regions. -/
theorem regions (hU : (U : Filter ℕ) ≤ atTop) (hc : c ∈ Set.Ioo a b) (hb : b < 1)
    (hi : Tendsto (fun n => position n (I n)) U (𝓝 c)) :
    Region U a b (fun n => range (I n+1)) ∧
    Region U b a (fun n => Ico (I n+1) (n+1)) := by
  let δ := min 1 (min ((c-a)/2) ((b-c)/2))
  have hd : 0 < δ := lt_min zero_lt_one
    (lt_min (half_pos (sub_pos.mpr hc.1)) (half_pos (sub_pos.mpr hc.2)))
  have h₁ : a+δ < c := by
    have : δ ≤ (c-a)/2 := (min_le_right _ _).trans (min_le_left _ _)
    linarith only [this,hc.1]
  have h₂ : c < b-δ := by
    have : δ ≤ (b-c)/2 := (min_le_right _ _).trans (min_le_right _ _)
    linarith only [this,hc.2]
  have hu := hi.eventually (Ioo_mem_nhds h₁ h₂)
  refine ⟨⟨δ,hd,min_le_left _ _,?_⟩,⟨δ,hd,min_le_left _ _,?_⟩⟩
  · filter_upwards [hu,interior_right hU (hc.2.trans hb) hi] with n h hn
    constructor
    · intro i _ hx
      apply mem_range.mpr
      by_contra! he
      have hm := position_mono n (show I n ≤ i by omega)
      linarith only [hm,h.1,(abs_lt.mp hx).2]
    intro i hx
    have hm := Nat.le_of_lt_succ (mem_range.mp hx)
    refine ⟨hm.trans hn.le,le_trans ?_ (neg_le_abs _)⟩
    linarith only [h.2,position_mono n hm]
  filter_upwards [hu] with n h
  constructor
  · intro i hin hx
    apply mem_Ico.mpr
    refine ⟨?_,Nat.lt_succ_of_le hin⟩
    by_contra! he
    have hm := position_mono n (show i ≤ I n by omega)
    linarith only [hm,h.2,(abs_lt.mp hx).1]
  intro i hi'
  obtain ⟨hi',hj⟩ := mem_Ico.mp hi'
  refine ⟨Nat.le_of_lt_succ hj,le_trans ?_ (le_abs_self _)⟩
  linarith only [h.1,position_mono n (show I n ≤ i by omega)]

/-- Local blocks eventually fit inside any fixed positive physical radius. -/
theorem cells_near (ha : a ∈ Set.Ioo (0:ℝ) 1) (hr : 0 < R) (hd : 0 < δ) :
    ∀ᶠ n in atTop, ∀ i ∈ cells n a R, i ≤ n ∧ |position n i-a| < δ := by
  have he := width_limit.mul_const (R+1)
  rw [zero_mul] at he
  filter_upwards [cells_inside ha hr,cells_range ha.1 hr,eventually_ge_atTop 1,
    he.eventually (gt_mem_nhds hd)] with n hi hs hn ht
  intro i hx
  refine ⟨((mem_Ico.mp hx).2.trans hi.2).le,?_⟩
  rw [zoom_abs hn]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hs.1 _ hx) (width_pos hn).le) ht

/-- The local moment and inclusion properties needed to let the radius grow. -/
theorem Region.tight (hp : Region U a b P) (hU : (U : Filter ℕ) ≤ atTop)
    (ha : a ∈ Set.Ioo (0:ℝ) 1) (hR : 0 < M)
    (hx : ∀ᶠ n in U, moment a b n (X n) ≤ M*step n) :
    ∃ B : ℝ, 0 < B ∧ ∀ R : ℝ, 0 < R → ∀ᶠ n in U, cells n a R ⊆ P n ∧
      ∑ i ∈ P n, zoom n a i^2*X n i^2 ≤ B := by
  obtain ⟨δ,hd,h₁,h⟩ := hp
  refine ⟨M/δ^2,by positivity,?_⟩
  intro R hr
  filter_upwards [h,hx,(cells_near ha hr hd).filter_mono hU,
    (eventually_ge_atTop 1).filter_mono hU] with n hn hm hi ht
  exact ⟨fun i he => hn.1 i (hi _ he).1 (hi _ he).2,side_moment ha hd h₁ ht hm hn.2⟩

end TunnelingRate

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
