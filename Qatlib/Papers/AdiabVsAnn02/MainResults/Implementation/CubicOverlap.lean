/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.CubicOccupation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Overlap at a physical barrier cut and the full scalar product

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

/-- One side of the pair, with its physical curvature. -/
def AtWell (U : Ultrafilter ℕ) (q : ℕ) (t a b α : ℝ) (X : ℕ → ℕ → ℝ) :=
  ProfileAt U a (curvatureAt q t a b) α X

/-- Mass factor for one weight coordinate. -/
def wellArea (q : ℕ) (t a b : ℝ) := areaAt (curvatureAt q t a b)

/-- Both weights are strictly positive. -/
theorem Wing.area (hw : Wing q t a b) : 0 < wellArea q t a b := area_pos hw.curvature

/-- A moving cut stays strictly between the two wells in the limit. -/
def CutAt (U : Ultrafilter ℕ) (a b : ℝ) (I : ℕ → ℕ) :=
  ∃ c ∈ Set.Ioo a b, Tendsto (fun n => position n (I n)) U (𝓝 c)

/-- A cut exists independently of the limiting eigenvectors. -/
theorem middle_cut (hw : Wells q t θ φ) (hU : (U : Filter ℕ) ≤ atTop) :
    ∃ I, CutAt U (weight θ) (weight φ) I := by
  obtain ⟨c,h₁,h₂⟩ := exists_between (locations hw).2.2
  exact ⟨grid c,c,⟨h₁,h₂⟩,grid_limit hU ((locations hw).1.1.trans h₁).le⟩

/-- The projection onto the first portion has a limit independent
of the moving cut in the open barrier. -/
theorem left_projection (hw : Wells q t θ φ) (hq : 3 ≤ q)
    (hf : Branch U q t κ S A X) (hg : Branch U q t κ S B Y)
    (hx : AtWell U q t (weight θ) (weight φ) α X)
    (hy : AtWell U q t (weight θ) (weight φ) μ Y)
    (hi : CutAt U (weight θ) (weight φ) I) :
    Tendsto (fun n => overlap (I n) (X n) (Y n)) U
      (𝓝 (α*μ*wellArea q t (weight θ) (weight φ))) := by
  obtain ⟨c,hc,h⟩ := hi
  obtain ⟨L,hL,hl⟩ := hf.moment hw hq
  obtain ⟨M,hM,hm⟩ := hg.moment hw hq
  have h₁ := (regions hf.large hc (locations hw).2.1.2 h).1
  exact ProfileAt.region hx hy hf.large (locations hw).1
    (wings hw hq).1.curvature h₁ hL hM hl hm

/-- Orthogonality can be read off from the two pairs of central amplitudes. -/
theorem overlap_limit (hw : Wells q t θ φ) (hq : 3 ≤ q)
    (hf : Branch U q t κ S A X) (hg : Branch U q t κ S B Y)
    (hx : AtWell U q t (weight θ) (weight φ) α X)
    (hy : AtWell U q t (weight θ) (weight φ) μ Y)
    (hx' : AtWell U q t (weight φ) (weight θ) β X)
    (hy' : AtWell U q t (weight φ) (weight θ) ν Y) :
    Tendsto (fun n => overlap n (X n) (Y n)) U
      (𝓝 (α*μ*wellArea q t (weight θ) (weight φ)+β*ν*wellArea q t (weight φ) (weight θ))) := by
  obtain ⟨I,hi⟩ := middle_cut hw hf.large
  have he := left_projection hw hq hf hg hx hy hi
  obtain ⟨c,hc,h⟩ := hi
  obtain ⟨L,hL,hl⟩ := hf.moment hw hq
  obtain ⟨M,hM,hm⟩ := hg.moment hw hq
  have h₂ := (regions hf.large hc (locations hw).2.1.2 h).2
  have hb := ProfileAt.region hx' hy' hf.large (locations hw).2.1
    (wings hw hq).2.curvature h₂ hL hM
    (hl.mono fun n hn => (moment_swap _ _ n (X n)).trans_le hn)
    (hm.mono fun n hn => (moment_swap _ _ n (Y n)).trans_le hn)
  apply (he.add hb).congr'
  filter_upwards [interior_right hf.large (hc.2.trans (locations hw).2.1.2) h] with n hn
  rw [pairing,sum_Ico_eq_sub _ (Nat.succ_le_succ hn.le),overlap,overlap]
  ring

end TunnelingRate

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
