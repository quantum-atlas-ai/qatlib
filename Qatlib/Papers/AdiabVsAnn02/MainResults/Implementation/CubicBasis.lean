/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.CubicOverlap
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The two limiting low states form a weighted orthonormal basis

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

/-- The first two levels on one subsequence. The bound on their difference
is weaker than the exponential estimate already available. -/
structure Doublet (U : Ultrafilter ℕ) (q : ℕ) (t κ : ℝ) (S A B : ℕ → ℝ)
    (X Y : ℕ → ℕ → ℝ) : Prop where
  first : Branch U q t κ S A X
  second : Branch U q t κ S B Y
  ortho : ∀ᶠ n in U, overlap n (X n) (Y n) = 0
  close : ∀ᶠ n in U, |A n-B n| ≤ step n^2

/-- Four real coefficients, the columns ordered by increasing weight. -/
structure ProfilesAt (U : Ultrafilter ℕ) (q : ℕ) (t a b α β μ ν : ℝ)
    (X Y : ℕ → ℕ → ℝ) : Prop where
  xl : AtWell U q t a b α X
  xr : AtWell U q t b a β X
  yl : AtWell U q t a b μ Y
  yr : AtWell U q t b a ν Y

/-- Both limiting profiles are on the same subsequence. -/
theorem Doublet.profiles (h : Doublet U q t κ S A B X Y) (hw : Wells q t θ φ) (hq : 3 ≤ q) :
    ∃ α β μ ν, ProfilesAt U q t (weight θ) (weight φ) α β μ ν X Y := by
  obtain ⟨hl,hr⟩ := wings hw hq
  obtain ⟨α,hα⟩ := h.first.has_profile hl
  obtain ⟨β,hβ⟩ := h.first.has_profile hr
  obtain ⟨μ,hμ⟩ := h.second.has_profile hl
  obtain ⟨ν,hν⟩ := h.second.has_profile hr
  exact ⟨α,β,μ,ν,hα,hβ,hμ,hν⟩

/-- Orthonormality after weighting each column by its Gaussian factor. -/
structure Ortho (L R α β μ ν : ℝ) : Prop where
  normX : α*α*L+β*β*R = 1
  normY : μ*μ*L+ν*ν*R = 1
  cross : α*μ*L+β*ν*R = 0

private theorem self_limit (h : Branch U q t κ S A X) :
    Tendsto (fun n => overlap n (X n) (X n)) U (𝓝 1) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [h.low] with n hn
  simp only [overlap,← sq,hn.unit]

/-- Neither normalization nor orthogonality is lost in the two-well limit. -/
theorem Doublet.orthogonal (h : Doublet U q t κ S A B X Y) (hw : Wells q t θ φ) (hq : 3 ≤ q)
    (hp : ProfilesAt U q t (weight θ) (weight φ) α β μ ν X Y) :
    Ortho (wellArea q t (weight θ) (weight φ)) (wellArea q t (weight φ) (weight θ)) α β μ ν := by
  constructor
  · exact tendsto_nhds_unique
      (overlap_limit hw hq h.first h.first hp.xl hp.xl hp.xr hp.xr) (self_limit h.first)
  · exact tendsto_nhds_unique
      (overlap_limit hw hq h.second h.second hp.yl hp.yl hp.yr hp.yr) (self_limit h.second)
  exact tendsto_nhds_unique (overlap_limit hw hq h.first h.second hp.xl hp.yl hp.xr hp.yr)
    (tendsto_const_nhds.congr' (h.ortho.mono fun _ he => he.symm))

/-- The determinant has fixed magnitude even if the eigenbasis changes with size. -/
theorem Ortho.det_sq (h : Ortho L R α β μ ν) : (α*ν-β*μ)^2*(L*R) = 1 := by
  linear_combination (μ*μ*L+ν*ν*R)*h.normX + h.normY - (α*μ*L+β*ν*R)*h.cross

/-- Each column has total probability one, so neither well can be missed. -/
theorem Ortho.columns (h : Ortho L R α β μ ν) :
    α*α*L+μ*μ*L = 1 ∧ β*β*R+ν*ν*R = 1 := by
  have he : α*α*L+μ*μ*L = 1 := by
    linear_combination h.det_sq - μ*μ*L*h.normX - α*α*L*h.normY + 2*α*μ*L*h.cross
  exact ⟨he,by linarith only [he,h.normX,h.normY]⟩

/-- A balanced first mode forces the limiting off-diagonal projection
to attain the sharp bound, irrespective of sign conventions. -/
theorem Ortho.mixed (h : Ortho L R α β μ ν) (he : α*α*L = 1/2) : |α*μ*L| = 1/2 := by
  have hh : μ*μ*L = 1/2 := by linarith only [he,h.columns.1]
  have hs : (α*μ*L)^2 = (1/2:ℝ)^2 := by
    rw [show (α*μ*L)^2 = α*α*L*(μ*μ*L) by ring,he,hh]
    ring
  simpa only [sqrt_sq_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
    using congrArg Real.sqrt hs

/-- Determinant formula in terms of the two Gaussian integrals. -/
theorem Ortho.determinant (h : Ortho L R α β μ ν) (hl : 0 < L) (hr : 0 < R) :
    |α*ν-β*μ| = 1/√(L*R) := by
  rw [eq_div_iff (sqrt_pos.mpr (mul_pos hl hr)).ne',← sqrt_sq_eq_abs,
    ← sqrt_mul (sq_nonneg _),h.det_sq,sqrt_one]

end TunnelingRate

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
