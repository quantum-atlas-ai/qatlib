/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale.BlockSigns
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A continuous interval exclusion from three finite spectral tests

The sum of the first two energies lies above its chord. Reflecting a
point through the midpoint bounds the first energy in the opposite
direction. These estimates cover a closed interval without any sampling
assumption.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale

variable {n : ℕ}

open Matrix Finset Coherent Tunneling BushGap

variable {a b c d l r s t m h g : ℝ}

/-- Real mean in the physical two-branch sector at a variable interpolation time. -/
def bushMean (x : Site n → ℝ) (s : ℝ) := mean x (bushHLam n 1 s)

/-- The mean of a fixed vector is affine, without a sign restriction on the time. -/
theorem mean_affine (x : Site n → ℝ) (l r t : ℝ) :
    bushMean x ((1-t)*l+t*r) = (1-t)*bushMean x l+t*bushMean x r := by
  simp only [bushMean,bushHLam,mean_add,mean_smul]
  ring

/-- Opposite interpolation parameters average to the midpoint on every
fixed state. -/
theorem mean_midpoint (x : Site n → ℝ) (l r t : ℝ) :
    bushMean x ((1-t)*l+t*r)+bushMean x ((1-t)*r+t*l) = 2*bushMean x ((l+r)/2) := by
  simp only [bushMean,bushHLam,mean_add,mean_smul]
  ring

/-- A pair of lower bounds on the first and second energies at the same time. -/
def LowerPair (n : ℕ) (s a b : ℝ) :=
  ∀ x, Ground (bushHLam n 1 s) x →
    a ≤ bushMean x s ∧ b ≤ bushMean x s+bushLamGapAt n 1 s

/-- A lower pair bounds the energy of every orthonormal pair and
the single ground level bounds every normalized vector. -/
theorem LowerPair.apply (ha : LowerPair n l a b)
    {x y z : Site n → ℝ} (hx : ∑ i, x i^2 = 1) (hy : ∑ i, y i^2 = 1)
    (ho : x ⬝ᵥ y = 0) (hz : ∑ i, z i^2 = 1) :
    a+b ≤ bushMean x l+bushMean y l ∧ a ≤ bushMean z l := by
  obtain ⟨u,hu,_⟩ := separated (bushHLam_isHermitian n 1 l) (size n)
  have hh : 2*bushMean u l+bushLamGapAt n 1 l ≤ bushMean x l+bushMean y l :=
    pair_bound (bushHLam_isHermitian n 1 l) (size n) hu hx hy ho
  obtain ⟨hu₁,hu₂⟩ := ha u hu
  exact ⟨by linarith only [hh,hu₁,hu₂],hu₁.trans (hu.2 _ hz)⟩

/-- Interpolating two lower pairs with an upper ground test at the
midpoint proves a strict gap bound everywhere on the interval. -/
theorem panel_bound (hl : LowerPair n l a b) (hr : LowerPair n r c d)
    (hm : ∀ x, Ground (bushHLam n 1 ((l+r)/2)) x → bushMean x ((l+r)/2) < h)
    (h₁ : g+4*h < a+b+2*c) (h₂ : g+4*h < c+d+2*a) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    g < bushLamGapAt n 1 ((1-t)*l+t*r) := by
  let s := (1-t)*l+t*r
  obtain ⟨x,y,hx,hy,ho,_,he⟩ := ground_pair (bushHLam_isHermitian n 1 s) (size n)
  obtain ⟨w,hw,_⟩ := separated (bushHLam_isHermitian n 1 ((l+r)/2)) (size n)
  have hf : bushMean y s = bushMean x s+bushLamGapAt n 1 s := mean_of_eigen he hy
  have hu : bushMean x s ≤ bushMean w s := hx.2 w hw.1
  obtain ⟨hl₁,hl₂⟩ := hl.apply hx.1 hy ho hw.1
  obtain ⟨hr₁,hr₂⟩ := hr.apply hx.1 hy ho hw.1
  have hv : g+4*h ≤ bushMean x s+bushMean y s+2*bushMean w ((1-t)*r+t*l) := by
    have ha : g+4*h ≤ bushMean x l+bushMean y l+2*bushMean w r :=
      by linarith only [h₁,hl₁,hr₂]
    have hb : g+4*h ≤ bushMean x r+bushMean y r+2*bushMean w l :=
      by linarith only [h₂,hr₁,hl₂]
    unfold s
    rw [mean_affine,mean_affine,mean_affine]
    linarith only [mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr ht.2),
      mul_le_mul_of_nonneg_left hb ht.1]
  change g < bushLamGapAt n 1 s
  linarith only [hf,hu,hv,hm _ hw,mean_midpoint w l r t]

/-- The same inequality for a point specified by its numerical bounds. -/
theorem segment_bound (hl : LowerPair n l a b) (hr : LowerPair n r c d)
    (hm : ∀ x, Ground (bushHLam n 1 ((l+r)/2)) x → bushMean x ((l+r)/2) < h)
    (h₁ : g+4*h < a+b+2*c) (h₂ : g+4*h < c+d+2*a) (hlt : l < r)
    (hs : s ∈ Set.Icc l r) : g < bushLamGapAt n 1 s := by
  have hp := sub_pos.mpr hlt
  have ht : (s-l)/(r-l) ∈ Set.Icc (0:ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr hs.1) hp.le,(div_le_one hp).mpr (by linarith only [hs.2])⟩
  have he : (1-(s-l)/(r-l))*l+((s-l)/(r-l))*r = s := by field_simp;ring
  exact he ▸ panel_bound hl hr hm h₁ h₂ ht

end Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale
