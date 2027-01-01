/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.TripleNumeric.Levels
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

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.TripleNumeric

variable {n : ℕ}

open Matrix Finset Coherent Tunneling

variable {a b c d l r s t m h g : ℝ}

/-- Real mean in the symmetric cubic sector at a variable interpolation time. -/
def cubicMean (x : Fin (n+1) → ℝ) (s : ℝ) := mean x (symH 3 n s)

/-- The mean of a fixed vector is affine, without a sign restriction on the time. -/
theorem mean_affine (x : Fin (n+1) → ℝ) (l r t : ℝ) :
    cubicMean x ((1-t)*l+t*r) = (1-t)*cubicMean x l+t*cubicMean x r := by
  simp only [cubicMean,symH,mean_add,mean_smul]
  ring

/-- Opposite interpolation parameters average to the midpoint on every
fixed state. -/
theorem mean_midpoint (x : Fin (n+1) → ℝ) (l r t : ℝ) :
    cubicMean x ((1-t)*l+t*r)+cubicMean x ((1-t)*r+t*l) = 2*cubicMean x ((l+r)/2) := by
  simp only [cubicMean,symH,mean_add,mean_smul]
  ring

/-- A pair of lower bounds on the first and second energies at the same time. -/
def LowerPair (n : ℕ) (s a b : ℝ) :=
  ∀ x, Ground (symH 3 n s) x →
    a ≤ cubicMean x s ∧ b ≤ cubicMean x s+symGapAt 3 n s

/-- A lower pair bounds the energy of every orthonormal pair and
the single ground level bounds every normalized vector. -/
theorem LowerPair.apply (hn : 0 < n) (ha : LowerPair n l a b)
    {x y z : Fin (n+1) → ℝ} (hx : ∑ i, x i^2 = 1) (hy : ∑ i, y i^2 = 1)
    (ho : x ⬝ᵥ y = 0) (hz : ∑ i, z i^2 = 1) :
    a+b ≤ cubicMean x l+cubicMean y l ∧ a ≤ cubicMean z l := by
  obtain ⟨u,hu,_⟩ := separated (symH_isHermitian 3 n l) (by rw [Fintype.card_fin];omega)
  have hh : 2*cubicMean u l+symGapAt 3 n l ≤ cubicMean x l+cubicMean y l :=
    pair_bound (symH_isHermitian 3 n l) (by rw [Fintype.card_fin];omega) hu hx hy ho
  obtain ⟨hu₁,hu₂⟩ := ha u hu
  exact ⟨by linarith only [hh,hu₁,hu₂],hu₁.trans (hu.2 _ hz)⟩

/-- Interpolating two lower pairs with an upper ground test at the
midpoint proves a strict gap bound everywhere on the interval. -/
theorem panel_bound (hn : 0 < n) (hl : LowerPair n l a b) (hr : LowerPair n r c d)
    (hm : ∀ x, Ground (symH 3 n ((l+r)/2)) x → cubicMean x ((l+r)/2) < h)
    (h₁ : g+4*h < a+b+2*c) (h₂ : g+4*h < c+d+2*a) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    g < symGapAt 3 n ((1-t)*l+t*r) := by
  let s := (1-t)*l+t*r
  obtain ⟨x,y,hx,hy,ho,_,he⟩ := ground_pair (symH_isHermitian 3 n s) (by rw [Fintype.card_fin];omega)
  obtain ⟨w,hw,_⟩ := separated (symH_isHermitian 3 n ((l+r)/2)) (by rw [Fintype.card_fin];omega)
  have hf : cubicMean y s = cubicMean x s+symGapAt 3 n s := mean_of_eigen he hy
  have hu : cubicMean x s ≤ cubicMean w s := hx.2 w hw.1
  obtain ⟨hl₁,hl₂⟩ := hl.apply hn hx.1 hy ho hw.1
  obtain ⟨hr₁,hr₂⟩ := hr.apply hn hx.1 hy ho hw.1
  have hv : g+4*h ≤ cubicMean x s+cubicMean y s+2*cubicMean w ((1-t)*r+t*l) := by
    have ha : g+4*h ≤ cubicMean x l+cubicMean y l+2*cubicMean w r :=
      by linarith only [h₁,hl₁,hr₂]
    have hb : g+4*h ≤ cubicMean x r+cubicMean y r+2*cubicMean w l :=
      by linarith only [h₂,hr₁,hl₂]
    unfold s
    rw [mean_affine,mean_affine,mean_affine]
    linarith only [mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr ht.2),
      mul_le_mul_of_nonneg_left hb ht.1]
  change g < symGapAt 3 n s
  linarith only [hf,hu,hv,hm _ hw,mean_midpoint w l r t]

/-- The same inequality for a point specified by its numerical bounds. -/
theorem segment_bound (hn : 0 < n) (hl : LowerPair n l a b) (hr : LowerPair n r c d)
    (hm : ∀ x, Ground (symH 3 n ((l+r)/2)) x → cubicMean x ((l+r)/2) < h)
    (h₁ : g+4*h < a+b+2*c) (h₂ : g+4*h < c+d+2*a) (hlt : l < r)
    (hs : s ∈ Set.Icc l r) : g < symGapAt 3 n s := by
  have hp := sub_pos.mpr hlt
  have ht : (s-l)/(r-l) ∈ Set.Icc (0:ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr hs.1) hp.le,(div_le_one hp).mpr (by linarith only [hs.2])⟩
  have he : (1-(s-l)/(r-l))*l+((s-l)/(r-l))*r = s := by field_simp;ring
  exact he ▸ panel_bound hn hl hr hm h₁ h₂ ht

end Qatlib.Papers.AdiabVsAnn02.MainResults.TripleNumeric
