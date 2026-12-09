/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LinFuncSubset18.MainResults.BasisReadout
public import Qatlib.Papers.LinFuncSubset18.MainResults.HmsReadout
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Acceptance by the one-dimensional phase-state test

The candidate test of [LinFuncSubset18], Lemma 5.6 accepts when the basis
measurement selects the index of the candidate phase state. The acceptance
probability is the squared overlap. For distinct candidates in the dense
label regime, the full character sum vanishes and the complement of the
label set bounds the overlap.
-/

set_option autoImplicit false

open Matrix
open Qatlib.Concepts.QuditTeleport.TeleportCore (conj_stdAddChar)
open scoped BigOperators

namespace Qatlib.Papers.LinFuncSubset18.MainResults

variable {q : ℕ} [NeZero q]

/-- The normalized label state with candidate phase `t`, denoted μ_t in §5.4. -/
noncomputable def phaseState (H : Finset (ZMod q)) (t : ZMod q) (h : ↥H) : ℂ :=
  uniformAmp H.card * ZMod.stdAddChar ((h : ZMod q) * t)

/-- The accepting measurement amplitude is the normalized character sum
over the labels, provided the selected column is the candidate phase state. -/
theorem phase_amplitude (H : Finset (ZMod q)) (t t' : ZMod q)
    (U : Matrix ↥H ↥H ℂ) (i : ↥H) (hcol : ∀ h, U h i = phaseState H t h) :
    (Uᴴ *ᵥ phaseState H t') i =
      (H.card : ℂ)⁻¹ * ∑ h ∈ H, ZMod.stdAddChar (h * (t' - t)) := by
  have hscale : uniformAmp H.card * uniformAmp H.card = (H.card : ℂ)⁻¹ := by
    rw [uniformAmp, ← mul_inv]
    congr 1
    exact_mod_cast Real.mul_self_sqrt (Nat.cast_nonneg H.card : (0 : ℝ) ≤ H.card)
  rw [Matrix.mulVec, dotProduct]
  simp only [Matrix.conjTranspose_apply, hcol, phaseState, star_mul, Complex.star_def,
    uniformAmp, map_inv₀, Complex.conj_ofReal, conj_stdAddChar]
  trans ∑ h : ↥H, (H.card : ℂ)⁻¹ * ZMod.stdAddChar ((h : ZMod q) * (t' - t))
  · refine Finset.sum_congr rfl fun h _ => ?_
    have hz : -((h : ZMod q) * t) + (h : ZMod q) * t' = (h : ZMod q) * (t' - t) := by ring
    rw [← hz, ZMod.stdAddChar.map_add_eq_mul, ← hscale, uniformAmp]
    ring
  · rw [← Finset.mul_sum]
    congr 1
    exact Finset.sum_coe_sort (s := H) (f := fun h => ZMod.stdAddChar (h * (t' - t)))

/-- The exact ideal candidate test accepts a matching phase state with
probability one, as in [LinFuncSubset18], Lemma 5.6. -/
theorem phase_yes (H : Finset (ZMod q)) (t : ZMod q)
    (U : Matrix ↥H ↥H ℂ) (i : ↥H) (hcol : ∀ h, U h i = phaseState H t h) :
    Complex.normSq ((Uᴴ *ᵥ phaseState H t) i) = 1 := by
  have hn : (H.card : ℂ) ≠ 0 := by exact_mod_cast Finset.card_ne_zero.mpr ⟨(i : ZMod q), i.property⟩
  rw [phase_amplitude H t t U i hcol]
  simp [hn]

/-- In [LinFuncSubset18], Lemma 5.6, if fewer than one-third of the labels
are missing, the ideal test accepts any distinct candidate with probability
at most one quarter. -/
theorem phase_no_dense (H : Finset (ZMod q)) (t t' : ZMod q) (hne : t' ≠ t)
    (U : Matrix ↥H ↥H ℂ) (i : ↥H) (hcol : ∀ h, U h i = phaseState H t h)
    (hdense : 2 * (Finset.univ \ H).card ≤ H.card) :
    Complex.normSq ((Uᴴ *ᵥ phaseState H t') i) ≤ 1 / 4 := by
  let f : ZMod q → ℂ := fun h => ZMod.stdAddChar (h * (t' - t))
  have hsum : ∑ h : ZMod q, f h = 0 := by
    simpa only [f, AddChar.mulShift_apply, mul_comm] using
      (AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar q (sub_ne_zero.mpr hne)))
  have hsplit : ∑ h ∈ H, f h = -(∑ h ∈ Finset.univ \ H, f h) := by
    have h := Finset.sum_sdiff (f := f) (Finset.subset_univ H)
    rw [hsum] at h
    exact eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact h)
  have hnorm : ‖∑ h ∈ H, f h‖ ≤ ((Finset.univ \ H).card : ℝ) := by
    rw [hsplit, norm_neg]
    apply (norm_sum_le _ f).trans_eq
    simp [f]
  have hr : 0 < (H.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr ⟨(i : ZMod q), i.property⟩
  have hd : 2 * ((Finset.univ \ H).card : ℝ) ≤ (H.card : ℝ) := by exact_mod_cast hdense
  have hamp : ‖(Uᴴ *ᵥ phaseState H t') i‖ ≤ 1 / 2 := by
    rw [phase_amplitude H t t' U i hcol, norm_mul, norm_inv, Complex.norm_natCast]
    change (H.card : ℝ)⁻¹ * ‖∑ h ∈ H, f h‖ ≤ 1 / 2
    rw [← div_eq_inv_mul]
    apply (div_le_div_of_nonneg_right hnorm hr.le).trans
    apply (div_le_iff₀ hr).mpr
    linarith
  rw [Complex.normSq_eq_norm_sq]
  calc
    ‖(Uᴴ *ᵥ phaseState H t') i‖ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mpr hamp
    _ = 1 / 4 := by norm_num

/-- The selected branch of the actual ideal basis measurement has the same
accepting weight as the single candidate coordinate. -/
theorem phase_branch (H : Finset (ZMod q)) (t : ZMod q)
    (U : Matrix ↥H ↥H ℂ) (hU : U ∈ Matrix.unitaryGroup ↥H ℂ) (i : ↥H) :
    ∑ j : ↥H, Complex.normSq
        ((Uᴴ *ᵥ (basisProjector U {i} *ᵥ phaseState H t)) j) =
      Complex.normSq ((Uᴴ *ᵥ phaseState H t) i) := by
  rw [Fintype.sum_eq_single i]
  · simp [basis_readout U hU]
  · intro j hji
    simp [basis_readout U hU, hji]

end Qatlib.Papers.LinFuncSubset18.MainResults
