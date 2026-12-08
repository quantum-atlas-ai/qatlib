/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache License 2.0 as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabEquiv04.MainResults.GeometryPhysicalNorm
public import Qatlib.Papers.AdiabEquiv04.MainResults.GeometryPrintedGap

@[expose] public section

/-!
# Full Hamiltonian norm on the geometric lattice

[AharonovEtAl2007Adiabatic], §4.5, uses the same order of running
time as the three-local construction. The clock penalty checks
only actual nearest-neighbor edges and three single-site corners.
-/

set_option autoImplicit false
noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator
open Qatlib.Papers.AdiabEquiv04.MainResults.Model

namespace Qatlib.Papers.AdiabEquiv04.MainResults.GeometryClock

/-- A test with at most one accepting coordinate contributes at most one. -/
private theorem single_indicator_bound {ι : Type} [Fintype ι] (P : ι → Prop)
    [DecidablePred P] (h : ∀ i j, P i → P j → i = j) :
    (∑ i, if P i then (1 : ℝ) else 0) ≤ 1 := by
  classical
  by_cases he : ∃ i, P i
  · obtain ⟨i, hi⟩ := he
    rw [Finset.sum_eq_single i]
    · simp [hi]
    · intro j _ hj
      exact ite_eq_right (fun hp => hj (h j i hp hi))
    · simp
  · have hn : ∀ i, ¬ P i := fun i hi => he ⟨i, hi⟩
    simp [hn]

/-- Each oriented site can contribute at most one horizontal and one vertical violation. -/
private theorem printed_row_bound {n R : ℕ} (p : Site n R) (shape : Shape n R) :
    letI := Classical.propDecidable
    (∑ q : Site n R, if ViolatesTable p q shape then (1 : ℝ) else 0) ≤ 2 := by
  classical
  have hh : (∑ q : Site n R, if HorizontalNeighbor p q then (1 : ℝ) else 0) ≤ 1 :=
    single_indicator_bound (HorizontalNeighbor p) fun q r hq hr =>
      Prod.ext (hq.1.symm.trans hr.1) (Fin.ext (hq.2.trans hr.2.symm))
  have hv : (∑ q : Site n R, if VerticalNeighbor p q then (1 : ℝ) else 0) ≤ 1 :=
    single_indicator_bound (VerticalNeighbor p) fun q r hq hr =>
      Prod.ext (Fin.ext (hq.2.trans hr.2.symm)) (hq.1.symm.trans hr.1)
  calc
    _ ≤ ∑ q : Site n R,
        ((if HorizontalNeighbor p q then (1 : ℝ) else 0) +
          (if VerticalNeighbor p q then (1 : ℝ) else 0)) := by
      apply Finset.sum_le_sum
      intro q _
      by_cases hH : HorizontalNeighbor p q <;> by_cases hV : VerticalNeighbor p q
      · by_cases h : ViolatesTable p q shape <;> simp [hH, hV, h]
      · by_cases h : ViolatesTable p q shape <;> simp [hH, hV, h]
      · by_cases h : ViolatesTable p q shape <;> simp [hH, hV, h]
      · simp [ViolatesTable, hH, hV]
    _ ≤ 2 := by
      rw [Finset.sum_add_distrib]
      linarith only [hh, hv]

/-- The corrected diagonal counts at most two violations per site plus the three corners. -/
theorem geometry_clock_weight_bound {n R : ℕ} (hn : 0 < n) (w : Basis n R) :
    repairedClockWeight hn w ≤ 2 * (n : ℝ) * ((R : ℝ) + 1) + 3 := by
  classical
  rw [repairedClockWeight, Fintype.sum_sum_type, Fintype.sum_prod_type]
  have hP : (∑ p : Site n R, ∑ q : Site n R,
      if RejectsConstraint hn (.inl (p, q)) (shapeOf w) then (1 : ℝ) else 0) ≤
      ∑ _ : Site n R, (2 : ℝ) :=
    Finset.sum_le_sum (fun p _ => printed_row_bound p (shapeOf w))
  have hC : (∑ c : Fin 3, if RejectsConstraint hn (.inr c) (shapeOf w) then (1 : ℝ) else 0) ≤
      ∑ _ : Fin 3, (1 : ℝ) :=
    Finset.sum_le_sum (fun _ _ => by split <;> norm_num)
  calc
    _ ≤ (∑ _ : Site n R, (2 : ℝ)) + ∑ _ : Fin 3, (1 : ℝ) := add_le_add hP hC
    _ = _ := by simp [nsmul_eq_mul]; ring

/-- The full repaired clock operator has linear norm in the number of physical sites. -/
theorem geometry_clock_norm {n R : ℕ} (hn : 0 < n) :
    ‖(repairedClockHamiltonian (R := R) hn).mat‖ ≤ 2 * (n : ℝ) * ((R : ℝ) + 1) + 3 := by
  classical
  have hD : (repairedClockHamiltonian (R := R) hn).mat =
      diagonal (fun w => (repairedClockWeight hn w : ℂ)) := by
    ext x y
    change (∑ rule : ClockConstraint n R, basisProj (fun w => RejectsConstraint hn rule (shapeOf w))) x y = _
    by_cases h : x = y
    · subst y
      simp only [Matrix.sum_apply, Matrix.diagonal_apply_eq, repairedClockWeight, Complex.ofReal_sum]
      apply Finset.sum_congr rfl
      intro r _
      by_cases hr : RejectsConstraint hn r (shapeOf x) <;> simp [basisProj, hr]
    · simp [Matrix.sum_apply, basisProj, h]
  rw [hD, Matrix.l2_opNorm_diagonal]
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro w
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
  · exact geometry_clock_weight_bound hn w
  · unfold repairedClockWeight
    exact Finset.sum_nonneg (fun _ _ => by split <;> norm_num)

/-- The complete physical Hamiltonian has a linear penalty contribution. -/
theorem geometry_total_norm {n R : ℕ} (h : 2 ≤ n) (hL : 1 ≤ clockLength n R)
    (C : ArrangedCircuit n R) (J s : ℝ) (hJ : 0 ≤ J) (hs : 0 ≤ s) (hs' : s ≤ 1) :
    ‖(geometryPath h C J s).mat‖ ≤ (n : ℝ) + 2 * clockLength n R +
      J * (2 * (n : ℝ) * ((R : ℝ) + 1) + 3) := by
  let A := (geometryBasePath h C s).mat
  let D := (repairedClockHamiltonian (R := R) (Nat.lt_of_lt_of_le (by decide : 0 < 2) h)).mat
  change ‖A + (J : ℂ) • D‖ ≤ _
  calc
    _ ≤ ‖A‖ + ‖(J : ℂ) • D‖ := norm_add_le _ _
    _ = ‖A‖ + J * ‖D‖ := by rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hJ]
    _ ≤ _ := add_le_add (geometry_base_path_norm h hL C s hs hs')
      (mul_le_mul_of_nonneg_left (geometry_clock_norm _) hJ)

/-- In the source parameter range the full weighted path costs at most six times J times the arranged length. -/
theorem geometry_printed_norm {n R : ℕ} (h : 2 ≤ n) (hL : 10 ≤ clockLength n R)
    (C : ArrangedCircuit n R) (p s : ℝ) (hp : 0 < p) (hp' : p ≤ 1) (hs : 0 ≤ s) (hs' : s ≤ 1) :
    ‖(geometryPath h C (geometryPrintedPenalty (clockLength n R) p) s).mat‖ ≤
      6 * geometryPrintedPenalty (clockLength n R) p * (clockLength n R : ℝ) := by
  let L := clockLength n R
  let J := geometryPrintedPenalty L p
  have hL₁ : 1 ≤ L := hL.trans' (by decide)
  have hL₁₀ : 10 ≤ (L : ℝ) := by exact_mod_cast hL
  have hLr : 1 ≤ (L : ℝ) := by linarith
  have hR : 1 ≤ R := by
    by_contra hR
    have hz : R = 0 := by omega
    simp [clockLength, hz] at hL
  have hnr : 2 * (n : ℝ) ≤ (L : ℝ) := by
    exact_mod_cast (show 2 * n ≤ L by simpa only [L, clockLength, mul_one] using Nat.mul_le_mul_left (2 * n) hR)
  have hJ : 1 ≤ J := by
    have hp2 : p ^ 2 ≤ 1 := by nlinarith only [hp.le, hp', mul_nonneg hp.le (sub_nonneg.mpr hp')]
    have hIp : 1 ≤ (p ^ 2)⁻¹ := by
      rw [← one_div, le_div_iff₀ (by positivity)]
      simpa only [one_mul] using hp2
    change 1 ≤ (p ^ 2)⁻¹ * (L : ℝ) ^ 6
    exact one_le_mul_of_one_le_of_one_le hIp (one_le_pow₀ hLr)
  have hEdge : 2 * (n : ℝ) * ((R : ℝ) + 1) + 3 ≤ 3 * (L : ℝ) := by
    have hLen : (L : ℝ) = 2 * (n : ℝ) * (R : ℝ) := by simp [L, clockLength]
    nlinarith only [hLen, hnr, hL₁₀]
  have hb := geometry_total_norm h hL₁ C J s (zero_le_one.trans hJ) hs hs'
  have ha : (n : ℝ) + 2 * L ≤ 3 * (L : ℝ) := by linarith
  have hc := mul_le_mul_of_nonneg_left hEdge (zero_le_one.trans hJ)
  have hd := mul_le_mul_of_nonneg_right hJ (show 0 ≤ 3 * (L : ℝ) by positivity)
  refine hb.trans ?_
  change (n : ℝ) + 2 * L + J * (2 * (n : ℝ) * ((R : ℝ) + 1) + 3) ≤ 6 * J * L
  nlinarith only [ha, hc, hd]

end Qatlib.Papers.AdiabEquiv04.MainResults.GeometryClock
