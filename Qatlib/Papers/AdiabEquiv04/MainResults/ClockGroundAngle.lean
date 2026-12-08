/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabEquiv04.MainResults.ClockInputPenaltyErratum
public import Qatlib.Papers.AdiabEquiv04.MainResults.EarlyClockGap
public import Qatlib.Papers.AdiabEquiv04.MainResults.Model.ComputationDefs

@[expose] public section

/-!
# The final-clock ground-space angle

The first paragraph of printed p. 17 in [AharonovEtAl2007Adiabatic],
arXiv v2, bounds the cosine of the angle between the ground spaces of
HS0(s) and M by 1−1/L. For L=2 and s=1, a pair of ground vectors
has squared overlap 2/3. This yields a larger lower bound on the
cosine in the convention of the cited geometric lemma.
-/

set_option autoImplicit false
noncomputable section

open Matrix
open scoped ComplexOrder
open Qatlib.Papers.AdiabEquiv04.MainResults.Model

namespace Qatlib.Papers.AdiabEquiv04.MainResults

/-- The printed angle estimate fails for the actual reduced final clock and comparison
projector: their unit ground vectors can have squared overlap `2/3`. -/
theorem source_clock_angle_witness :
    ∃ u v : Vector (Fin 3),
      IsGroundVector (HS0 2 1) u ∧ IsGroundVector (sectorInput 2 1) v ∧
      Complex.normSq (innerVec u v) = 2 / 3 ∧ 1 - 1 / (2 : ℝ) < ‖innerVec u v‖ := by
  let a : ℂ := (Real.sqrt (1 / 3 : ℝ) : ℂ)
  let b : ℂ := (Real.sqrt (1 / 2 : ℝ) : ℂ)
  let u : Vector (Fin 3) := fun _ => a
  let v : Vector (Fin 3) := fun t => if t = 0 then 0 else b
  have ha : Complex.normSq a = 1 / 3 := by
    change Complex.normSq (↑(Real.sqrt (1 / 3 : ℝ))) = _
    rw [Complex.normSq_ofReal, Real.mul_self_sqrt (by norm_num)]
  have hb : Complex.normSq b = 1 / 2 := by
    change Complex.normSq (↑(Real.sqrt (1 / 2 : ℝ))) = _
    rw [Complex.normSq_ofReal, Real.mul_self_sqrt (by norm_num)]
  have hu : IsNormalized u := by
    change (∑ t : Fin 3, Complex.normSq (u t)) = 1
    rw [Fin.sum_univ_three]
    change Complex.normSq a + Complex.normSq a + Complex.normSq a = 1
    norm_num [ha]
  have hv : IsNormalized v := by
    change (∑ t : Fin 3, Complex.normSq (v t)) = 1
    rw [Fin.sum_univ_three]
    norm_num [v, hb]
  have hFinal : (HS0 2 1).mat = (1 / 2 : ℂ) • ((clockDiff 2)ᴴ * clockDiff 2) := by
    rw [← final_eq_gram 2 (by decide)]
    unfold HS0 Hamiltonian.path Hamiltonian.add Hamiltonian.realSmul
    simp
  have hdiff : clockDiff 2 *ᵥ u = 0 := by
    funext l
    simp [Matrix.mulVec, dotProduct, clockDiff, sub_mul, Finset.sum_sub_distrib, ite_mul, u]
  have hzero : (HS0 2 1).mat *ᵥ u = 0 := by
    rw [hFinal, smul_mulVec, ← mulVec_mulVec, hdiff, mulVec_zero, smul_zero]
  have huG : IsGroundVector (HS0 2 1) u := by
    refine ⟨hu, fun w _ => ?_⟩
    have hzu : rayleigh (HS0 2 1).mat u = 0 := by
      simp [rayleigh, hzero]
    rw [hzu, hFinal, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, rayleigh_real_smul]
    exact mul_nonneg (by norm_num) ((posSemidef_conjTranspose_mul_self (clockDiff 2)).re_dotProduct_nonneg w)
  have hm : (sectorInput 2 1).mat = basisProj (fun t : Fin 3 => t = 0) := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp [sectorInput, basisProj]
    · simp [sectorInput, basisProj, hij]
  have hmRay (w : Vector (Fin 3)) :
      rayleigh (sectorInput 2 1).mat w = Complex.normSq (w 0) := by
    rw [hm, rayleigh_basisProj]
    simp
  have hvG : IsGroundVector (sectorInput 2 1) v := by
    refine ⟨hv, fun w _ => ?_⟩
    rw [hmRay, hmRay]
    simpa [v] using Complex.normSq_nonneg (w 0)
  have hov : innerVec u v = (2 : ℂ) * (a * b) := by
    rw [innerVec, dotProduct, Fin.sum_univ_three]
    norm_num [Pi.star_apply, u, v, a, Complex.star_def]
    ring
  have hsq : Complex.normSq (innerVec u v) = 2 / 3 := by
    rw [hov, Complex.normSq_mul, Complex.normSq_mul, ha, hb]
    norm_num [Complex.normSq_apply]
  refine ⟨u, v, huG, hvG, hsq, ?_⟩
  have hsq' := hsq
  rw [Complex.normSq_eq_norm_sq] at hsq'
  apply (sq_lt_sq₀ (by norm_num : 0 ≤ 1 - 1 / (2 : ℝ)) (norm_nonneg _)).1
  rw [hsq']
  norm_num

end Qatlib.Papers.AdiabEquiv04.MainResults
