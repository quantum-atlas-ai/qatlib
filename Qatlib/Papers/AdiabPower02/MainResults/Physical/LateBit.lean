/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabPower02.MainResults.Physical.InteriorTransition
public import Qatlib.Papers.AdiabPower02.MainResults.Physical.MotionTail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The far corner of the reference path after the midpoint

How Powerful is Adiabatic Quantum Computation?, arXiv:quant-ph/0206003v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabPower02.MainResults.Physical

open Qatlib.Papers.AdiabPower02.MainResults
open Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Papers.AdiabaticFail05.MainResults
open Qatlib.Papers.AdiabLimit07.MainResults
open Qatlib.Papers.AdiabPower02.GapExamples
open Set Filter
variable {n : ℕ} {t s T a b ε d M : ℝ} {f : Reg n → ℝ}


namespace Motion

open IndependentBit IndependentRegister

/-- Normalization of the actual qubit in the amplitude convention. -/
theorem bit_unit (T : ℝ) (hs : s ∈ Icc (0:ℝ) 1) : nrmSq (bit T s) = 1 := by
  rw [nrmSq,Fintype.sum_bool]
  exact normalized T hs

/-- Uniform suppression of the marked bit in the instantaneous lower column. -/
theorem late_ground (hs : s ∈ Icc (1/2:ℝ) 1) : ‖IndependentBit.path.ground s true‖ ≤ 5/12 := by
  have hg : 7/10 ≤ gap s := by
    refine le_trans ?_ (gap_bound s)
    exact Real.le_sqrt_of_sq_le (by norm_num)
  have hl : 6/5 ≤ scale s := by
    apply Real.le_sqrt_of_sq_le
    nlinarith [hs.1,sq_nonneg (1-s)]
  have hp : 0 < scale s := by linarith
  change ‖(oneAmplitude s : ℂ)‖ ≤ _
  rw [Complex.norm_real,Real.norm_eq_abs,oneAmplitude,
    abs_of_nonneg (div_nonneg (sub_nonneg.mpr hs.2) hp.le),div_le_iff₀ hp]
  linarith [hs.1]

/-- A uniformly bounded excitation coefficient controls the computational
basis amplitude, even though the two bases do not coincide. -/
theorem late_small (T : ℝ) (hs : s ∈ Icc (1/2:ℝ) 1)
    (he : ‖QInner (IndependentBit.path.excited s) (bit T s)‖ ≤ 1/12) :
    ‖bit T s true‖ ≤ 1/2 := by
  have hc : s ∈ Icc (0:ℝ) 1 := ⟨by linarith [hs.1],hs.2⟩
  have hg : ‖QInner (IndependentBit.path.ground s) (bit T s)‖ ≤ 1 := by
    have h := inner_norm_le (IndependentBit.path.ground s) (bit T s)
    rwa [show nrmSq (IndependentBit.path.ground s) = 1 from IndependentBit.path.ground_norm s hc,
      bit_unit T hc,Real.sqrt_one,one_mul] at h
  have hu : ‖IndependentBit.path.excited s true‖ ≤ 1 := by
    have h := IndependentBit.path.excited_norm s hc
    rw [Normalized,Fintype.sum_bool] at h
    nlinarith [sq_nonneg ‖IndependentBit.path.excited s false‖]
  have h := congrFun (IndependentBit.path.resolve hc (bit T s)) true
  rw [Pi.add_apply,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul] at h
  rw [← h]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul]
  exact (add_le_add (mul_le_mul hg (late_ground hs) (norm_nonneg _) zero_le_one)
    (mul_le_mul he hu (norm_nonneg _) (by norm_num))).trans (by norm_num)

/-- The threshold is independent of the number of spins. -/
theorem late_corner :
    ∃ B : ℝ, 0 < B ∧ ∀ T ≥ B, ∀ n : ℕ, ∀ t ∈ Icc (T/2) T,
      ‖run n T t (allOnes n)‖ ≤ (1/2:ℝ)^n := by
  obtain ⟨C,hc,h⟩ := interior IndependentBit.path
  refine ⟨12*C,by positivity,?_⟩
  intro T hT n t ht
  have hp : 0 < T := by linarith
  have hs : t/T ∈ Icc (1/2:ℝ) 1 :=
    ⟨(le_div_iff₀ hp).mpr (by linarith [ht.1]),(div_le_one hp).mpr ht.2⟩
  have hu : t/T ∈ Icc (0:ℝ) 1 := ⟨by linarith [hs.1],hs.2⟩
  have he := h T hp (bit T) (solves T).1 ((solves T).2.trans IndependentBit.initial.symm) _ hu
  have hf := late_small T hs (he.trans ((div_le_iff₀ hp).mpr (by linarith)))
  have hw := run_product n hp hu
  rw [div_mul_cancel₀ t hp.ne'] at hw
  rw [hw]
  simp only [productState,allOnes,Finset.prod_const,Finset.card_univ,Fintype.card_fin,norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) hf n

end Motion

end Qatlib.Papers.AdiabPower02.MainResults.Physical
