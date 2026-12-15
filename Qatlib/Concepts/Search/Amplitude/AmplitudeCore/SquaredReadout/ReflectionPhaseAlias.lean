/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Foundations.Information.Instruments.InstrumentCore.ProjectiveMeasurementLaws
public import Qatlib.Foundations.Information.States.PureStateMath.Reflection.ReflectionLaws
public import Qatlib.Concepts.Algebraic.HiddenStructure.HspRecovery.KitaevReadout.EigenphaseHadamardTest
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# Phase and readout of a squared reflection word

The two complementary components of the prepared vector determine the
reflection action. Squaring folds the two phases, so a real Hadamard
readout recovers the mass only after choosing one of two branches.
-/

@[expose] public section

namespace Qatlib.Concepts.AmplitudeCore.SquaredReadout

open Matrix
open Qatlib.Concepts.HspRecovery.KitaevReadout (hadamardTestBitState)
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Apply the good-subspace sign flip, then the reflection about the prepared vector. -/
noncomputable def reflectionProduct (P : Matrix I I ℂ) (ψ : QState I) : Matrix I I ℂ :=
  ReflectionAbout (outerProduct ψ) * (-ReflectionAbout P)

/-- The real part of the two reflection eigenphases at marked mass `μ`. -/
def phaseCosine (μ : ℝ) : ℝ := 1 - 2 * μ

/-- The nonnegative imaginary coordinate before choosing an eigenphase sign. -/
noncomputable def phaseSine (μ : ℝ) : ℝ := 2 * Real.sqrt μ * Real.sqrt (1 - μ)

/-- The good and bad components span an invariant plane and give its two action columns. -/
theorem reflection_product_columns {P : Matrix I I ℂ} (hP : IsOrthogonalProjector P)
    {ψ : QState I} (hs : Normalized ψ) :
    let g := P *ᵥ ψ
    let b := ψ - g
    let μ := ProjectiveBranchMass P true ψ
    let c := (phaseCosine μ : ℂ)
    reflectionProduct P ψ *ᵥ g = c • g - (2 * (μ : ℂ)) • b ∧
    reflectionProduct P ψ *ᵥ b = (2 * (1 - (μ : ℂ))) • g + c • b := by
  let g := P *ᵥ ψ
  let b := ψ - g
  let μ := ProjectiveBranchMass P true ψ
  let c := (phaseCosine μ : ℂ)
  have hsplit : g + b = ψ := by simp [b]
  have hstar : Pᴴ = P := hP.2
  have hid : P * P = P := hP.1
  have hg : P *ᵥ g = g := by simp [g, Matrix.mulVec_mulVec, hid]
  have hb : P *ᵥ b = 0 := by simp [b, g, Matrix.mulVec_sub, Matrix.mulVec_mulVec, hid]
  have hgi : Inner ψ g = (μ : ℂ) := by
    calc
      _ = Inner g g := by
        rw [inner_mulVec_left_rect, hstar, hg]
      _ = _ := by
        rw [inner_self, ← Complex.ofReal_sum]
        rfl
  have hbi : Inner ψ b = 1 - (μ : ℂ) := by
    change star ψ ⬝ᵥ (ψ - g) = _
    rw [dotProduct_sub]
    exact congrArg₂ Sub.sub (inner_self_eq_one hs) hgi
  have hfirst (v : QState I) :
      ReflectionAbout (outerProduct ψ) *ᵥ v = (2 * Inner ψ v) • ψ - v := by
    simp [ReflectionAbout, Matrix.sub_mulVec, Matrix.smul_mulVec, outerProduct_mulVec, smul_smul]
  have hgood : (-ReflectionAbout P) *ᵥ g = -g := by
    rw [Matrix.neg_mulVec]
    exact congrArg Neg.neg (applyGate_reflectionAbout_of_fixed hg)
  have hbad : (-ReflectionAbout P) *ᵥ b = b := by
    rw [Matrix.neg_mulVec]
    change -ApplyGate (ReflectionAbout P) b = b
    rw [applyGate_reflectionAbout_of_zero hb, neg_neg]
  change reflectionProduct P ψ *ᵥ g = c • g - (2 * (μ : ℂ)) • b ∧
    reflectionProduct P ψ *ᵥ b = (2 * (1 - (μ : ℂ))) • g + c • b
  have hc : c = 1 - 2 * (μ : ℂ) := by simp [c, phaseCosine]
  constructor
  · have hi : Inner ψ (-g) = -(μ : ℂ) := by
      change star ψ ⬝ᵥ (-g) = _
      rw [dotProduct_neg]
      exact congrArg Neg.neg hgi
    rw [reflectionProduct, ← Matrix.mulVec_mulVec, hgood, hfirst, hi, hc, ← hsplit]
    module
  · rw [reflectionProduct, ← Matrix.mulVec_mulVec, hbad, hfirst, hbi, hc, ← hsplit]
    module

/-- The marked mass determines a point on the unit circle, including its endpoints. -/
theorem phase_coordinates_unit_circle {μ : ℝ} (hμ : 0 ≤ μ) (hμ' : μ ≤ 1) :
    phaseCosine μ ^ 2 + phaseSine μ ^ 2 = 1 := by
  have hs : phaseSine μ ^ 2 = 4 * μ * (1 - μ) := by
    unfold phaseSine
    rw [mul_pow, mul_pow, Real.sq_sqrt hμ, Real.sq_sqrt (sub_nonneg.mpr hμ')]
    norm_num
  rw [hs]
  unfold phaseCosine
  ring

/-- The sign flag selects one of the two conjugate reflection eigenphases. -/
noncomputable def reflectionPhase (μ : ℝ) (sign : Bool) : ℂ :=
  (phaseCosine μ : ℂ) + (if sign then Complex.I else -Complex.I) * (phaseSine μ : ℂ)

/-- A weighted combination of the prepared projections in an eigenphase direction. -/
noncomputable def phaseVector (P : Matrix I I ℂ) (ψ : QState I) (sign : Bool) : QState I :=
  let μ := ProjectiveBranchMass P true ψ
  (Real.sqrt (1 - μ) : ℂ) • (P *ᵥ ψ) +
    ((if sign then Complex.I else -Complex.I) * (Real.sqrt μ : ℂ)) • (ψ - P *ᵥ ψ)

/-- The phase vectors have eigenvalues given by the square of their reflection eigenphases. -/
theorem squared_reflection_phase {P : Matrix I I ℂ} (hP : IsOrthogonalProjector P)
    {ψ : QState I} (hs : Normalized ψ) (sign : Bool) :
    let μ := ProjectiveBranchMass P true ψ
    (reflectionProduct P ψ ^ 2) *ᵥ phaseVector P ψ sign =
      (reflectionPhase μ sign ^ 2) • phaseVector P ψ sign := by
  let g := P *ᵥ ψ
  let b := ψ - g
  let μ := ProjectiveBranchMass P true ψ
  let x := (Real.sqrt (1 - μ) : ℂ)
  let y := (Real.sqrt μ : ℂ)
  let z := if sign then Complex.I else -Complex.I
  let c := (phaseCosine μ : ℂ)
  let s := (phaseSine μ : ℂ)
  let R := reflectionProduct P ψ
  have hz : z ^ 2 = -1 := by cases sign <;> simp [z, Complex.I_sq]
  have hμ : 0 ≤ μ := projectiveBranchMass_nonneg P true ψ
  have hμ' : μ ≤ 1 := by
    have h := (Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws.projectiveBranchMass_add hP ψ).trans
      (measureProb_univ hs)
    have hb := projectiveBranchMass_nonneg P false ψ
    dsimp [μ]
    linarith
  have hx : x ^ 2 = 1 - (μ : ℂ) := by
    change ((Real.sqrt (1 - μ) : ℝ) : ℂ) ^ 2 = _
    rw [← Complex.ofReal_pow, Real.sq_sqrt (sub_nonneg.mpr hμ')]
    push_cast
    rfl
  have hy : y ^ 2 = (μ : ℂ) := by
    change ((Real.sqrt μ : ℝ) : ℂ) ^ 2 = _
    rw [← Complex.ofReal_pow, Real.sq_sqrt hμ]
  have hsine : s = 2 * y * x := by simp [s, x, y, phaseSine]
  obtain ⟨hg, hb⟩ := reflection_product_columns hP hs
  change R *ᵥ g = c • g - (2 * (μ : ℂ)) • b at hg
  change R *ᵥ b = (2 * (1 - (μ : ℂ))) • g + c • b at hb
  have hplane :
      R *ᵥ (x • g + (z * y) • b) = (c + z * s) • (x • g + (z * y) • b) := by
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hg, hb,
      ← hx, ← hy, hsine]
    have hgc : x * c + z * y * (2 * x ^ 2) = (c + z * (2 * y * x)) * x := by ring
    have hbc : -(x * (2 * y ^ 2)) + z * y * c = (c + z * (2 * y * x)) * (z * y) := by
      linear_combination (-(2 * x * y ^ 2)) * hz
    simp only [smul_sub, smul_add, smul_smul]
    rw [← hgc, ← hbc]
    simp only [add_smul, neg_smul]
    abel
  change (R ^ 2) *ᵥ (x • g + (z * y) • b) = (c + z * s) ^ 2 • (x • g + (z * y) • b)
  rw [pow_two, ← Matrix.mulVec_mulVec, hplane, Matrix.mulVec_smul, hplane, smul_smul]
  rw [pow_two]

/-- With positive mass in both branches, each displayed phase vector is nonzero. -/
theorem phase_vector_ne_zero {P : Matrix I I ℂ} (hP : IsOrthogonalProjector P)
    {ψ : QState I} (hpos : 0 < ProjectiveBranchMass P true ψ)
    (hlt : ProjectiveBranchMass P true ψ < 1) (sign : Bool) :
    phaseVector P ψ sign ≠ 0 := by
  let g := P *ᵥ ψ
  let b := ψ - g
  let μ := ProjectiveBranchMass P true ψ
  let x := (Real.sqrt (1 - μ) : ℂ)
  let y := (if sign then Complex.I else -Complex.I) * (Real.sqrt μ : ℂ)
  have hid : P * P = P := hP.1
  have hg : P *ᵥ g = g := by simp [g, Matrix.mulVec_mulVec, hid]
  have hb : P *ᵥ b = 0 := by simp [b, g, Matrix.mulVec_sub, Matrix.mulVec_mulVec, hid]
  have hx : x ≠ 0 := by
    change (Real.sqrt (1 - μ) : ℂ) ≠ 0
    exact_mod_cast (Real.sqrt_pos.mpr (sub_pos.mpr hlt)).ne'
  have hg0 : g ≠ 0 := by
    intro hgzero
    have hm : μ = 0 := by
      change MeasureProb g Finset.univ = 0
      simp [hgzero, MeasureProb, BornProb]
    exact hpos.ne' hm
  intro he
  change x • g + y • b = 0 at he
  have h := congrArg (fun v : QState I => P *ᵥ v) he
  change P *ᵥ (x • g + y • b) = P *ᵥ (0 : QState I) at h
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul, hg, hb, smul_zero, add_zero, Matrix.mulVec_zero] at h
  exact hg0 ((smul_eq_zero.mp h).resolve_left hx)

/-- The zero-port probability on either squared eigenphase is the same quadratic. -/
theorem squared_phase_born_zero {μ : ℝ} (hμ : 0 ≤ μ) (hμ' : μ ≤ 1) (sign : Bool) :
    BornProb (hadamardTestBitState (reflectionPhase μ sign ^ 2)) false = phaseCosine μ ^ 2 := by
  have hcircle := phase_coordinates_unit_circle hμ hμ'
  have hscale := congrArg (fun r : ℝ => phaseCosine μ ^ 2 * r) hcircle
  let z := (1 + reflectionPhase μ sign ^ 2) / 2
  change ‖z‖ ^ 2 = _
  have hre : z.re = phaseCosine μ ^ 2 := by
    cases sign <;>
      norm_num [z, reflectionPhase, pow_two, Complex.div_re, Complex.mul_re, Complex.mul_im] <;>
      nlinarith
  have him : z.im ^ 2 = phaseCosine μ ^ 2 * phaseSine μ ^ 2 := by
    cases sign <;>
      norm_num [z, reflectionPhase, pow_two, Complex.div_im, Complex.mul_re, Complex.mul_im] <;>
      ring
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← pow_two, ← pow_two, hre, him]
  nlinarith

/-- The scalar readout of the squared word identifies exactly complementary masses. -/
theorem squared_readout_eq_iff (μ ν : ℝ) :
    phaseCosine μ ^ 2 = phaseCosine ν ^ 2 ↔ μ = ν ∨ μ + ν = 1 := by
  unfold phaseCosine
  constructor
  · intro h
    have hfactor : (μ - ν) * (μ + ν - 1) = 0 := by nlinarith
    rcases mul_eq_zero.mp hfactor with hleft | hright
    · exact Or.inl (sub_eq_zero.mp hleft)
    · exact Or.inr (sub_eq_zero.mp hright)
  · rintro (rfl | h)
    · rfl
    · have : 1 - 2 * ν = -(1 - 2 * μ) := by linarith
      rw [this, neg_sq]

/-- On the low-mass branch, the nonnegative square root gives the original mass. -/
theorem squared_readout_recover_low {μ : ℝ} (h : μ ≤ 1 / 2) :
    (1 - Real.sqrt (phaseCosine μ ^ 2)) / 2 = μ := by
  unfold phaseCosine
  rw [Real.sqrt_sq (by linarith : 0 ≤ 1 - 2 * μ)]
  ring

/-- On the high-mass branch, the opposite sign gives the original mass. -/
theorem squared_readout_recover_high {μ : ℝ} (h : 1 / 2 ≤ μ) :
    (1 + Real.sqrt (phaseCosine μ ^ 2)) / 2 = μ := by
  unfold phaseCosine
  rw [Real.sqrt_sq_eq_abs, abs_of_nonpos (by linarith : 1 - 2 * μ ≤ 0)]
  ring

end Qatlib.Concepts.AmplitudeCore.SquaredReadout
