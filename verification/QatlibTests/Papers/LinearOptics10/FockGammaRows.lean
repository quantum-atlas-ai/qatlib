/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LinearOptics10.StockmeyerSrc.FockIsometry
public import Mathlib.Tactic.FinCases

@[expose] public section


/-! # A genuine unitary phase on an occupied three-photon mode

The explicit assignment coefficient is minus I, the weighted monomial
pairing is minus6I, and the normalized physical amplitude is minus I.
This tests a nonreal phase and a nontrivial occupation factorial rather
than a zero or collision-free scalar fixture.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical Matrix ComplexConjugate
namespace QatlibTests.Papers.LinearOptics10.FockGammaRows
open Qatlib.Papers.LinearOptics10.StockmeyerSrc
open Qatlib.Concepts.BosonFock.BosonOperators
open Qatlib.Papers.LinearOptics10.StockmeyerSrc
open FockModel

/-- An actual three-photon occupation of the single mode. -/
def three : FockOccupation 1 3 := ⟨fun _ => ⟨3,by decide⟩, by simp⟩

/-- The genuine one-mode unitary phase I. -/
def phase : Matrix (Fin 1) (Fin 1) ℂ := fun _ _ => Complex.I

/-- This explicit phase satisfies the genuine matrix unitary predicate. -/
theorem phaseUnitary : phase ∈ Matrix.unitaryGroup (Fin 1) ℂ := by
  apply Matrix.mem_unitaryGroup_iff.mpr
  ext i j
  fin_cases i
  fin_cases j
  change (∑ k : Fin 1, Complex.I * star Complex.I) = (1 : ℂ)
  norm_num

/-- Every assignment to the unique output mode has exactly three positions in its fiber. -/
theorem fiberThree (f : Fin 3 → Fin 1) (i : Fin 1) :
    (Finset.univ.filter (fun k => f k = i)).card = 3 := by
  have h (k : Fin 3) : f k = i := Subsingleton.elim _ _
  simp [h]

/-- The actual repeated-photon assignment expansion has the nonreal coefficient minus I. -/
theorem phaseCoeff : polyActGenCoeff phase three three = -Complex.I := by
  have hv (f : Fin 3 → Fin 1) : ∀ i,
      (Finset.univ.filter (fun k : Fin 3 => f k = i)).card = (three.val i).val := by
    intro i
    rw [fiberThree]
    rfl
  have hp (f : Fin 3 → Fin 1) : ∏ k, phase (occPick three k) (f k) = -Complex.I := by
    norm_num [phase, Fin.prod_univ_succ]
  unfold polyActGenCoeff
  simp_rw [ite_eq_left (hv _), hp]
  simp

/-- The genuine occupation factorial is six. -/
theorem weightSix : occFactorial three = 6 := by
  norm_num [occFactorial, three]

/-- The actual unnormalized coefficient pairing carries the full nontrivial factorial weight. -/
theorem weightedPhase : fockInner (basisCoeff three) (polyActGenCoeff phase three) =
    -(6 : ℂ)*Complex.I := by
  rw [FockGamma.basisRead, phaseCoeff, weightSix]
  ring

/-- The normalized physical amplitude retains the nonreal three-photon phase exactly. -/
theorem physicalPhase : fockAmplitude phase three three = -Complex.I := by
  have he := FockExpansion.innerAmplitude phase three three
  rw [weightedPhase, weightSix] at he
  have hs : Real.sqrt (6 : ℝ)*Real.sqrt 6 = 6 := Real.mul_self_sqrt (by norm_num)
  norm_num only [Nat.cast_ofNat] at he
  rw [hs] at he
  apply mul_left_cancel₀ (by norm_num : (6 : ℂ) ≠ 0)
  simpa only [Complex.ofReal_ofNat, mul_neg, neg_mul] using he.symm

/-- The actual nonreal three-photon state remains normalized under this genuine unitary action. -/
theorem physicalNorm :
    fockInner (phi phase (stateVec three)) (phi phase (stateVec three)) = 1 := by
  rw [FockIsometry.unitaryPair phase phaseUnitary]
  exact FockNormalize.stateNorm three

end QatlibTests.Papers.LinearOptics10.FockGammaRows
