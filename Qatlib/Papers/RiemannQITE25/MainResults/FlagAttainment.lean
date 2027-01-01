/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RiemannQITE25.MainResults.FlagLedger
public import Qatlib.Papers.RiemannQITE25.MainResults.FlagOptimal

@[expose] public section

/-!
# Attaining the general measured bound

The three-gate writer of `FlagOptimal` followed by the negative-outcome
CZ gives a complete physical instrument on the full three-wire space.
We count the actual record words and verify that their average attains
the lower bound under the same rules.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RiemannQITE25.MainResults.FlagAttainment

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.MatrixAlgebra.ProjectiveFix (kraus)
open Qatlib.Papers.RiemannQITE25.MainResults.FlagObstruction
open Qatlib.Papers.RiemannQITE25.MainResults.FlagLayers
open Qatlib.Papers.RiemannQITE25.MainResults.FlagLowerBound (correction)
open Qatlib.Papers.RiemannQITE25.MainResults.FlagOptimal (feedbackWord)
open Qatlib.Papers.RiemannQITE25.MainResults.MeasuredFlags
open Qatlib.Papers.RiemannQITE25.MainResults.FlagReadout
open Qatlib.Papers.RiemannQITE25.MainResults.FlagHistory

/-- The unitary CZ from the measured feedback word. -/
def cz : Double :=
  ⟨correction (feedbackWord true), by
    simp only [feedbackWord,↓reduceIte,correction,Matrix.one_mul]
    apply diagonal_mem_unitaryGroup
    intro x
    split <;> simp⟩

/-- Read the flag, reset it and apply CZ only on the negative record. -/
def history (b : Bool) : List Step :=
  .single 1 1 (measureReset b) :: if b then [.joint (.both cz 1)] else []

/-- The recorded operations combine the actual two-wire feedback with
the measured reset of the flag. -/
theorem form (b : Bool) :
    run (history b) = TensorGate (correction (feedbackWord b)) (measureReset b) := by
  cases b
  · simp [history,run,tensorGate_one,feedbackWord,correction]
  · simp only [history,↓reduceIte,run,FlagLimit.layer,controls,tensorGate_one,
      Matrix.one_mul,tensorGate_mul,Matrix.mul_one]
    change TensorGate (correction (feedbackWord true))
      ((1 : Matrix Bool Bool ℂ) * measureReset true) = _
    rw [Matrix.one_mul]

/-- Kraus entries including the measurement amplitude. -/
theorem entry (b : Bool) (x y : Pair) (u : Bool) :
    branch (history b) x (y,u) = correction (feedbackWord b) x y * Hadamard b u := by
  simp [branch,form,tensorGate_apply,measureReset]

/-- Trace preservation holds for all inputs of the instrument,
including both basis choices of the target at every address. -/
theorem complete :
    ∑ b, (branch (history b))ᴴ * branch (history b) = 1 := by
  let C := fun b => correction (feedbackWord b)
  have hc (b : Bool) : (C b)ᴴ * C b = 1 := by
    cases b
    · simp [C,feedbackWord,correction]
    · exact Matrix.mem_unitaryGroup_iff'.mp cz.property
  have hh : Hadamardᴴ * Hadamard = 1 := Matrix.mem_unitaryGroup_iff'.mp hadamard_unitary
  ext ⟨x,t⟩ ⟨y,u⟩
  calc
    _ = ∑ b, ((C b)ᴴ * C b) x y * (star (Hadamard b t) * Hadamard b u) := by
      simp only [Matrix.sum_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,entry,
        Finset.sum_mul,star_mul,C]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = (1 : Matrix Pair Pair ℂ) x y * (Hadamardᴴ * Hadamard) t u := by
      simp only [hc,← Finset.mul_sum]
      rfl
    _ = _ := by
      rw [hh]
      simp [Matrix.one_apply,and_comm]
      split_ifs <;> simp_all

/-- Both histories return exactly the same scalar identity on the code. -/
theorem effective (b : Bool) :
    branch (history b) * code (fun _ => 1) = (Real.sqrt 2 : ℂ)⁻¹ • 1 := by
  ext y x
  rw [column,entry]
  cases b <;> simp [feedbackWord,correction,Matrix.one_apply,Hadamard]
  split_ifs <;> simp_all

/-- The nonselective channel implements the identity on the encoded inputs. -/
theorem exact_recovery : Erases (fun b => branch (history b)) (fun _ => 1) := by
  intro ρ
  have h : ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 = (2:ℂ)⁻¹ := by
    rw [inv_pow,← Complex.ofReal_pow,Real.sq_sqrt (by norm_num),Complex.ofReal_ofNat]
  simp only [kraus,effective,Matrix.conjTranspose_smul,Matrix.conjTranspose_one,
    Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one,smul_smul,
    star_inv₀,Complex.star_def,Complex.conj_ofReal,← pow_two,h,Fintype.sum_bool,← add_smul]
  rw [show (2:ℂ)⁻¹ + (2:ℂ)⁻¹ = 1 by norm_num,one_smul]

/-- A concrete join in the unrestricted record model. -/
def witness : FlagLedger.Join Bool where
  writer := FlagOptimal.gates
  phase := fun _ => 1
  records := history
  unit := fun _ => norm_one
  forward := FlagOptimal.action
  complete := complete
  erases := exact_recovery

/-- The three-interaction writer and conditional CZ attain the bound. -/
theorem attained : FlagLedger.cost witness = 7/2 := by
  have h := unit_mass exact_recovery
  simp only [amplitude,effective,Matrix.smul_apply,Matrix.one_apply_eq,smul_eq_mul,mul_one,
    Fintype.sum_bool] at h
  simp only [FlagLedger.cost,witness,FlagOptimal.gates,List.length_cons,List.length_nil,
    Fintype.sum_bool,amplitude,effective,Matrix.smul_apply,Matrix.one_apply_eq,smul_eq_mul,mul_one]
  rw [show interactions (history true) = 1 from rfl,show interactions (history false) = 0 from rfl]
  push_cast
  linarith

end Qatlib.Papers.RiemannQITE25.MainResults.FlagAttainment
