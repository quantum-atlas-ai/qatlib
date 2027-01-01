/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Circuit.Series
public import Qatlib.Papers.LindbladSim16.MainResults.Circuit.Dilution

@[expose] public section

/-!
# The success column after a prescribed number of calls

The matrix uses the explicit purifier preparation and the multiplexed
unitary on each fresh register. A final qubit chooses the acceptance
amplitude required by the two-reflection step.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Circuit

open Matrix hiding gram
open Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder
open Qatlib.Concepts.LindbladFlow.GkslSemigroup
open Qatlib.Concepts.LindbladFlow.GkslSemigroup.LindbladSemigroupCore
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.SchattenDiamond.DiamondNorm
open Qatlib.Concepts.ReferenceError.RefTraceError

open Qatlib.Papers.LindbladSim16.MainResults.Euler
open Qatlib.Papers.RepeatedLind23.MainResults.Signal (Terms)
open Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Concepts.Execution.WorkspaceCP

variable {D m q : ℕ}

open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.BlockEncoding.StateBlockEncoding

open Qatlib.Papers.LindbladSim16.MainResults.Decomposition

variable {A B J : Type}

variable [Fintype J] [DecidableEq J] [Fintype A] [DecidableEq A]

/-- All purifier/indicator pairs, and one auxiliary qubit. -/
abbrev Tape (J A : Type) (n : ℕ) := (Fin n → J × A) × Bool

/-- Fiducial label at the beginning of a full segment. -/
def initial (j₀ : J) (z : A) (n : ℕ) : Tape J A n := (fun _ => (j₀,z),false)

/-- Accept when the indicator equals the fiducial value. -/
def passed (z : A) (a : J × A) : Bool := decide (a.2 = z)

/-- Accept a complete segment when all indicators and the qubit pass. -/
def success (z : A) (n : ℕ) (a : Tape J A n) : Bool := all (passed z) a.1 && !a.2

/-- The ideal Kraus list for the accepted branch. -/
def ideal (R : Rows D J A) (z : A) (n : ℕ) : Tape J A n → Operator D :=
  kept (word (n := n) (R.padded z))

/-- Repeated use of the coherent row circuit followed by one-qubit dilution. -/
def batch (R : Rows D J A) (j₀ : J) (z : A) (n : ℕ) : Gate (Tape J A n) D :=
  fresh (series (R.circuit j₀ z) n) (dilute D (R.root^n / 2))

variable (R : Rows D J A)

omit [DecidableEq J] [DecidableEq A] in
theorem dilution_nonneg (n : ℕ) : 0 ≤ R.root^n / 2 :=
  div_nonneg (pow_nonneg (Real.sqrt_nonneg _) _) zero_le_two

omit [DecidableEq J] [DecidableEq A] in
theorem dilution_le {n : ℕ} (h : R.weight^n ≤ 4) : R.root^n / 2 ≤ 1 := by
  have hs : (R.root^n)^2 ≤ 4 := by
    rw [← pow_mul,mul_comm n,pow_mul,R.root_sq]
    exact h
  nlinarith only [hs]

theorem batch_unitary (j₀ : J) (z : A) {n : ℕ} (hp : 0 < R.weight) (h : R.weight^n ≤ 4) :
    batch R j₀ z n ∈ Matrix.unitaryGroup _ ℂ :=
  fresh_unitary (series_unitary (R.circuit_unitary j₀ z hp) n)
    (dilute_unitary D (dilution_nonneg R n) (dilution_le R h))

theorem single_branch (j₀ : J) (z : A) (a : J × A) :
    branch (R.circuit j₀ z) (j₀,z) (passed z) a =
      (R.root : ℂ)⁻¹ • R.padded z a := by
  ext x y
  by_cases ha : a.2 = z <;>
    simpa [branch,passed,ha,entry] using R.projected j₀ z a x y

/-- Exact successful branch amplitude 1/2, without trace preservation. -/
theorem batch_branch (j₀ : J) (z : A) (n : ℕ) (hp : 0 < R.weight) (a : Tape J A n) :
    branch (batch R j₀ z n) (initial j₀ z n) (success z n) a =
      (1/2 : ℂ) • ideal R z n a := by
  rcases a with ⟨b,_|_⟩
  · unfold batch initial success
    rw [dilute_branch _ _ _ (dilution_nonneg R n),
      series_scaled _ _ _ _ _ (single_branch R j₀ z),smul_smul]
    have he : (R.root : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hp).ne'
    have hc : ((R.root^n/2 : ℝ) : ℂ) * (R.root : ℂ)⁻¹^n = (1/2 : ℂ) := by
      rw [Complex.ofReal_div,Complex.ofReal_pow,Complex.ofReal_ofNat,inv_pow]
      field_simp
    rw [hc]
    rfl
  · simp [branch,success,ideal,kept]

omit [DecidableEq J] in
theorem ideal_map (z : A) (n : ℕ) :
    MatrixMap.of_kraus (ideal R z n) (ideal R z n) =
      (MatrixMap.of_kraus R.op R.op : Module.End ℂ (Operator D))^n := by
  rw [ideal,kept_map,← kraus_power,R.padded_map]

end Qatlib.Papers.LindbladSim16.MainResults.Circuit
