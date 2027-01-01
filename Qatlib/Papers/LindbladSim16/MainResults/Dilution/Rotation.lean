/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Dilution.Column
public import Qatlib.Papers.LindbladSim16.MainResults.Dilution.Output
public import Qatlib.Papers.LindbladSim16.MainResults.Dilution.Amplitude

@[expose] public section

/-!
# Changing a single dilution state through two reflections and discard
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Dilution

open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder Kronecker
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.BlockEncoding.StateBlockEncoding
open Qatlib.Concepts.SchattenDiamond.DiamondNorm
open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.Euler
open Qatlib.Papers.LindbladSim16.MainResults.Decomposition
open Qatlib.Papers.LindbladSim16.MainResults.Circuit
open Qatlib.Papers.LindbladSim16.MainResults.Truncation

variable {D m q r h : ℕ} {J A : Type} {t η : ℝ}
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.RawChannelWord.CptpWordBound
open Qatlib.Concepts.ReferenceError.RefTraceError

open Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Concepts.BlockEncoding.Encoding
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Papers.LindbladSim16.MainResults.ControlEncoding

variable {I : Type} [Fintype I] [DecidableEq I] {U : Gate I D}
  {x y : ℝ} (z : I)

private theorem single (U : Gate I D) (hx : 0 ≤ x) (a : I) (b : Bool) :
    entry (fresh U (dilute D x)) (a,b) (z,false) =
      (amplitude x b : ℂ) • entry U a z := by
  rw [fresh_entry]
  have hd : entry (dilute D x) b false = (amplitude x b : ℂ) • (1 : Operator D) := by
    ext i j
    simp only [entry,dilute,Matrix.kronecker_apply,
      nonnegativePrepare_column _ _ (amplitude_nonneg hx),Matrix.smul_apply,smul_eq_mul]
  rw [hd,Matrix.smul_mul,Matrix.one_mul]

theorem difference (U : Gate I D) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    fresh U (dilute D x) * encodingFiber (I:=Fin D) (z,false) -
    fresh U (dilute D y) * encodingFiber (I:=Fin D) (z,false) =
      columns (fun p : I × Bool => ((amplitude x p.2 - amplitude y p.2:ℝ):ℂ) • entry U p.1 z) := by
  ext ⟨⟨a,b⟩,i⟩ j
  rw [Matrix.sub_apply,fiber_action,fiber_action]
  change entry (fresh U (dilute D x)) (a,b) (z,false) i j -
    entry (fresh U (dilute D y)) (a,b) (z,false) i j = _
  rw [single z U hx,single z U hy]
  simp only [columns,Matrix.smul_apply,Complex.ofReal_sub,sub_smul]

/-- Two physically amplified controls, differing only in the extra
qubit, can be compared from its state amplitudes. -/
theorem transfer (hu : U ∈ Matrix.unitaryGroup _ ℂ) (ok : I × Bool → Bool)
    (hx : 0 ≤ x) (hx' : x ≤ 1) (hy : 0 ≤ y) (hy' : y ≤ 1) (hη : 0 ≤ η)
    (h : (∑ b, (amplitude x b - amplitude y b)^2) ≤ η^2) :
    finiteDiamondNorm
      ((Circuit.output _ (fresh_unitary hu (dilute_unitary D hx hx')) (z,false) ok).map -
      (Circuit.output _ (fresh_unitary hu (dilute_unitary D hy hy')) (z,false) ok).map) ≤
        ENNReal.ofReal (10*η) := by
  apply output_bound
  rw [difference z U hx hy]
  apply le_of_sq_le_sq _ hη
  exact (scaled_norm hu z (fun b => amplitude x b-amplitude y b)).trans h

end Qatlib.Papers.LindbladSim16.MainResults.Dilution
