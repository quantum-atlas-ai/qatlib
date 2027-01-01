/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Selector.Family
import Qatlib.Papers.LindbladSim16.MainResults.Circuit.Segment

@[expose] public section

/-!
# A constant gap between distinct jump selectors

Reading the coherence between the target qubit states at one address
recovers the sign, even if the output work registers are discarded.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Selector

open Matrix hiding gram
open Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder
open Qatlib.Concepts.LindbladFlow.GkslSemigroup
open Qatlib.Concepts.LindbladFlow.GkslSemigroup.LindbladSemigroupCore
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.SchattenDiamond.DiamondNorm
open Qatlib.Concepts.ReferenceError.RefTraceError

open Qatlib.Foundations.BooleanFourier.CubeExpansion
open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.Decomposition
open Qatlib.Papers.LindbladSim16.MainResults.Euler
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Foundations.OperatorErrors.OperatorError

variable {n m g : ℕ} {W : Type} [Fintype W] [DecidableEq W]

open Qatlib.Papers.LindbladSim16.MainResults.GateBound
open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.BlockEncoding.StateBlockEncoding
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Papers.LindbladSim16.MainResults.Circuit

/-- Off-diagonal matrix unit supported at a single address. -/
def test (e : Code n) (s : SignCube (Fin n)) : Operator (dim (Sites n)) :=
  Matrix.single (e (numbering n s,basis Unit {()})) (e (numbering n s,basis Unit ∅)) 1

theorem test_pos (e : Code n) (s : SignCube (Fin n)) : 0 < (test e s).traceNorm := by
  refine lt_of_le_of_ne (Matrix.traceNorm_nonneg _) fun he => ?_
  have hz := (Matrix.traceNorm_zero_iff _).mp he.symm
  have h := congrArg (fun M : Operator (dim (Sites n)) =>
    M (e (numbering n s,basis Unit {()})) (e (numbering n s,basis Unit ∅))) hz
  simp [test] at h

theorem respond (e : Code n) (f : Table n) (s : SignCube (Fin n)) :
    action e f (test e s) = (GateBound.sign f s:ℂ) • test e s := by
  rw [action_apply,diagonal,Matrix.diagonal_conjTranspose]
  ext i j
  rw [Matrix.mul_diagonal,Matrix.diagonal_mul]
  by_cases hi : i = e (numbering n s,basis Unit {()})
  · by_cases hj : j = e (numbering n s,basis Unit ∅)
    · subst i; subst j
      simp [test,character,signs,GateBound.sign]
    · simp [test,Ne.symm hj]
  · simp [test,Ne.symm hi]

/-- Distinct tables define channels at full distance at least two. -/
theorem distinct (e : Code n) {f f' : Table n} {b : ℝ} (hb : 0 ≤ b) (hu : b < 2)
    (h : finiteDiamondNorm (action e f - action e f') ≤ ENNReal.ofReal b) : f = f' := by
  by_contra hn
  obtain ⟨s,hs⟩ := difference_at hn
  have hx := Reset.test hb h (test e s)
  rw [LinearMap.sub_apply,respond,respond,←sub_smul,←Complex.ofReal_sub,Matrix.traceNorm_smul,
    Complex.norm_real,Real.norm_eq_abs,hs] at hx
  exact (not_lt_of_ge (le_of_mul_le_mul_right hx (test_pos e s))) hu

/-- Even error 1/4 leaves the selector tables distinguishable after
rounding the individual two-qubit gates. -/
theorem separated (e : Code n) (f f' : Table n)
    (U V : Module.End ℂ (Operator (dim (Sites n))))
    (h₁ : finiteDiamondNorm (U - action e f) ≤ ENNReal.ofReal (1/4))
    (h₂ : finiteDiamondNorm (V - action e f') ≤ ENNReal.ofReal (1/4))
    (h₃ : finiteDiamondNorm (U - V) ≤ ENNReal.ofReal (accuracy n)) :
    f = f' := by
  have ha : (0:ℝ) ≤ 1/4 := by norm_num
  have h₄ := diamond_triangle _ _ _ ha (accuracy_pos n).le (reverse_error ha h₁) h₃
  have h₅ := diamond_triangle _ _ _ (add_nonneg ha (accuracy_pos n).le) ha h₄ h₂
  exact distinct e (add_nonneg (add_nonneg ha (accuracy_pos n).le) ha)
    (by linarith only [accuracy_le n]) h₅

end Qatlib.Papers.LindbladSim16.MainResults.Selector
