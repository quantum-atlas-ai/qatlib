/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.PhaseNoise.Law
public import Qatlib.Papers.LindbladSim16.MainResults.Completion.Maps
public import Qatlib.Papers.LindbladSim16.MainResults.Boolean.Read
public import Qatlib.Papers.LindbladSim16.MainResults.Wires.Sign

@[expose] public section

/-!
# The unconditioned channel of a reversible sign calculation
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.PhaseNoise

open Matrix hiding gram
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.BooleanFourier.CubeExpansion
open Qatlib.Concepts.LindbladFlow.GkslSemigroup
open Qatlib.Concepts.LindbladFlow.GkslSemigroup.LindbladSemigroupCore
open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.Euler
open Qatlib.Papers.LindbladSim16.MainResults.GateBound

variable {W I J : Type} {n m a b k g : ℕ} {t : ℝ}

open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.BlockEncoding.StateBlockEncoding
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Papers.LindbladSim16.MainResults.Circuit
open Qatlib.Papers.LindbladSim16.MainResults.Native (Compiles Realized pair)
open Qatlib.Papers.LindbladSim16.MainResults.Wires (Net Signals source bits)
open Qatlib.Papers.LindbladSim16.MainResults.Boolean (Has Constants available)

variable {D N c d u v : ℕ} {K : Type}

/-- The real sign produced by a Z gate on the computed bit. -/
def bitSign (b : Bool) : ℝ := if b then -1 else 1

theorem native_sign (b : Bool) : Native.sign b = (bitSign b:ℂ) := by
  cases b <;> simp [bitSign,Native.sign]

variable [Fintype I] [DecidableEq I]
  (U : Matrix I I ℂ) (p : I × Fin D → Bool)

/-- Prepare a sample register and apply a phase determined by it
and the data basis state. The whole auxiliary register is discarded. -/
def phaseGate : Gate I D := Native.mark p * prepareRegister U

theorem phase_entry (a z : I) :
    entry (phaseGate U p) a z =
      Matrix.diagonal fun i => (bitSign (p (a,i)):ℂ) * U a z := by
  ext i j
  change phaseGate U p (a,i) (z,j) = _
  rw [phaseGate,Native.mark,Matrix.diagonal_mul,native_sign]
  by_cases h : i=j
  · subst j
    simp [prepareRegister]
  · simp [prepareRegister,h]

theorem contribution (a z : I) (X : Operator D) (i j : Fin D) :
    let A := entry (phaseGate U p) a z
    (A * X * Aᴴ) i j =
      ((‖U a z‖^2 * (bitSign (p (a,i))*bitSign (p (a,j))):ℝ):ℂ) * X i j := by
  intro A
  rw [show A = _ from phase_entry U p a z,
    Matrix.diagonal_conjTranspose,Matrix.mul_diagonal,Matrix.diagonal_mul,Pi.star_apply]
  rw [Complex.star_def,map_mul,Complex.conj_ofReal,Complex.ofReal_mul,Complex.ofReal_mul,
    ← Complex.normSq_eq_norm_sq,←Complex.mul_conj]
  ring

/-- Tracing out the sample multiplies each matrix entry by the
correlation of the two corresponding random signs. -/
theorem phase_read (μ : Law I) (z : I) (h : ∀ a, ‖U a z‖^2 = μ.mass a)
    (X : Operator D) (i j : Fin D) :
    Completion.raw (phaseGate U p) z X i j =
      (μ.mean (fun a => bitSign (p (a,i))*bitSign (p (a,j))):ℂ) * X i j := by
  rw [Completion.raw_eq]
  simp only [MatrixMap.of_kraus,LinearMap.sum_apply,LinearMap.coe_mk,AddHom.coe_mk,
    Matrix.sum_apply,Law.mean,Complex.ofReal_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← h]
  exact contribution U p a z X i j

end Qatlib.Papers.LindbladSim16.MainResults.PhaseNoise
