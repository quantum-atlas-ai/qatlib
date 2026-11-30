/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.MatrixAccess.MatrixBackend.GeneratedWords.NativeGeneratedMultiNode
public import Qatlib.Concepts.MatrixAccess.MatrixBackend.GeneratedWords.Neumann.FreshFlagWord
public import Qatlib.Concepts.MatrixAccess.MatrixBackend.GeneratedWords.NativeGeneratedShiftBudget
public import Qatlib.Concepts.MatrixAccess.MatrixBackend.GeneratedWords.NativeGroupedNeumannConsumer
public import Qatlib.Concepts.MatrixAccess.MatrixBackend.GeneratedWords.NativeRationalColumnCertificate
public import Qatlib.Concepts.MatrixAccess.MatrixBackend.GeneratedWords.HouseholderTableConsumer
public import Qatlib.Concepts.MatrixAccess.MatrixBackend.NativeWords.RationalCircle
public import Qatlib.Concepts.MatrixAccess.MatrixBackend.NativeWords.HouseholderRotationTable
public import Qatlib.Concepts.MatrixContour.ContourCalc.ContourModel

@[expose] public section

open Qatlib.Concepts.MatrixAccess.MatrixBackend.GeneratedWords.Neumann

open Qatlib.Concepts.AEMeanReadout.LayeredMeanLaw
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.LcuPostselect.ScaledLCU
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
open Qatlib.Concepts.BlockEncoding
open Qatlib.Concepts.BlockEncoding.Encoding
/-! Generated node precision in the actual table-weighted shared query word.
The outer table is supplied rational data: its grouped residual is computed,
not an assumed operator error. Logical rotations, phases, SELECT and frame
reflections are charged instructions, not synthesized elementary gates. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
noncomputable section
namespace QatlibTests.GeneratedMultiNode
open Qatlib.Concepts.MatrixAccess.MatrixBackend.NativeWords Qatlib.Foundations.OpCalculus.ContourCalc Qatlib.Concepts.MatrixContour.ContourCalc Qatlib.Concepts.MatrixAccess.MatrixBackend.GeneratedWords Qatlib.Concepts.MatrixAccess.MatrixBackend.GeneratedWords.Data Qatlib.Concepts.MatrixAccess.MatrixBackend.GeneratedWords.Prep

open Matrix
open scoped BigOperators Kronecker Matrix.Norms.L2Operator

variable {J H I : Type} [Fintype J] [DecidableEq J]
  [Fintype H] [DecidableEq H] [Fintype I] [DecidableEq I]

/-- The generated single-node theorem bounds the actual clean polynomial
used by the shared word, with no b² degradation of the logarithmic budget. -/
theorem consume_native_generated_clean_node_error
    (K k : ℕ) (hK : 2 ≤ K) (α B x y : ℚ)
    (hα : 0<α) (hB : α ≤ B) (hz : x*x+y*y ≤ (B-α)^2)
    (A : Matrix I I ℂ) (U : Matrix H H ℂ) (F : Matrix H I ℂ)
    (r : ℝ) (hbe : BlockEncoding A U F F (α : ℝ) 0) (hr : 0<r)
    (hsep : ∀ w ∈ matrixNumericalRange A, r ≤ ‖gaussianRatComplex (x,y)-w‖)
    (hcondition : jointResolventCondition (B : ℝ) r ≤ (K : ℝ)) :
    let p := nativeShiftBudgetPrecision K k
    let b := nativeShiftBudgetCutoff K k
    ‖matrixResolvent A (gaussianRatComplex (x,y)) - ((b : ℝ)/(B : ℝ)) •
      cleanEndpointBlock b A (α : ℝ)
        (fun _ : Unit => nativeShiftCircles α B x y p)
        (fun _ => nativePhaseCircle x y p) (fun _ => nativeShiftSlack α B x y) ()‖ ≤
      ((2 : ℝ)⁻¹)^k/(B : ℝ) := by
  exact Qatlib.Concepts.MatrixAccess.MatrixBackend.GeneratedWords.Data.native_generated_clean_node_error K k hK α B x y hα hB hz A U F r hbe hr hsep hcondition

local instance generatedMultiInnerDecEq (b : ℕ) : DecidableEq
    (NeumannBranchSpace (b-1) (Fin b × (Reg 6 × H))) := Classical.decEq _
local instance generatedMultiOuterDecEq (n b : ℕ) : DecidableEq
    (Option (Fin n) × NeumannBranchSpace (b-1) (Fin b × (Reg 6 × H))) := Classical.decEq _

/-- Same original input and frame at all nodes. The outer normalization is
the checked coordinate mass L, with duplicate slack labels grouped before D.
All error and count conclusions concern this one expanded logical word. -/
theorem consume_native_generated_multinode_checked
    {n : ℕ} (K k : ℕ) (hK : 2 ≤ K)
    (node : Option (Fin n) → J) (hnode : Function.Surjective node)
    (rs : List (Fin n × Qatlib.Concepts.MatrixAccess.MatrixBackend.NativeWords.Circle)) (phase : Option (Fin n) → Qatlib.Concepts.MatrixAccess.MatrixBackend.NativeWords.Circle)
    (weights : J → GaussianRat) (L D : ℚ)
    (hmass : rationalWeightMassCheck weights L=true)
    (hcolumn : rationalColumnCheck node rs phase weights L D=true)
    (α B : ℚ) (x y : J → ℚ) (hα : 0<α) (hB : α ≤ B)
    (hz : ∀ j, x j*x j+y j*y j ≤ (B-α)^2)
    (A : Matrix I I ℂ) (U : Matrix H H ℂ) (F : Matrix H I ℂ)
    (r : J → ℝ) (hbe : BlockEncoding A U F F (α : ℝ) 0) (hr : ∀ j, 0<r j)
    (hsep : ∀ j, ∀ w ∈ matrixNumericalRange A, r j ≤ ‖gaussianRatComplex (x j,y j)-w‖)
    (hcondition : ∀ j, jointResolventCondition (B : ℝ) (r j) ≤ (K : ℝ)) :
    let p := nativeShiftBudgetPrecision K k
    let b := nativeShiftBudgetCutoff K k
    let ps := fun j => nativeShiftCircles α B (x j) (y j) p
    let q := fun j => nativePhaseCircle (x j) (y j) p
    let slack := fun j => nativeShiftSlack α B (x j) (y j)
    ∃ hb : 0<b,
      let W := householderInputWord rs (fun a => phaseScalar (phase a))
        (cleanEndpointBody b hb F (fun a => ps (node a))
          (fun a => q (node a)) (fun a => slack (node a)))
      WellFormedAdjointCircuit W ∧
      BlockEncoding (∑ j, gaussianRatComplex (weights j) •
          matrixResolvent A (gaussianRatComplex (x j,y j)))
        (evaluate (cleanEndpointOracle (J := Option (Fin n)) b U) W)
        (tagFrame none (cleanEndpointFrame b hb F))
        (tagFrame none (cleanEndpointFrame b hb F))
        ((L : ℝ)*((b : ℝ)/(B : ℝ)))
        ((L : ℝ)*(((2 : ℝ)⁻¹)^k/(B : ℝ))+
          (L : ℝ)*((b : ℝ)/(B : ℝ))*(D : ℝ)) ∧
      adjointQueryCount W=2*b-1 ∧
      adjointGateCount W=2*b+(2*b-1)*3+4*rs.length+3 := by
  exact Qatlib.Concepts.MatrixAccess.MatrixBackend.GeneratedWords.Data.native_generated_multinode_checked K k hK node hnode rs phase weights L D hmass hcolumn α B x y hα hB hz A U F r hbe hr hsep hcondition

/-- Canonical coordinate mass and residual are computed from the supplied
table. No L/D certificate, PREP completion or per-node budget is an input.
This does not assert a universal accuracy rate for the outer producer. -/
theorem consume_native_generated_multinode
    {n : ℕ} (K k : ℕ) (hK : 2 ≤ K)
    (node : Option (Fin n) → J) (hnode : Function.Surjective node)
    (rs : List (Fin n × Qatlib.Concepts.MatrixAccess.MatrixBackend.NativeWords.Circle)) (phase : Option (Fin n) → Qatlib.Concepts.MatrixAccess.MatrixBackend.NativeWords.Circle)
    (weights : J → GaussianRat) (hmass : 0<rationalWeightMass weights)
    (α B : ℚ) (x y : J → ℚ) (hα : 0<α) (hB : α ≤ B)
    (hz : ∀ j, x j*x j+y j*y j ≤ (B-α)^2)
    (A : Matrix I I ℂ) (U : Matrix H H ℂ) (F : Matrix H I ℂ)
    (r : J → ℝ) (hbe : BlockEncoding A U F F (α : ℝ) 0) (hr : ∀ j, 0<r j)
    (hsep : ∀ j, ∀ w ∈ matrixNumericalRange A, r j ≤ ‖gaussianRatComplex (x j,y j)-w‖)
    (hcondition : ∀ j, jointResolventCondition (B : ℝ) (r j) ≤ (K : ℝ)) :
    let L := rationalWeightMass weights
    let D := rationalColumnD node rs phase weights L
    let p := nativeShiftBudgetPrecision K k
    let b := nativeShiftBudgetCutoff K k
    let ps := fun j => nativeShiftCircles α B (x j) (y j) p
    let q := fun j => nativePhaseCircle (x j) (y j) p
    let slack := fun j => nativeShiftSlack α B (x j) (y j)
    ∃ hb : 0<b,
      let W := householderInputWord rs (fun a => phaseScalar (phase a))
        (cleanEndpointBody b hb F (fun a => ps (node a))
          (fun a => q (node a)) (fun a => slack (node a)))
      WellFormedAdjointCircuit W ∧
      BlockEncoding (∑ j, gaussianRatComplex (weights j) •
          matrixResolvent A (gaussianRatComplex (x j,y j)))
        (evaluate (cleanEndpointOracle (J := Option (Fin n)) b U) W)
        (tagFrame none (cleanEndpointFrame b hb F))
        (tagFrame none (cleanEndpointFrame b hb F))
        ((L : ℝ)*((b : ℝ)/(B : ℝ)))
        ((L : ℝ)*(((2 : ℝ)⁻¹)^k/(B : ℝ))+
          (L : ℝ)*((b : ℝ)/(B : ℝ))*(D : ℝ)) ∧
      adjointQueryCount W=2*b-1 ∧
      adjointGateCount W=2*b+(2*b-1)*3+4*rs.length+3 := by
  exact Qatlib.Concepts.MatrixAccess.MatrixBackend.GeneratedWords.Data.native_generated_multinode K k hK node hnode rs phase weights hmass α B x y hα hB hz A U F r hbe hr hsep hcondition

end QatlibTests.GeneratedMultiNode
