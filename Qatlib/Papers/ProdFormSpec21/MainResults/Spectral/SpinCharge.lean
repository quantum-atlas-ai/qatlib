/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.SpinMesh
public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.PulseProgram
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Resource accounting for the same fixed-duration qubit execution
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.ProdFormSpec21.MainResults.Spectral

open Matrix Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {t s x y h δ ε gap E : ℝ} {m n k L : ℕ}
open Qatlib.Concepts.TrotterFormula.LieStrang PhaseCircuit
variable {D : ℕ} {a b : ℂ}
variable {F G R S : Matrix (Fin D) (Fin D) ℂ}
variable {i j : Fin D} {J K : Finset (Fin D)}
variable {e f : OrthonormalBasis (Fin D) ℂ (EuclideanSpace ℂ (Fin D))}
variable {v w z : EuclideanSpace ℂ (Fin D)}
variable {d r : Fin D → ℂ} {u : Fin D → ℝ}
variable {layers : Fin m → Matrix (Fin D) (Fin D) ℂ}
open scoped InnerProductSpace
variable {A B H X Y Z U V W P Q V₀ R₀ P₀ : Matrix (Fin D) (Fin D) ℂ}
variable {M : ℕ} {g g₀ q α β γ : ℝ}
open Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Foundations.PureStateMath.QubitPauli

/-- Actual circuit for the spin example, with the final zero pulse omitted. -/
def spinProgram (t : ℝ) (M : ℕ) := activeProgram pauliZ pauliX t M

/-- Counting nonzero-duration gates gives the same asymptotic rate as
counting samples. Every gate is a single-spin rotation. -/
theorem spin_charge (ht : 0 < t) (h' : t ≤ 1/256) (hm : 2 ≤ M) (i : Fin 2) :
    IsUnitaryCircuit (spinProgram t M) ∧
    GateCount (spinProgram t M) = 2*M-1 ∧ QueryCount (spinProgram t M) = 0 ∧
    (∀ ψ, Run 1 (spinProgram t M) ψ = ApplyGate (splitSweep pauliZ pauliX t M) ψ) ∧
    t^2/(16*GateCount (spinProgram t M)) ≤ spinError t M i ∧
    spinError t M i ≤ t^2/(2*GateCount (spinProgram t M)) := by
  have hz : pauliZ.IsHermitian := pauliZ_conjTranspose
  have hx : pauliX.IsHermitian := pauliX_conjTranspose
  obtain ⟨hu,hg,hq,hr⟩ := active_program hz hx t (by omega : 0 < M)
  obtain ⟨hl,hh⟩ := spin_bounds ht h' hm i
  refine ⟨hu,hg,hq,hr,le_trans ?_ hl,hh.trans ?_⟩
  · refine div_le_div_of_nonneg_left (sq_nonneg t) (by positivity) ?_
    have hk : M ≤ GateCount (spinProgram t M) := by unfold spinProgram;omega
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hk) (by norm_num)
  have hk : GateCount (spinProgram t M) ≤ 2*M := by unfold spinProgram;omega
  have h₀ : 0 < GateCount (spinProgram t M) := by unfold spinProgram;omega
  refine div_le_div_of_nonneg_left (sq_nonneg t) (by positivity) ?_
  have hw : (GateCount (spinProgram t M):ℝ) ≤ 2*M := by exact_mod_cast hk
  linarith only [hw]

/-- A common tail witness defeats inverse-square bounds under either
counting convention, even when the zero-duration gate is removed. -/
theorem spin_exceeds_gates (ht : 0 < t) (h' : t ≤ 1/256) (i : Fin 2)
    (C : ℝ) (hc : 0 ≤ C) (L : ℕ) :
    ∃ M ≥ L, 2 ≤ M ∧ M ≤ GateCount (spinProgram t M) ∧
      C/(M:ℝ)^2 < spinError t M i ∧
      C/(GateCount (spinProgram t M):ℝ)^2 < spinError t M i := by
  obtain ⟨M,hm,hm',hh⟩ := spin_exceeds_square ht h' i C L
  have hn := (spin_charge ht h' hm' i).2.1
  have hk : M ≤ GateCount (spinProgram t M) := by omega
  exact ⟨M,hm,hm',hk,hh,lt_of_le_of_lt (div_le_div_of_nonneg_left hc
    (by positivity) (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hk) 2)) hh⟩

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
