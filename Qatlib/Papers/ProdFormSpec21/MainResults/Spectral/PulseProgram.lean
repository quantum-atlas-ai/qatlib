/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.CellBounds
public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.Circuit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Compiled two-pulse program and exact charged gate count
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


/-- A chronological list for the first n right-endpoint cells. The
rightmost exponential of (26) executes before the leftmost one. -/
def pulseProgram (F G : Matrix (Fin D) (Fin D) ℂ) (δ : ℝ) (M : ℕ) : ℕ → Circuit (Fin D)
  | 0 => []
  | n+1 => pulseProgram F G δ M n ++
      [Step.gate (HamiltonianEvolution G (δ*sampleAt M (n+1))),
       Step.gate (HamiltonianEvolution F (δ*(1-sampleAt M (n+1))))]

/-- The physical program charges exactly the two layer exponentials
per printed cell and contains no separate oracle instructions. -/
theorem pulse_charge (hf : F.IsHermitian) (hg : G.IsHermitian)
    (δ : ℝ) (M n : ℕ) :
    IsUnitaryCircuit (pulseProgram F G δ M n) ∧
    GateCount (pulseProgram F G δ M n) = 2*n ∧ QueryCount (pulseProgram F G δ M n) = 0 := by
  induction n with
  | zero => simp [pulseProgram]
  | succ n ih =>
    simp [pulseProgram,gateCount_append,queryCount_append,GateCount,QueryCount,
      hamiltonianEvolution_unitary hf,hamiltonianEvolution_unitary hg,ih.1,ih.2.1,ih.2.2,Nat.mul_add]

/-- On every input the charged pulse sequence implements the split sweep. -/
theorem pulse_run (F G : Matrix (Fin D) (Fin D) ℂ) (δ : ℝ)
    (M n : ℕ) (ψ : QState (Fin D)) :
    Run 1 (pulseProgram F G δ M n) ψ = ApplyGate (sweep (splitStep F G δ M) n) ψ := by
  induction n with
  | zero => simp [pulseProgram,sweep,applyGate_one]
  | succ n ih =>
    rw [pulseProgram,run_append,ih,sweep,split_step_eq,applyGate_mul,applyGate_mul]
    rfl

/-- Omit the last zero-duration pulse in the final cell. The
resulting physical program retains the same time and sampling grid. -/
def activeProgram (F G : Matrix (Fin D) (Fin D) ℂ) (t : ℝ) (M : ℕ) :=
  pulseProgram F G (t/M) M (M-1) ++ [Step.gate (HamiltonianEvolution G (t/M))]

/-- The shortened program executes the same evolution on every input
and charges precisely 2M−1 physical pulse gates for M positive cells. -/
theorem active_program (hf : F.IsHermitian) (hg : G.IsHermitian) (t : ℝ) (hm : 0 < M) :
    IsUnitaryCircuit (activeProgram F G t M) ∧
    GateCount (activeProgram F G t M) = 2*M-1 ∧ QueryCount (activeProgram F G t M) = 0 ∧
    ∀ ψ, Run 1 (activeProgram F G t M) ψ = ApplyGate (splitSweep F G t M) ψ := by
  obtain ⟨hu,hl,hq⟩ := pulse_charge hf hg (t/M) M (M-1)
  rw [activeProgram,isUnitaryCircuit_append,gateCount_append,queryCount_append,hl,hq]
  refine ⟨⟨hu,by simp [hamiltonianEvolution_unitary hg]⟩,?_,rfl,?_⟩
  · change 2*(M-1)+1 = 2*M-1
    omega
  intro ψ
  rw [run_append,pulse_run,splitSweep]
  have he : sweep (splitStep F G (t/M) M) M =
      splitStep F G (t/M) M M * sweep (splitStep F G (t/M) M) (M-1) := by
    cases M with
    | zero => omega
    | succ k => rfl
  rw [he,split_step_eq,applyGate_mul]
  simp [sampleAt,hm.ne']

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
