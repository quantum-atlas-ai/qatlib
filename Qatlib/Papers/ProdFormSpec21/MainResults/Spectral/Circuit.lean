/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.Scale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The ordered physical circuit and its exact number of layer exponentials
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.ProdFormSpec21.MainResults.Spectral

open Matrix Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {ρ P Q U V W A B H X Y : Matrix ι ι ℂ}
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
open Qatlib.Foundations.QueryWordCore.Circuit

/-- The concrete chronological word including all L repetitions. -/
def execution (layers : Fin m → Matrix (Fin D) (Fin D) ℂ) (t : ℝ) (L : ℕ) :=
  RepeatCircuit (layerWord t (written layers)) L

/-- Each gate of a single layer pass is a unitary when its
corresponding layer is Hermitian. -/
theorem one_pass (t : ℝ) (xs : List (Matrix (Fin D) (Fin D) ℂ))
    (h : ∀ H ∈ xs, H.IsHermitian) : IsUnitaryCircuit (layerWord t xs) := by
  induction xs with
  | nil => exact isUnitaryCircuit_nil
  | cons H xs ih =>
    rw [layerWord,isUnitaryCircuit_append]
    exact ⟨ih (fun A ha => h A (List.mem_cons_of_mem _ ha)),by
      simp [hamiltonianEvolution_unitary (h H List.mem_cons_self) t]⟩

/-- A pass uses precisely one fixed gate per layer and
no occurrences of an independent oracle. -/
theorem pass_charge (t : ℝ) (xs : List (Matrix (Fin D) (Fin D) ℂ)) :
    GateCount (layerWord t xs) = xs.length ∧ QueryCount (layerWord t xs) = 0 := by
  induction xs with
  | nil => exact ⟨rfl,rfl⟩
  | cons H xs ih => simp [layerWord,gateCount_append,queryCount_append,GateCount,QueryCount,ih]

/-- The actual word is unitary, has exactly mL physical
layer exponentials and executes the same power used in the
error estimates on every input. -/
theorem execution_spec (hl : ∀ i, (layers i).IsHermitian) (t : ℝ) (L : ℕ) :
    IsUnitaryCircuit (execution layers t L) ∧
    GateCount (execution layers t L) = L*m ∧
    QueryCount (execution layers t L) = 0 ∧
    ∀ v, Run 1 (execution layers t L) v = ApplyGate (step layers t ^ L) v := by
  have h := pass_charge t (written layers)
  exact ⟨(one_pass t _ (written_hermitian hl)).repeatCircuit _,
    by rw [execution,gateCount_repeatCircuit,h.1,written,List.length_reverse,List.length_ofFn],
    by rw [execution,queryCount_repeatCircuit,h.2,mul_zero],
    run_product_formula t _ L⟩

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
