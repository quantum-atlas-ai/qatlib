/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.SharedFlag
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Data pulses controlled by separate work bits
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
variable {τ : Type*} {N : ℕ} {J₀ : ℝ}
variable {op : τ → Matrix (Fin D) (Fin D) ℂ} {sites : τ → Finset (Fin N)}
variable {us vs : List τ} {gs : List (List τ)} {a₀ b₀ : τ}
variable {c₀ W₀ r₀ : ℕ}
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.LocalMachine.LocalTransport
open Qatlib.Concepts.BlockEncoding.LCU


/-- A block-selected gate acts on each control slice of an
arbitrary, possibly entangled input by the corresponding matrix. -/
theorem select_slice {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    (U : α → Matrix β β ℂ) (v : QState (α × β)) (a : α) (b : β) :
    ApplyGate (select U) v (a,b) = ApplyGate (U a) (fun c => v (a,c)) b := by
  simp [ApplyGate,select,Matrix.mulVec,dotProduct,Fintype.sum_prod_type,ite_mul]

/-- Tensoring with the identity acts independently on each slice. -/
theorem idle_slice {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    (H : Matrix β β ℂ) (v : QState (α × β)) (a : α) (b : β) :
    ApplyGate (TensorGate (1 : Matrix α α ℂ) H) v (a,b) =
      ApplyGate H (fun c => v (a,c)) b := by
  simp [ApplyGate,TensorGate,Matrix.mulVec,dotProduct,Fintype.sum_prod_type,one_apply,ite_mul]

/-- A controlled gate using work bit j. Its matrix acts as the
identity on all Fourier labels and on the original query flag. -/
def slotGate (m : ℕ) (j : Fin W₀) (H : Matrix (Fin D) (Fin D) ℂ) :=
  select fun a : WorkBits W₀ =>
    TensorGate (1 : Matrix (Fin m) (Fin m) ℂ)
      (TensorGate (1 : Matrix Bool Bool ℂ) (if a j then H else 1))

/-- A unitary data operation gives a unitary on every control
string, including strings outside the encoded subspace. -/
theorem slot_unitary (m : ℕ) (j : Fin W₀) (hh : H ∈ unitaryGroup (Fin D) ℂ) :
    slotGate m j H ∈ unitaryGroup (ParallelData W₀ m D) ℂ := by
  apply select_unitary
  intro a
  apply tensorGate_unitary (unitaryGroup (Fin m) ℂ).one_mem
  apply tensorGate_unitary (unitaryGroup Bool ℂ).one_mem
  split
  · exact hh
  exact (unitaryGroup _ _).one_mem

/-- One gate controlled on a work bit implements precisely the
old flag control on every coherently encoded phase-register state. -/
theorem slot_action (j : Fin W₀) (H : Matrix (Fin D) (Fin D) ℂ)
    (v : QState (PhaseData m D)) :
    ApplyGate (slotGate m j H) (encodeFlag Finset.univ v) =
      encodeFlag Finset.univ (ApplyGate (flagged m H) v) := by
  funext z
  obtain ⟨a,k,b,x⟩ := z
  rw [slotGate,select_slice,idle_slice,idle_slice]
  by_cases he : a = flagMask Finset.univ b
  · subst a
    simp only [encodeFlag,ite_true,flagged,idle_slice,controlOracle,select_slice]
    simp [flagMask]
  simp [encodeFlag,he,ApplyGate,Matrix.mulVec,dotProduct]

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
