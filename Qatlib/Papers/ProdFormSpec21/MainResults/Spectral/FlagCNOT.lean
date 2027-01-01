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
# Reversible CNOT gates for preparing and uncomputing the shared flag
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


/-- A single CNOT as a reversible update of basis strings.
Only the flag and one work control participate. -/
def copyFlip (j : Fin W₀) (z : ParallelData W₀ m D) : ParallelData W₀ m D :=
  (flipTarget j z.2.2.1 z.1,z.2)

/-- Each copy or uncopy pulse is its own inverse. -/
theorem copy_flip_twice (j : Fin W₀) (m D : ℕ) :
    Function.Involutive (copyFlip (m := m) (D := D) j) := by
  rintro ⟨a,r⟩
  exact Prod.ext (flip_involutive j r.2.1 a) rfl

/-- Matrix gate for the specified CNOT. -/
def copyGate (m D : ℕ) (j : Fin W₀) :=
  permMatrix (copyFlip (m := m) (D := D) j)

/-- Every copy gate is unitary on the full register, including
inputs outside the intended clean-control subspace. -/
theorem copy_unitary (m D : ℕ) (j : Fin W₀) :
    copyGate m D j ∈ unitaryGroup (ParallelData W₀ m D) ℂ :=
  permMatrix_unitary (copy_flip_twice j m D)

/-- A single CNOT correctly adds the flag to the coherent encoding
on every complex state of the old register. -/
theorem copy_flag {j : Fin W₀} {S : Finset (Fin W₀)} (hj : j ∉ S)
    (v : QState (PhaseData m D)) :
    ApplyGate (copyGate m D j) (encodeFlag S v) = encodeFlag (insert j S) v := by
  funext z
  rw [copyGate,applyGate_permMatrix (copy_flip_twice j m D)]
  have he : flipTarget j z.2.2.1 z.1 = flagMask S z.2.2.1 ↔
      z.1 = flagMask (insert j S) z.2.2.1 := by
    rw [← flip_mask hj]
    have h := flip_involutive j z.2.2.1
    constructor
    · exact fun hh => (h _).symm.trans (congrArg _ hh)
    exact fun hh => (congrArg _ hh).trans (h _)
  simp only [encodeFlag,copyFlip,he]

/-- Reapplying the same CNOT erases a selected work bit and
leaves all remaining amplitudes unchanged. -/
theorem uncopy_flag {j : Fin W₀} {S : Finset (Fin W₀)} (hj : j ∉ S)
    (v : QState (PhaseData m D)) :
    ApplyGate (copyGate m D j) (encodeFlag (insert j S) v) = encodeFlag S v := by
  rw [← copy_flag hj,← applyGate_mul,copyGate,permMatrix_mul_self (copy_flip_twice _ _ _),
    applyGate_one]

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
