/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.FlagCNOT
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A serially prepared coherent fanout with exact work-bit cleanup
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


/-- The ordered CNOT list targeting the indicated control bits.
Each target uses a separate round, so no parallel use of the
original flag is assumed. -/
def copyWord (m D : ℕ) (js : List (Fin W₀)) : Circuit (ParallelData W₀ m D) :=
  js.map (fun j => Step.gate (copyGate m D j))

/-- Each work-bit initialization or erasure requires one physical
gate and no oracle access. -/
theorem copy_cost (m D : ℕ) (js : List (Fin W₀)) :
    IsUnitaryCircuit (copyWord m D js) ∧
      GateCount (copyWord m D js) = js.length ∧ QueryCount (copyWord m D js) = 0 := by
  induction js with
  | nil => simp [copyWord]
  | cons j js ih =>
    have he : copyWord m D (j::js) = Step.gate (copyGate m D j) :: copyWord m D js := rfl
    simp [he,copy_unitary,ih.1,ih.2.1,ih.2.2]

/-- Extending an initially empty mask along a duplicate-free list
of targets produces the corresponding coherent flag state. -/
theorem fill_controls {js : List (Fin W₀)} (hj : js.Nodup)
    (v : QState (PhaseData m D)) :
    Run 1 (copyWord m D js.reverse) (encodeFlag ∅ v) = encodeFlag js.toFinset v := by
  induction js with
  | nil => simp [copyWord]
  | cons j js ih =>
    obtain ⟨ha,hb⟩ := List.nodup_cons.mp hj
    have he : copyWord m D (j::js).reverse =
        copyWord m D js.reverse ++ [Step.gate (copyGate m D j)] := by
      simp [copyWord]
    rw [he,run_append,ih hb,run_gate,run_nil,List.toFinset_cons]
    exact copy_flag (by simpa using ha) v

/-- Running the CNOTs in the opposite order returns every work bit
to zero without disturbing the amplitudes of the data register. -/
theorem clear_controls {js : List (Fin W₀)} (hj : js.Nodup)
    (v : QState (PhaseData m D)) :
    Run 1 (copyWord m D js) (encodeFlag js.toFinset v) =
      encodeFlag (∅ : Finset (Fin W₀)) v := by
  induction js with
  | nil => simp [copyWord]
  | cons j js ih =>
    obtain ⟨ha,hb⟩ := List.nodup_cons.mp hj
    have he : copyWord m D (j::js) = Step.gate (copyGate m D j) :: copyWord m D js := rfl
    rw [he,run_gate,List.toFinset_cons,uncopy_flag (by simpa using ha)]
    exact ih hb

/-- Canonical traversal of all work controls. -/
def copyIndices (w : ℕ) := (Finset.univ : Finset (Fin w)).toList

/-- Traversal prepares the full coherent flag mask in w rounds. -/
theorem copy_all (w : ℕ) (v : QState (PhaseData m D)) :
    Run 1 (copyWord m D (copyIndices w).reverse) (encodeFlag ∅ v) =
      encodeFlag Finset.univ v := by
  simpa [copyIndices] using fill_controls (js := copyIndices w) (Finset.nodup_toList _) v

/-- Traversal in reverse erases the full mask in w rounds. -/
theorem clear_all (w : ℕ) (v : QState (PhaseData m D)) :
    Run 1 (copyWord m D (copyIndices w)) (encodeFlag Finset.univ v) =
      encodeFlag (∅ : Finset (Fin w)) v := by
  simpa [copyIndices] using clear_controls (js := copyIndices w) (Finset.nodup_toList _) v

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
