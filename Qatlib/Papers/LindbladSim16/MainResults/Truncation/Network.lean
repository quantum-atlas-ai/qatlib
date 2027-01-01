/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Truncation.Resources
public import Qatlib.Papers.LindbladSim16.MainResults.Truncation.Layers

@[expose] public section

/-!
# Physical low-weight simulation with all selection layers exposed

Each compressed call contains a purifier preparation, conditional row
preparations, coefficient phases and h addressed multiplexors. The
number of such layers is distinct from the elementary synthesis cost of
addressing the supplied data.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Truncation

open Matrix hiding gram
open Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder
open Qatlib.Concepts.LindbladFlow.GkslSemigroup
open Qatlib.Concepts.LindbladFlow.GkslSemigroup.LindbladSemigroupCore
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.SchattenDiamond.DiamondNorm
open Qatlib.Concepts.ReferenceError.RefTraceError

open Qatlib.Papers.LindbladSim16.MainResults.Euler
open Qatlib.Papers.RepeatedLind23.MainResults.Signal (Terms)
open Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Concepts.Execution.WorkspaceCP

variable {D m q : ℕ}

open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.BlockEncoding.StateBlockEncoding

open Qatlib.Papers.LindbladSim16.MainResults.Decomposition

variable {A B J : Type}

open Qatlib.Papers.LindbladSim16.MainResults.Circuit

variable {n h : ℕ}

variable [Fintype J] [DecidableEq J] [Fintype A] [DecidableEq A]
  (R : Rows D J A) (z : J × A)

/-- The list of system lookups, with the controls still coherent. -/
def layers (n h : ℕ) :=
  List.ofFn fun i : Fin h => select (fun j : Small z.1 n h => slot R z j i)

theorem layers_length (n h : ℕ) : (layers R z n h).length = h := List.length_ofFn

theorem layers_legal {U} (hU : U ∈ layers R z n h) : U ∈ Matrix.unitaryGroup _ ℂ := by
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hU
  exact select_unitary _ (fun j => slot_unitary _ _ j i)

/-- A single forward compressed row circuit, factored into the actual
coherent lookups and the surrounding data-dependent gates. -/
def network (n h : ℕ) : Gate (Small z.1 n h × Small z n h) D :=
  let e := (Equiv.prodAssoc (Small z.1 n h) (Small z n h) (Fin D)).symm
  let C := compressed R z n h
  let B := loadRow R z (n := n) (h := h)
  let P := phaseRow R z (n := n) (h := h)
  Matrix.reindex e e
    (select (fun j => (B j)ᴴ) * (select P * (layers R z n h).prod) * select B *
      (nonnegativePrepare C.mu (vacant z.1 n h) ⊗ₖ
        (1 : Matrix (Small z n h × Fin D) (Small z n h × Fin D) ℂ)))

theorem network_eq (hz : R.gate z.1 z.2 = 1) (n h : ℕ) :
    network R z n h = (compressed R z n h).circuit (vacant z.1 n h) (vacant z n h) := by
  rw [Rows.circuit,controlled_slots R z hz]
  rfl

set_option synthInstance.maxSize 4096

/-- Channel accuracy, explicit initialized workspace, number of
compressed calls and total addressed unitary layers of those calls. -/
theorem physical (L : Lists D m q) {T ε : ℝ} (hT : 0 ≤ T) (he : 0 < ε) :
    let k := segments L.scale T
    let a := allowance k ε
    let n := iterations a
    let h := slots a
    let R := L.rows (interval T k n)
    let z := bypass m q
    Executes (Space m q n h) (network R z n h) (simulate L hT ε) k (3*k) ∧
    3*k*(layers R z n h).length = 3*k*h ∧
    Nonempty (Space m q n h ↪ Fin (2^(bits m q n h))) ∧
    finiteDiamondNorm ((simulate L hT ε).map - L.spec.flow T hT) ≤ ENNReal.ofReal ε := by
  intro k a n h F b
  have hu : F.gate b.1 b.2 = 1 := rfl
  rw [network_eq F b hu,layers_length]
  have hs := simulate_cost L hT he
  exact ⟨hs.1,rfl,hs.2⟩

end Qatlib.Papers.LindbladSim16.MainResults.Truncation
