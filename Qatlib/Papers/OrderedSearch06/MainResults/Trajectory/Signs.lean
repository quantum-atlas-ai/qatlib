/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.OrderedSearch06.MainResults.General.Equation
public import Qatlib.Papers.OrderedSearch06.MainResults.Trajectory.Readback
public import Qatlib.Papers.OrderedSearch25.MainResults.ReadoutBasis

@[expose] public section

/-!
# The printed phase oracle and the exact parity labels
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.OrderedSearch06.MainResults.Trajectory

open Qatlib.Papers.OrderedSearch06.SdpForm
open Qatlib.Concepts.OrderedOracle.TiSdpBridge
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QueryWordCore.QueryMachinery
open Qatlib.Concepts.QueryComplexity.DegreeMethod
open Finset

variable {n k : ℕ} {ι : Type*}

open General
open Qatlib.Papers.OrderedSearch06.OracleSymmetry
open Qatlib.Papers.OrderedSearch25.MainResults

/-- Use the representative of the promised threshold in the first half. -/
def firstIndex (j : Fin n) : Fin (2*n) := ⟨j.val,by omega⟩

/-- On that representative the sign convention of equation (6) is the
negative of the library's phase-on-true convention. -/
theorem oracle_sign [NeZero n] (j : Fin n) :
    paperOracle j = -PhaseOracle (ospBit n (firstIndex j)) := by
  rw [paperOracle,PhaseOracle,Matrix.diagonal_neg]
  congr 1
  funext i
  change (paperG n (firstIndex j).val i.val : ℂ) = -_
  rw [paperG_eq_ospBit n (NeZero.pos n)]
  split <;> simp

/-- Compensate the known sign by changing every interleaved unitary.
This identity fixes the global phase at every query prefix. -/
theorem compensate (n k : ℕ) (O : Matrix (Fin (2*n)) (Fin (2*n)) ℂ)
    (U : ℕ → Matrix (Fin (2*n)) (Fin (2*n)) ℂ) (ψ : QState (Fin (2*n))) :
    Run (-O) (tiInvariantQueryWord n k (fun t => -U t)) ψ =
      Run O (tiInvariantQueryWord n k U) ψ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [tiInvariantQueryWord,List.range_succ,List.flatMap_append,
      List.flatMap_cons,List.flatMap_nil,List.append_nil,run_append,run_query,run_gate,run_nil]
    unfold tiInvariantQueryWord at ih
    rw [ih,← applyGate_mul,neg_mul_neg,applyGate_mul]

variable [NeZero n]

/-- Translation carries the two supported basis entries to j and j+n
with no wraparound for the chosen representative. -/
theorem translate (k : ℕ) (j : Fin n) :
    ApplyGate ((tiTranslation n)^j.val) (tiPolynomialReadoutVector n k 0) =
      tiPolynomialReadoutVector n k j := by
  funext i
  let e := (finShiftEquiv (2*n))^j.val
  have he (a : ℕ) (ha : a ≤ n) : (e.symm i).val = a ↔ i.val = j.val+a := by
    let u : Fin (2*n) := ⟨a,by have := NeZero.pos n;omega⟩
    change (e.symm i).val = u.val ↔ _
    rw [← Fin.ext_iff,e.symm_apply_eq,Fin.ext_iff]
    change i.val = (((finShiftEquiv (2*n))^j.val) u).val ↔ _
    rw [ti_shift_pow_val,Nat.mod_eq_of_lt (show u.val+j.val < 2*n by dsimp [u];omega)]
    simp [u,Nat.add_comm]
  rw [ti_translation_pow,ti_apply_permutation]
  change tiPolynomialReadoutVector n k 0 (e.symm i) = _
  simp only [readout_vector_coordinates,Fin.val_zero,zero_add,he 0 (Nat.zero_le _),he n le_rfl,
    Nat.add_zero]

end Qatlib.Papers.OrderedSearch06.MainResults.Trajectory
