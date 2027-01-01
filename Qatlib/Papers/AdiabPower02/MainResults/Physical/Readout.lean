/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabPower02.MainResults.Physical.AnswerBits
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# From physical basis calls to the stored query transcript

How Powerful is Adiabatic Quantum Computation?, arXiv:quant-ph/0206003v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabPower02.MainResults.Physical

open Qatlib.Papers.AdiabPower02.MainResults
open Qatlib.Foundations.PureStateMath
open Qatlib.Papers.QAlgorithms97.MainResults.OracleInterfaces
variable {n m : ℕ}

namespace Queries

/-- Prepare a clean pair for every scheduled query. -/
def prepared (n m : ℕ) : List (Reg n × Reg (m.log2 + 1)) :=
  (schedule n).map fun I => (address I, fun _ => false)

/-- All the returned basis labels, with one output for each call. -/
def replies (p : Fin m → Finset (Fin n) → Bool) : List (Reg n × Reg (m.log2 + 1)) :=
  (prepared n m).map (outputXor (bits p))

/-- The list of output states is exactly the response to one oracle gate on each prepared ket. -/
theorem basis_calls (p : Fin m → Finset (Fin n) → Bool) :
    (prepared n m).map (fun q => ApplyGate (outputOracle (bits p)) (Ket q)) =
      (replies p).map Ket := by
  unfold replies
  rw [List.map_map]
  apply List.map_congr_left
  intro q _
  exact applyGate_permMatrix_ket (outputXor_involutive _) q

/-- Decode measured pairs using no access to the constraints. -/
def decode {w : ℕ} (q : Reg n × Reg w) : Finset (Fin n) × ℤ :=
  (ones q.1, Nat.ofBits q.2)

/-- Decoded reversible calls give exactly the table used by the classical procedure. -/
theorem table_eq (p : Fin m → Finset (Fin n) → Bool) :
    (replies p).map decode = ask (violations p) (schedule n) := by
  simp only [replies, prepared, ask, List.map_map]
  refine List.map_congr_left fun I _ => ?_
  change decode (outputXor (bits p) (address I, fun _ => false)) = (I, violations p I)
  have hx : outputXor (bits p) (address I, fun _ => false) =
      (address I, bits p (address I)) := by simp [outputXor]
  rw [hx]
  simp only [decode, read_bits, support_address]

/-- Exactly one input ket per address, followed by the complete oracle-free decoder. -/
theorem query_bound (p : Fin m → Finset (Fin n) → Bool) (A : Fin m → Finset (Fin n))
    (ha : ∀ j, (A j).card ≤ 3) (hp : ∀ j I, p j I = p j (I ∩ A j)) :
    let t := (replies p).map decode
    (prepared n m).length = 1 + n + n.choose 2 + n.choose 3 ∧
    (∀ I, (t.map Prod.fst).count I = if I.card ≤ 3 then 1 else 0) ∧
    (∀ I, recover t I = violations p I) ∧
    (accepts t = true ↔ ∃ I, ∀ j, p j I = true) := by
  rw [table_eq]
  exact ⟨by simp [prepared, schedule, card_lowWeightAssignments], once _,
    (instances p A ha hp).2⟩

end Queries

end Qatlib.Papers.AdiabPower02.MainResults.Physical
