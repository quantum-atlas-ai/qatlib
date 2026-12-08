/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache License 2.0 as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabEquiv04.MainResults.GeometryAdjacentRouting
public import Qatlib.Papers.AdiabEquiv04.MainResults.GeometryPadding

@[expose] public section

/-!
# Scheduling neighboring pulses in the source's Figure 3

In [AharonovEtAl2007Adiabatic], Section 4.1, a round has the
top one-qubit slot, the ordered downward slots on adjacent rows,
and the return identities. One such round holds one routed pulse.
-/

set_option autoImplicit false
noncomputable section

open Matrix
open Qatlib.Papers.AdiabEquiv04.MainResults.Model

namespace Qatlib.Papers.AdiabEquiv04.MainResults.GeometryClock

/-- One pulse is placed in its neighboring downward slot, with all other slots filled by identities. -/
def arrangePulses {n : ℕ} (pulses : List (AdjacentPulse n)) : ArrangedCircuit n pulses.length where
  top _ := 1
  adjacent r i _ :=
    let g := pulses[r.val].gate
    if i = g.j then ⟨g.W, g.unitary⟩ else 1

/-- The empty schedule is a valid arranged circuit of length zero. -/
private def noRounds (n : ℕ) : ArrangedCircuit n 0 where
  top r := Fin.elim0 r
  adjacent r _ _ := Fin.elim0 r

/-- Padding the empty schedule gives one standard identity round for comparison. -/
private def idleRound (n : ℕ) : ArrangedCircuit n 1 :=
  (noRounds n).padRounds 1

/-- The standard identity round acts as identity at every slot. -/
private theorem idle_round_matrix {n : ℕ} (k : Fin (2 * n)) :
    (idleRound n).roundMatrix 0 k = 1 :=
  (noRounds n).padded_round_after 1 0 k (Nat.zero_le _)

/-- Two gate records with the same addresses and payload have the same represented gate. -/
private theorem gate_record_eq {n : ℕ} {a b : TwoQubitGate n}
    (hi : a.i = b.i) (hj : a.j = b.j) (hW : a.W = b.W) : a = b := by
  cases a
  cases b
  simp_all

/-- Absolute step indices evaluate exactly at their declared round and within-round slot. -/
theorem arranged_gate_at_round {n R : ℕ} (C : ArrangedCircuit n R) (r : Fin R) (k : Fin (2 * n)) :
    C.gateMatrixAt (2 * n * r.val + k.val) = C.roundMatrix r k := by
  have hp : 0 < 2 * n := by have := k.isLt; omega
  have hlt : 2 * n * r.val + k.val < clockLength n R := by
    apply (Nat.add_lt_add_left k.isLt _).trans_le
    rw [← Nat.mul_succ]
    exact Nat.mul_le_mul_left _ (by omega : r.val + 1 ≤ R)
  have hd : (2 * n * r.val + k.val) / (2 * n) = r.val := by
    rw [Nat.add_comm, Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt k.isLt, Nat.zero_add]
  have hm : (2 * n * r.val + k.val) % (2 * n) = k.val := by
    rw [Nat.mul_comm (2 * n) r.val, Nat.mul_add_mod', Nat.mod_eq_of_lt k.isLt]
  rw [ArrangedCircuit.gateMatrixAt, dite_eq_left hlt]
  let r' : Fin R := ⟨(2 * n * r.val + k.val) / (2 * n), by rw [hd]; exact r.isLt⟩
  let k' : Fin (2 * n) := ⟨(2 * n * r.val + k.val) % (2 * n), Nat.mod_lt _ hp⟩
  change C.roundMatrix r' k' = C.roundMatrix r k
  rw [show r' = r from Fin.ext hd, show k' = k from Fin.ext hm]

/-- The reconstructed round has exactly its given pulse at the addressed slot. -/
theorem arranged_pulse_round {n : ℕ} (pulses : List (AdjacentPulse n))
    (r : Fin pulses.length) (k : Fin (2 * n)) :
    (arrangePulses pulses).roundMatrix r k =
      if k.val = pulses[r.val].gate.j.val then gateMatrix pulses[r.val].gate else 1 := by
  let p := pulses[r.val]
  let C := arrangePulses pulses
  have ha := p.adjacent
  have hj : 0 < p.gate.j.val := by omega
  have hn : 0 < n := by have := k.isLt; omega
  change C.roundMatrix r k = if k.val = p.gate.j.val then gateMatrix p.gate else 1
  by_cases hsel : k.val = p.gate.j.val
  · have hk : k = ⟨p.gate.j.val, by have := p.gate.j.isLt; omega⟩ := Fin.ext hsel
    rw [ite_eq_left hsel, hk, C.round_adjacent_matrix r p.gate.j hj]
    apply congrArg gateMatrix
    apply gate_record_eq
    · apply Fin.ext
      change p.gate.j.val - 1 = p.gate.i.val
      omega
    · rfl
    · change (if p.gate.j = p.gate.j then ⟨p.gate.W, p.gate.unitary⟩ else
        (1 : Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ)).val = _
      rw [ite_eq_left rfl]
  · rw [ite_eq_right hsel]
    by_cases ht : k.val = 0
    · have hk : k = ⟨0, by omega⟩ := Fin.ext ht
      rw [← idle_round_matrix k, hk, C.round_top_matrix hn r, (idleRound n).round_top_matrix hn 0]
      rfl
    · by_cases hd : k.val < n
      · let i : Fin n := ⟨k.val, hd⟩
        have hi : 0 < i.val := Nat.pos_of_ne_zero ht
        have hk : k = ⟨i.val, by have := i.isLt; omega⟩ := Fin.ext rfl
        rw [← idle_round_matrix k, hk, C.round_adjacent_matrix r i hi,
          (idleRound n).round_adjacent_matrix 0 i hi]
        apply congrArg gateMatrix
        apply gate_record_eq
        · rfl
        · rfl
        · have he : i ≠ p.gate.j := fun eq => hsel (congrArg Fin.val eq)
          change (if i = p.gate.j then ⟨p.gate.W, p.gate.unitary⟩ else
            (1 : Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ)).val = _
          rw [ite_eq_right he]
          rfl
      · exact C.round_up_identity r k (Nat.le_of_not_gt hd)

end Qatlib.Papers.AdiabEquiv04.MainResults.GeometryClock
