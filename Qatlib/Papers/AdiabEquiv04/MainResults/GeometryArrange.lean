/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache License 2.0 as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabEquiv04.MainResults.GeometryScheduleRound
public import Qatlib.Papers.AdiabEquiv04.MainResults.GeometryHistoryInput

@[expose] public section

/-!
# The circuit arranged in the source's Figure 3

[AharonovEtAl2007Adiabatic], Section 4.1, inserts SWAPs and
identities to realize the ordered circuit on neighboring rows.
The resulting source-layout circuit has exactly the original
register action and a polynomial number of arranged gates.
-/

set_option autoImplicit false
noncomputable section

open Matrix
open Qatlib.Papers.AdiabEquiv04.MainResults.Model

namespace Qatlib.Papers.AdiabEquiv04.MainResults.GeometryClock

/-- Within a round the prefix changes precisely once, at the routed pulse's slot. -/
private theorem pulse_round_prefix {n : ℕ} (ps : List (AdjacentPulse n)) (r : Fin ps.length)
    (k : ℕ) (hk : k ≤ 2 * n) :
    let C := arrangePulses ps
    let start := 2 * n * r.val
    let g := ps[r.val].gate
    C.prefixMatrix (start + k) =
      if g.j.val < k then gateMatrix g * C.prefixMatrix start else C.prefixMatrix start := by
  intro C start g
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep : C.gateMatrixAt (start + k) = if k = g.j.val then gateMatrix g else 1 := by
      exact (arranged_gate_at_round C r ⟨k, by omega⟩).trans (arranged_pulse_round ps r ⟨k, by omega⟩)
    rw [show start + (k + 1) = (start + k) + 1 by omega,
      ArrangedCircuit.prefixMatrix, hstep, ih (by omega)]
    by_cases he : k = g.j.val
    · rw [ite_eq_left he, ite_eq_right (by omega : ¬ g.j.val < k), ite_eq_left (by omega : g.j.val < k + 1)]
    · have hz : (g.j.val < k + 1) ↔ g.j.val < k := by omega
      rw [ite_eq_right he, Matrix.one_mul]
      by_cases hp : g.j.val < k
      · rw [ite_eq_left hp, ite_eq_left (hz.mpr hp)]
      · rw [ite_eq_right hp, ite_eq_right (fun hh => hp (hz.mp hh))]

/-- The arranged prefix at a round boundary equals the product of the corresponding pulses. -/
theorem arranged_prefix_product {n : ℕ} (ps : List (AdjacentPulse n)) (r : ℕ)
    (hr : r ≤ ps.length) :
    (arrangePulses ps).prefixMatrix (2 * n * r) = pulseProduct (ps.take r) := by
  induction r with
  | zero => simp [ArrangedCircuit.prefixMatrix, pulseProduct]
  | succ r ih =>
    have hlt : r < ps.length := Nat.lt_of_succ_le hr
    have hslot : ps[r].gate.j.val < 2 * n := by
      have hh := ps[r].gate.j.isLt
      omega
    rw [Nat.mul_succ, pulse_round_prefix ps ⟨r, hlt⟩ (2 * n) le_rfl]
    simp only [hslot, ite_true]
    rw [ih (by omega), List.take_succ_eq_append_getElem hlt, pulse_product_append]
    simp [pulseProduct]

/-- Arrange a finite gate list with one complete Figure 3 round per neighboring pulse. -/
def arrangeGateList {n : ℕ} (gates : List (TwoQubitGate n)) :
    ArrangedCircuit n (routePulses gates).length :=
  arrangePulses (routePulses gates)

/-- An arbitrary finite gate list and its arranged version have the same full logical matrix. -/
theorem arranged_list_matrix {n : ℕ} (gates : List (TwoQubitGate n)) :
    (arrangeGateList gates).prefixMatrix (clockLength n (routePulses gates).length) =
      gates.foldl (fun M g => gateMatrix g * M) 1 := by
  unfold arrangeGateList clockLength
  rw [arranged_prefix_product _ _ le_rfl, List.take_length]
  simpa only [Matrix.mul_one] using route_pulses_fold gates 1

/-- The first L gates of the original sequential circuit, in their original execution order. -/
def sourceGateList {n : ℕ} (gates : GateSeq n) (L : ℕ) : List (TwoQubitGate n) :=
  List.ofFn fun i : Fin L => gates i.val

/-- The actual Figure 3 input obtained from the original gate sequence. -/
def arrangeSource {n : ℕ} (gates : GateSeq n) (L : ℕ) :
    ArrangedCircuit n (routePulses (sourceGateList gates L)).length :=
  arrangeGateList (sourceGateList gates L)

/-- The complete arranged circuit implements the original ordered unitary, on all inputs. -/
theorem arranged_source_matrix {n : ℕ} (gates : GateSeq n) (L : ℕ) :
    (arrangeSource gates L).prefixMatrix (clockLength n (routePulses (sourceGateList gates L)).length) =
      prefixU gates L := by
  unfold arrangeSource
  rw [arranged_list_matrix]
  unfold sourceGateList prefixU
  change (List.ofFn fun i : Fin L => gates i.val).foldl (fun M g => gateMatrix g * M) 1 =
    ((List.finRange L).flatMap (fun i => [i.val])).foldl (fun M i => gateMatrix (gates i) * M) 1
  rw [show (List.ofFn fun i : Fin L => gates i.val) = (List.finRange L).map (fun i => gates i.val) by
    simp [List.finRange, List.map_ofFn, Function.comp_def]]
  simp only [← List.map_eq_flatMap, List.foldl_map]

/-- The original all-zero input produces exactly the original logical output after arrangement. -/
theorem arranged_source_output {n : ℕ} (gates : GateSeq n) (L : ℕ) :
    (arrangeSource gates L).logicalHistory
      (clockLength n (routePulses (sourceGateList gates L)).length) (fun _ => 0) = alpha gates L := by
  unfold ArrangedCircuit.logicalHistory alpha
  rw [arranged_source_matrix]
  rfl

/-- The arranged number of steps is at most four times the original gate count times the squared width. -/
theorem arranged_source_length {n : ℕ} (gates : GateSeq n) (L : ℕ) :
    clockLength n (routePulses (sourceGateList gates L)).length ≤ (2 * n) ^ 2 * L := by
  unfold clockLength
  calc
    _ ≤ 2 * n * (2 * n * (sourceGateList gates L).length) :=
      Nat.mul_le_mul_left _ (route_pulses_count _)
    _ = _ := by simp [sourceGateList, pow_two, Nat.mul_assoc]

end Qatlib.Papers.AdiabEquiv04.MainResults.GeometryClock
