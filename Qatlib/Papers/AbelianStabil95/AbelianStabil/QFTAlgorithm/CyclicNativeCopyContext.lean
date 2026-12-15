/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AbelianStabil95.AbelianStabil.QFTAlgorithm.CyclicNativeLabelY
public import Qatlib.Concepts.Linear.Access.MatrixAccess.RitzPipeline.WireContext

@[expose] public section

/-!
# Placing the cyclic record decoder on a shared register

[Kitaev1995], Section 5, Equation (23). The native record decoder
is routed by mapping each X, CNOT and Toffoli address into the
shared physical register. All wires outside those addresses,
including the Fourier data and modular-shift work, are preserved.
-/

set_option autoImplicit false
set_option warningAsError true

noncomputable section

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.MatrixAccess.RitzPipeline
open Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout
open scoped BigOperators

namespace Qatlib.Papers.AbelianStabil95.AbelianStabil.QFTAlgorithm

/-- A wire injection preserves the three native source gate types. -/
def cyclicPhaseGateMap {m N : ℕ} (e : Fin m ↪ Fin N) :
    PhaseClassicalGate m → PhaseClassicalGate N
  | .inl t => .inl (e t)
  | .inr (.tau a t h) => .inr (.tau (e a) (e t) (fun he => h (e.injective he)))
  | .inr (.andTau a b t hab hat hbt) => .inr (.andTau (e a) (e b) (e t)
      (fun he => hab (e.injective he)) (fun he => hat (e.injective he)) (fun he => hbt (e.injective he)))

/-- Applying a mapped native source instruction commutes exactly
with the fixed-context bit-register embedding. -/
private theorem cyclic_phase_gate_step {m N : ℕ} (e : Fin m ↪ Fin N)
    (s : Reg N) (x : Reg m) (g : PhaseClassicalGate m) :
    phaseClassicalStep (cyclicPhaseGateMap e g) (wireContextExtend e s x) =
      wireContextExtend e s (phaseClassicalStep g x) := by
  have ht : phaseClassicalTarget (cyclicPhaseGateMap e g) = e (phaseClassicalTarget g) := by
    rcases g with t | g
    · rfl
    · cases g <;> rfl
  have hi := (wire_context_extend m N e s).1 x
  have hv : phaseClassicalValue (cyclicPhaseGateMap e g) (wireContextExtend e s x) =
      phaseClassicalValue g x := by
    rcases g with t | g
    · rfl
    · cases g <;> simp only [cyclicPhaseGateMap,phaseClassicalValue,hi]
  unfold phaseClassicalStep
  rw [ht,hv,hi,wire_context_update]

/-- The mapped whole classical word preserves the external
context and executes exactly the original addressed word. -/
theorem cyclic_phase_classical_context {m N : ℕ} (e : Fin m ↪ Fin N) (s : Reg N)
    (gs : List (PhaseClassicalGate m)) (x : Reg m) :
    Run 1 (phaseClassicalCircuit (gs.map (cyclicPhaseGateMap e))) (Ket (wireContextExtend e s x)) =
      Ket (wireContextExtend e s (phaseRunClassical gs x)) := by
  rw [phase_classical_circuit_on_ket]
  congr 1
  induction gs generalizing x with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.map_cons,phaseRunClassical,cyclic_phase_gate_step,ih]

/-- The actual sequence of X, CNOT and Toffoli instructions used for Y. -/
def cyclicRecordLabelYWord (q n s : ℕ) (hn : 0 < n) (hs : 0 < s) :
    List (PhaseClassicalGate ((cyclicFreshRecordLabel q n s).size+n)) :=
  let p := cyclicFreshRecordLabel q n s
  let outs := fun j : Fin n => p.outputs.get (j.castLE (cyclic_label_y_le hn hs))
  phaseCleanWord (p.program.address (Nat.le_add_right p.size n)) (phaseFreshLayout outs)

/-- The same source-width word mapped to a disjoint subset of a larger physical register. -/
def cyclicNativeLabelCopy {N : ℕ} (q n s : ℕ) (hn : 0 < n) (hs : 0 < s)
    (e : Fin ((cyclicFreshRecordLabel q n s).size+n) ↪ Fin N) : Circuit (Reg N) :=
  phaseClassicalCircuit ((cyclicRecordLabelYWord q n s hn hs).map (cyclicPhaseGateMap e))

/-- Routing the label word costs no queries or additional gates. -/
theorem cyclic_native_label_copy_resources {N : ℕ} (q n s : ℕ) (hn : 0 < n) (hs : 0 < s)
    (e : Fin ((cyclicFreshRecordLabel q n s).size+n) ↪ Fin N) :
    let c := cyclicNativeLabelCopy q n s hn hs e
    IsUnitaryCircuit c ∧ QueryCount c = 0 ∧ GateCount c ≤ 6*cyclicRecordLabelWork q n s+n := by
  let w := cyclicRecordLabelYWord q n s hn hs
  obtain ⟨hu,hg,hq⟩ := phase_classical_circuit_resources (w.map (cyclicPhaseGateMap e))
  have hc : cyclicRecordLabelYCircuit q n s hn hs = phaseClassicalCircuit w := rfl
  have hlen := (cyclic_record_label_y_resources q n s hn hs).2.2
  rw [hc, (phase_classical_circuit_resources w).2.1] at hlen
  exact ⟨hu,hq,hg.trans_le (by simpa only [List.length_map] using hlen)⟩

/-- On arbitrary surrounding bits, the actual placed C word writes
the source label into the designated clean Y addresses. -/
theorem cyclic_native_label_copy_on_ket {q N : ℕ} [NeZero q] (n s : ℕ)
    (hn : 0 < n) (hs : 0 < s) (hq : q ≤ 2^n)
    (e : Fin ((cyclicFreshRecordLabel q n s).size+n) ↪ Fin N) (context : Reg N)
    (ω : MultiscalePhaseRecord ((2*n-2)+1) s)
    (v : Reg ((cyclicFreshRecordLabel q n s).size+n)) :
    let p := cyclicFreshRecordLabel q n s
    let L := ((2*n-2)+1)*(s+s)
    (∀ i, L ≤ i.val → i.val < p.size → v i = false) →
    (∀ j : Fin L, v (j.castLE (p.program.bound.trans (Nat.le_add_right p.size n))) =
      phaseTrialRecordReg ω j) →
    (∀ j : Fin n, v (Fin.natAdd p.size j) = false) →
    ∃ y, Run 1 (cyclicNativeLabelCopy q n s hn hs e) (Ket (wireContextExtend e context v)) =
        Ket (wireContextExtend e context y) ∧
      (∀ i, i.val < p.size → y i = v i) ∧
      ∀ j : Fin n, y (Fin.natAdd p.size j) = cyclicResidueBits n (cyclicLabelWithDefault q n s ω) j := by
  let p := cyclicFreshRecordLabel q n s
  let L := ((2*n-2)+1)*(s+s)
  change (∀ i, L ≤ i.val → i.val < p.size → v i = false) →
    (∀ j : Fin L, v (j.castLE (p.program.bound.trans (Nat.le_add_right p.size n))) =
      phaseTrialRecordReg ω j) →
    (∀ j : Fin n, v (Fin.natAdd p.size j) = false) → _
  intro hw hr hy
  obtain ⟨y,hY,hyOld,hyNew⟩ := cyclic_record_label_y_on_ket n s hn hs hq ω v hw hr hy
  let gs := cyclicRecordLabelYWord q n s hn hs
  change Run 1 (phaseClassicalCircuit gs) (Ket v) = Ket y at hY
  rw [phase_classical_circuit_on_ket] at hY
  have he : phaseRunClassical gs v = y := by
    by_contra hn'
    have h := congrFun hY y
    simp [Qatlib.Foundations.PureStateMath.Ket, Ne.symm hn'] at h
  refine ⟨y,?_,hyOld,hyNew⟩
  change Run 1 (phaseClassicalCircuit (gs.map (cyclicPhaseGateMap e))) (Ket (wireContextExtend e context v)) = _
  rw [cyclic_phase_classical_context,he]

end Qatlib.Papers.AbelianStabil95.AbelianStabil.QFTAlgorithm
