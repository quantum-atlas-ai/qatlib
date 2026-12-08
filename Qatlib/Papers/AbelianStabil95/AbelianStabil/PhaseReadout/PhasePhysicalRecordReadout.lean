/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout.PhaseFreshMeasuredDecoder
public import Mathlib.Logic.Equiv.Fin.Basic

@[expose] public section

/-!
# Physical postprocessing on the source trial record

[Kitaev1995], Theorem 1. The measured trials are stored in a fixed
register order. The clean decoder word prepares its two constants in
its workspace and directly produces the canonical rational answer bits.
-/

set_option autoImplicit false
set_option warningAsError true

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit

namespace Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout

/-- The position of a trial outcome in the compact source record. -/
def phaseTrialRecordAddress (l s : ℕ) (j : Fin l) (k : Fin (s+s)) : Fin (l*(s+s)) :=
  finProdFinEquiv (j, k)

/-- The measured classical record in that physical register layout. -/
def phaseTrialRecordReg {l s : ℕ} (ω : MultiscalePhaseRecord l s) : Reg (l*(s+s)) :=
  fun i => let j := finProdFinEquiv.symm i; ω j.1 j.2

/-- Reading the designated wire returns the corresponding trial bit. -/
theorem phase_trial_record_reg_read {l s : ℕ} (ω : MultiscalePhaseRecord l s)
    (j : Fin l) (k : Fin (s+s)) :
    phaseTrialRecordReg ω (phaseTrialRecordAddress l s j k) = ω j k := by
  simp [phaseTrialRecordReg, phaseTrialRecordAddress]

/-- Two constant wires prepared as part of the reversible
postprocessing word. -/
def phaseFreshRecordConstants (N : ℕ) : PhaseFreshBlock N (fun m => Fin m × Fin m) :=
  let p := (PhaseFreshProgram.empty N).push (.const false)
  let q := p.push (.const true)
  ⟨N+2, q, ((Fin.last N).castSucc, Fin.last (N+1))⟩

/-- The constant preparation appends precisely zero and one. -/
theorem phase_fresh_record_constants_spec {N : ℕ} (x : Reg N) :
    let p := phaseFreshRecordConstants N
    p.size = N+2 ∧ p.program.run x p.outputs.1 = false ∧ p.program.run x p.outputs.2 = true := by
  simp [phaseFreshRecordConstants, PhaseFreshProgram.run, PhaseFreshGate.eval]

/-- The actual addressed program from the ordered raw record to the
rational answer. Constants are prepared inside the word. -/
def phaseFreshSourcePostprocessor (n s : ℕ) :
    PhaseFreshBlock (((2*n-2)+1)*(s+s)) PhaseScanAddresses :=
  let l := (2*n-2)+1
  let p := phaseFreshRecordConstants (l*(s+s))
  let q := phaseFreshMeasuredDecoder n s
    (fun j k => p.lift (phaseTrialRecordAddress l s j (Fin.castAdd s k)))
    (fun j k => p.lift (phaseTrialRecordAddress l s j (Fin.natAdd s k))) p.outputs.1 p.outputs.2
  ⟨q.size, p.program.then q.program, q.outputs⟩

/-- Reading the actual source result takes no further Boolean work. -/
def phaseSourcePhysicalResult (n s : ℕ) (ω : MultiscalePhaseRecord ((2*n-2)+1) s) : Option ℚ :=
  let p := phaseFreshSourcePostprocessor n s
  (phaseReadScan (p.program.run (phaseTrialRecordReg ω)) p.outputs 0).read

set_option maxHeartbeats 650000 in
/-- The source register program produces exactly the fixed integer
decoder's result and charges the two constant wires. -/
theorem phase_fresh_source_postprocessor_spec (n s : ℕ)
    (ω : MultiscalePhaseRecord ((2*n-2)+1) s) (hn : 0 < n) (hs : 0 < s) :
    let p := phaseFreshSourcePostprocessor n s
    let l := (2*n-2)+1
    let R := phaseIntegerPermutationResult n s ω
    p.size ≤ l*(s+s)+2+853*s*l+12*(2*n-2)+phaseFixedDecoderWorkBound n ∧
      phaseReadScan (p.program.run (phaseTrialRecordReg ω)) p.outputs R.gates = R := by
  let l := (2*n-2)+1
  let N := l*(s+s)
  let p := phaseFreshRecordConstants N
  let x := phaseTrialRecordReg ω
  let u := p.program.run x
  let cs := fun j k => p.lift (phaseTrialRecordAddress l s j (Fin.castAdd s k))
  let ss := fun j k => p.lift (phaseTrialRecordAddress l s j (Fin.natAdd s k))
  let q := phaseFreshMeasuredDecoder n s cs ss p.outputs.1 p.outputs.2
  let R := phaseIntegerPermutationResult n s ω
  obtain ⟨hp, hZ, hO⟩ := phase_fresh_record_constants_spec x
  have hc (j : Fin l) (k : Fin s) : u (cs j k) = ω j (Fin.castAdd s k) :=
    (phase_fresh_block_lift_value p x _).trans (phase_trial_record_reg_read ω j _)
  have hS (j : Fin l) (k : Fin s) : u (ss j k) = ω j (Fin.natAdd s k) :=
    (phase_fresh_block_lift_value p x _).trans (phase_trial_record_reg_read ω j _)
  obtain ⟨hw, h⟩ := phase_fresh_measured_decoder_spec n s cs ss p.outputs.1 p.outputs.2 u ω hn hs hZ hO hc hS
  constructor
  · change q.size ≤ N+2+853*s*l+12*(2*n-2)+phaseFixedDecoderWorkBound n
    change q.size ≤ p.size+853*s*l+12*(2*n-2)+phaseFixedDecoderWorkBound n at hw
    change p.size = N+2 at hp
    omega
  · change phaseReadScan ((p.program.then q.program).run x) q.outputs R.gates = R
    rw [phase_fresh_then_run]
    exact h

/-- The addressed result agrees with the proved rational answer
for every source record, including records outside the successful event. -/
theorem phase_source_physical_result_eq (n s : ℕ)
    (ω : MultiscalePhaseRecord ((2*n-2)+1) s) (hn : 0 < n) (hs : 0 < s) :
    phaseSourcePhysicalResult n s ω = (phaseIntegerPermutationResult n s ω).read := by
  have h := congrArg PhaseScan.read (phase_fresh_source_postprocessor_spec n s ω hn hs).2
  exact h

/-- The actual Q word corresponding to the compact input record and
the clean output bank. -/
noncomputable def phaseSourcePostprocessorCircuit (n s : ℕ) :
    let p := phaseFreshSourcePostprocessor n s
    Circuit (Reg (p.size+p.outputs.bank.length)) :=
  let p := phaseFreshSourcePostprocessor n s
  phaseFreshCircuit p.program p.outputs.bank.get

/-- The physical word uses only ordinary Q gates, including the
constant assignments and the answer copy. -/
theorem phase_source_postprocessor_resources (n s : ℕ)
    (ω : MultiscalePhaseRecord ((2*n-2)+1) s) (hn : 0 < n) (hs : 0 < s) :
    let p := phaseFreshSourcePostprocessor n s
    let c := phaseSourcePostprocessorCircuit n s
    let l := (2*n-2)+1
    IsUnitaryCircuit c ∧ QueryCount c = 0 ∧
      p.size+p.outputs.bank.length ≤ l*(s+s)+2+853*s*l+12*(2*n-2)+phaseFixedDecoderWorkBound n+
        1+2*phaseRationalWordWidth n ∧
      GateCount c ≤ 5118*s*l+72*(2*n-2)+6*phaseFixedDecoderWorkBound n+13+2*phaseRationalWordWidth n := by
  let p := phaseFreshSourcePostprocessor n s
  let l := (2*n-2)+1
  let N := l*(s+s)
  let R := phaseIntegerPermutationResult n s ω
  obtain ⟨hw, hv⟩ := phase_fresh_source_postprocessor_spec n s ω hn hs
  have hbytes : phaseReadWires (p.program.run (phaseTrialRecordReg ω)) p.outputs.bank = phaseScanBits R :=
    (phase_read_scan_bank _ _ R.gates).trans (congrArg phaseScanBits hv)
  have hlen : p.outputs.bank.length = 1+2*phaseRationalWordWidth n := by
    have h := congrArg List.length hbytes
    change (p.outputs.bank.map (p.program.run (phaseTrialRecordReg ω))).length = _ at h
    rw [List.length_map, show (phaseScanBits R).length = 1+2*phaseRationalWordWidth n from
      phase_fixed_decoder_result_width n (phaseIntegerGridBits n s ω)] at h
    exact h
  obtain ⟨hu, hq, hg⟩ := phase_fresh_circuit_resources p.program p.outputs.bank.get
  refine ⟨hu, hq, ?_, ?_⟩
  · change p.size+p.outputs.bank.length ≤ N+2+853*s*l+12*(2*n-2)+phaseFixedDecoderWorkBound n+
      1+2*phaseRationalWordWidth n
    change p.size ≤ N+2+853*s*l+12*(2*n-2)+phaseFixedDecoderWorkBound n at hw
    omega
  · calc
      GateCount (phaseSourcePostprocessorCircuit n s) ≤ 6*(p.size-N)+p.outputs.bank.length := hg
      _ ≤ 6*(2+853*s*l+12*(2*n-2)+phaseFixedDecoderWorkBound n)+(1+2*phaseRationalWordWidth n) := by
        change p.size ≤ N+2+853*s*l+12*(2*n-2)+phaseFixedDecoderWorkBound n at hw
        omega
      _ = 5118*s*l+72*(2*n-2)+6*phaseFixedDecoderWorkBound n+13+2*phaseRationalWordWidth n := by ring

/-- For each observed record, the actual circuit sends the record with
zero workspace to a computational basis state with the stated answer
in its output bank, while restoring every input and workspace wire. -/
theorem phase_source_postprocessor_on_ket (n s : ℕ)
    (ω : MultiscalePhaseRecord ((2*n-2)+1) s) (hn : 0 < n) (hs : 0 < s) :
    let p := phaseFreshSourcePostprocessor n s
    let d := p.outputs.bank.length
    let N := ((2*n-2)+1)*(s+s)
    let v : Reg (p.size+d) :=
      fun i => if h : i.val < N then phaseTrialRecordReg ω ⟨i.val, h⟩ else false
    ∃ y : Reg (p.size+d),
      Run (1 : Matrix (Reg (p.size+d)) (Reg (p.size+d)) ℂ)
        (phaseSourcePostprocessorCircuit n s) (Ket v) = Ket y ∧
      (∀ i, i.val < p.size → y i = v i) ∧
      (List.ofFn fun j : Fin d => y (Fin.natAdd p.size j)) =
        phaseScanBits (phaseIntegerPermutationResult n s ω) := by
  let p := phaseFreshSourcePostprocessor n s
  let d := p.outputs.bank.length
  let N := ((2*n-2)+1)*(s+s)
  let v : Reg (p.size+d) :=
    fun i => if h : i.val < N then phaseTrialRecordReg ω ⟨i.val, h⟩ else false
  have hwork (i : Fin (p.size+d)) (hi : N ≤ i.val) (_ : i.val < p.size) : v i = false := dite_eq_right (by omega)
  have hresult (j : Fin d) : v (Fin.natAdd p.size j) = false := by
    have hN : N ≤ p.size := p.program.bound
    exact dite_eq_right (show ¬p.size+j.val < N by omega)
  let x₀ : Reg N := fun i => v (i.castLE (p.program.bound.trans (Nat.le_add_right p.size d)))
  have hx : x₀ = phaseTrialRecordReg ω := by
    funext i
    exact dite_eq_left i.isLt
  obtain ⟨hrun, hkeep, hout⟩ := phase_fresh_circuit_on_ket p.program p.outputs.bank.get v hwork
  have hread := (phase_fresh_source_postprocessor_spec n s ω hn hs).2
  refine ⟨_, hrun, hkeep, ?_⟩
  calc
    _ = List.ofFn (fun j : Fin d => p.program.run x₀ (p.outputs.bank.get j)) := by
      apply congrArg List.ofFn
      funext j
      rw [hout j, hresult j, Bool.false_xor]
    _ = phaseReadWires (p.program.run x₀) p.outputs.bank :=
      List.ofFn_getElem_eq_map p.outputs.bank (p.program.run x₀)
    _ = phaseScanBits (phaseIntegerPermutationResult n s ω) := by
      rw [hx]
      exact (phase_read_scan_bank _ _ _).trans (congrArg phaseScanBits hread)

end Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout
