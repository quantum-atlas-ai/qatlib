/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AbelianStabil95.AbelianStabil.QFTAlgorithm.CyclicFixedLabelCircuit
public import Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout.PhasePhysicalRecordReadout

@[expose] public section

/-!
# The reversible cyclic label word on source trial records

[Kitaev1995], Section 5, Equation (23). The raw trial record
is decoded to a rational phase in the same workspace in which
the fixed-modulus conversion computes a cyclic Fourier label.
Computing, copying and uncomputing the entire word restores
all the record and workspace bits.
-/

set_option autoImplicit false
set_option warningAsError true

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational
open Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout

namespace Qatlib.Papers.AbelianStabil95.AbelianStabil.QFTAlgorithm

/-- Width for the constant modulus and the two bounded rational outputs. -/
def cyclicRecordLabelWidth (q n : ℕ) : ℕ := max q.bits.length (1+2*phaseRationalWordWidth n)

/-- The raw record flows into the rational decoder and then directly
into the fixed-width cyclic label converter. Each modulus bit is read
from the addressed zero or one wire according to its binary value. -/
def cyclicFreshRecordLabel (q n s : ℕ) :
    PhaseFreshBlock (((2*n-2)+1)*(s+s)) (fun m => List (Fin m)) :=
  let p := phaseFreshSourcePostprocessor n s
  let c := phaseFreshRecordConstants p.size
  let a := p.outputs.lift c
  let qs := q.bits.map (fun bit => if bit then c.outputs.2 else c.outputs.1)
  let t := cyclicFreshLabel (cyclicRecordLabelWidth q n) qs a.numerator a.denominator
    c.outputs.1 c.outputs.2 a.found
  ⟨t.size, p.program.then (c.program.then t.program), t.outputs⟩

/-- The exact bit word computed on a raw source record. -/
def cyclicRecordLabelBits (q n s : ℕ) (ω : MultiscalePhaseRecord ((2*n-2)+1) s) : List Bool :=
  (cyclicFixedLabelBits (cyclicRecordLabelWidth q n) q.bits (phaseIntegerPermutationResult n s ω)).1

/-- An explicit bound on the work bits beyond the raw source record. -/
def cyclicRecordLabelWork (q n s : ℕ) : ℕ :=
  let l := (2*n-2)+1
  let w := cyclicRecordLabelWidth q n
  4+853*s*l+12*(2*n-2)+phaseFixedDecoderWorkBound n+11*w^2+56*w*(w+1)+9*w

set_option maxHeartbeats 850000 in
/-- The same addressed program handles every raw record and produces
the exact converter output while using the stated workspace. -/
theorem cyclic_fresh_record_label_spec (q n s : ℕ)
    (ω : MultiscalePhaseRecord ((2*n-2)+1) s) (hn : 0 < n) (hs : 0 < s) :
    let p := cyclicFreshRecordLabel q n s
    p.size ≤ ((2*n-2)+1)*(s+s)+cyclicRecordLabelWork q n s ∧
      p.outputs.length = cyclicRecordLabelWidth q n ∧
      phaseReadWires (p.program.run (phaseTrialRecordReg ω)) p.outputs = cyclicRecordLabelBits q n s ω := by
  let l := (2*n-2)+1
  let N := l*(s+s)
  let w := cyclicRecordLabelWidth q n
  let p := phaseFreshSourcePostprocessor n s
  let u := p.program.run (phaseTrialRecordReg ω)
  let c := phaseFreshRecordConstants p.size
  let v := c.program.run u
  let a := p.outputs.lift c
  let qs := q.bits.map (fun bit => if bit then c.outputs.2 else c.outputs.1)
  let t := cyclicFreshLabel w qs a.numerator a.denominator c.outputs.1 c.outputs.2 a.found
  let R := phaseIntegerPermutationResult n s ω
  obtain ⟨hp,hscan⟩ := phase_fresh_source_postprocessor_spec n s ω hn hs
  obtain ⟨hc,hz,ho⟩ := phase_fresh_record_constants_spec u
  change v c.outputs.1 = false at hz
  change v c.outputs.2 = true at ho
  change p.size ≤ N+2+853*s*l+12*(2*n-2)+phaseFixedDecoderWorkBound n at hp
  change phaseReadScan u p.outputs R.gates = R at hscan
  have hq : phaseReadWires v qs = q.bits := by
    change (q.bits.map (fun bit => if bit then c.outputs.2 else c.outputs.1)).map v = q.bits
    rw [List.map_map]
    calc
      _ = q.bits.map id := by
        apply List.map_congr_left
        intro b _
        cases b <;> simp [hz,ho]
      _ = _ := List.map_id _
  have hscan' : phaseReadScan v a R.gates = R :=
    (phase_read_scan_lift p.outputs c u R.gates).trans hscan
  have hr : (cyclicFixedLabelBits w (phaseReadWires v qs)
        (cyclicScanFromWires v a.numerator a.denominator a.found)).1 = cyclicRecordLabelBits q n s ω := by
    have hf := congrArg PhaseScan.found hscan'
    have hn' := congrArg PhaseScan.numerator hscan'
    have hd := congrArg PhaseScan.denominator hscan'
    unfold cyclicFixedLabelBits cyclicScanFromWires cyclicRecordLabelBits
    change v a.found = R.found at hf
    change phaseReadWires v a.numerator = R.numerator at hn'
    change phaseReadWires v a.denominator = R.denominator at hd
    rw [hq,hf,hn',hd]
    rfl
  obtain ⟨_,ht⟩ := cyclic_fresh_label_spec w qs a.numerator a.denominator c.outputs.1 c.outputs.2 a.found v hz ho
  obtain ⟨_,_,hlen,hsize,_⟩ := cyclic_label_circuit_resources w qs a.numerator a.denominator
    c.outputs.1 c.outputs.2 a.found v hz ho
    (by simpa only [qs, List.length_map, w, cyclicRecordLabelWidth] using
      (Nat.le_max_left q.bits.length (1+2*phaseRationalWordWidth n)))
    (by
      have hW := phase_fixed_decoder_result_width n (phaseIntegerGridBits n s ω)
      have h := congrArg (fun b => b.numerator.length) hscan'
      change (phaseReadWires v a.numerator).length = R.numerator.length at h
      rw [show (phaseReadWires v a.numerator).length = a.numerator.length by simp [phaseReadWires]] at h
      change (phaseScanBits R).length = 1+2*phaseRationalWordWidth n at hW
      simp only [phaseScanBits, List.length_cons, List.length_append] at hW
      have he : a.numerator.length ≤ 1+2*phaseRationalWordWidth n := by omega
      exact he.trans (Nat.le_max_right _ _))
  change t.outputs.length = w at hlen
  change c.size = p.size+2 at hc
  change t.size+t.outputs.length ≤ c.size+11*w^2+56*w*(w+1)+10*w at hsize
  refine ⟨?_,hlen,?_⟩
  · change t.size ≤ N + cyclicRecordLabelWork q n s
    change t.size ≤ N+(4+853*s*l+12*(2*n-2)+phaseFixedDecoderWorkBound n+11*w^2+56*w*(w+1)+9*w)
    omega
  · change phaseReadWires ((p.program.then (c.program.then t.program)).run (phaseTrialRecordReg ω))
      t.outputs = _
    rw [phase_fresh_then_run, phase_fresh_then_run]
    exact ht.trans hr

/-- The physical word computes the label into a separate register
and uncomputes the entire raw-record postprocessor. -/
noncomputable def cyclicRecordLabelCircuit (q n s : ℕ) :
    let p := cyclicFreshRecordLabel q n s
    Circuit (Reg (p.size+p.outputs.length)) :=
  let p := cyclicFreshRecordLabel q n s
  phaseFreshCircuit p.program p.outputs.get

/-- The complete raw-record word has no oracle calls and charges
both rational decoding and modulus conversion to the gate bound. -/
theorem cyclic_record_label_resources (q n s : ℕ)
    (ω : MultiscalePhaseRecord ((2*n-2)+1) s) (hn : 0 < n) (hs : 0 < s) :
    let c := cyclicRecordLabelCircuit q n s
    IsUnitaryCircuit c ∧ QueryCount c = 0 ∧
      GateCount c ≤ 6*cyclicRecordLabelWork q n s+cyclicRecordLabelWidth q n := by
  let p := cyclicFreshRecordLabel q n s
  obtain ⟨hw,hout,_⟩ := cyclic_fresh_record_label_spec q n s ω hn hs
  obtain ⟨hu,hq,hg⟩ := phase_fresh_circuit_resources p.program p.outputs.get
  refine ⟨hu,hq,hg.trans ?_⟩
  change p.size ≤ ((2*n-2)+1)*(s+s)+cyclicRecordLabelWork q n s at hw
  change p.outputs.length = cyclicRecordLabelWidth q n at hout
  omega

/-- The actual raw-record word XORs exactly the source-width
label into the target register with the decoder workspace restored. -/
theorem cyclic_record_label_on_ket (q n s : ℕ)
    (ω : MultiscalePhaseRecord ((2*n-2)+1) s) (hn : 0 < n) (hs : 0 < s)
    (v : Reg ((cyclicFreshRecordLabel q n s).size+(cyclicFreshRecordLabel q n s).outputs.length)) :
    let p := cyclicFreshRecordLabel q n s
    let N := ((2*n-2)+1)*(s+s)
    (∀ i, N ≤ i.val → i.val < p.size → v i = false) →
    (∀ j : Fin N, v (j.castLE (p.program.bound.trans (Nat.le_add_right p.size p.outputs.length))) =
      phaseTrialRecordReg ω j) →
    ∃ y,
      Run (1 : Matrix (Reg (p.size+p.outputs.length)) (Reg (p.size+p.outputs.length)) ℂ)
        (cyclicRecordLabelCircuit q n s) (Ket v) = Ket y ∧
      (∀ i, i.val < p.size → y i = v i) ∧
      (List.ofFn fun j : Fin p.outputs.length => y (Fin.natAdd p.size j) ^^ v (Fin.natAdd p.size j)) =
        cyclicRecordLabelBits q n s ω := by
  let p := cyclicFreshRecordLabel q n s
  let N := ((2*n-2)+1)*(s+s)
  change (∀ i, N ≤ i.val → i.val < p.size → v i = false) →
    (∀ j : Fin N, v (j.castLE (p.program.bound.trans (Nat.le_add_right p.size p.outputs.length))) =
      phaseTrialRecordReg ω j) → _
  intro hwork hin
  let x : Reg N := fun i => v (i.castLE (p.program.bound.trans (Nat.le_add_right p.size p.outputs.length)))
  have hx : x = phaseTrialRecordReg ω := funext hin
  obtain ⟨hr,hk,hv⟩ := phase_fresh_circuit_on_ket p.program p.outputs.get v hwork
  obtain ⟨_,_,hbits⟩ := cyclic_fresh_record_label_spec q n s ω hn hs
  refine ⟨_,hr,hk,?_⟩
  calc
    _ = List.ofFn (fun j : Fin p.outputs.length => p.program.run x (p.outputs.get j)) := by
      apply congrArg List.ofFn
      funext j
      rw [hv j]
      cases v (Fin.natAdd p.size j) <;> cases p.program.run x (p.outputs.get j) <;> rfl
    _ = phaseReadWires (p.program.run x) p.outputs := List.ofFn_getElem_eq_map _ _
    _ = _ := by rw [hx]; exact hbits

end Qatlib.Papers.AbelianStabil95.AbelianStabil.QFTAlgorithm
