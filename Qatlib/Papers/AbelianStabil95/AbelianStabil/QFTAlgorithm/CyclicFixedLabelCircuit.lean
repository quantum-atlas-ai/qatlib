/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AbelianStabil95.AbelianStabil.QFTAlgorithm.CyclicFixedLabelBits
public import Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout.PhaseFreshMultiply
public import Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout.PhaseFreshDivider

@[expose] public section

/-!
# Reversible conversion of a rational phase to a cyclic Fourier label

[Kitaev1995], Section 5, Equation (23). This part of the coherent
label computation uses fixed-width reversible multiplication,
restoring division, subtraction and selection. The computed
label can be copied or XORed into a separate output register.
-/

set_option autoImplicit false
set_option warningAsError true

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational
open Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout

namespace Qatlib.Papers.AbelianStabil95.AbelianStabil.QFTAlgorithm

/-- A rational scan encoded by the addressed bits available to the converter. -/
def cyclicScanFromWires {n : ℕ} (x : Reg n) (ps ds : List (Fin n)) (f : Fin n) : PhaseScan where
  found := x f
  numerator := phaseReadWires x ps
  denominator := phaseReadWires x ds
  gates := 0

/-- The complete fresh-wire implementation of the source label conversion. -/
def cyclicFreshLabel {n : ℕ} (w : ℕ) (qs ps ds : List (Fin n)) (z o f : Fin n) :
    PhaseFreshBlock n (fun m => List (Fin m)) :=
  let m := phaseFreshMul ps z qs
  let d := phaseFreshDivmod w (ds.map m.lift) (m.lift z) (m.lift o) m.outputs
  let Q := (qs.map m.lift).map d.lift
  let Z := d.lift (m.lift z)
  let O := d.lift (m.lift o)
  let b := phaseFreshSubtract w Q (d.outputs.1.take w) Z O
  let r := phaseFreshDivmod w (Q.map b.lift) (b.lift Z) (b.lift O) b.outputs.1
  let u := phaseFreshMux w r.outputs.2 [] (r.lift (b.lift Z))
    (r.lift (b.lift (d.lift (m.lift f))))
  ⟨u.size, m.program.then (d.program.then (b.program.then (r.program.then u.program))), u.outputs⟩

set_option maxHeartbeats 600000 in
/-- Each address stage agrees with the fixed-width Boolean conversion
on the complete input scan. The workspace is the number of Boolean gates. -/
theorem cyclic_fresh_label_spec {n : ℕ} (w : ℕ) (qs ps ds : List (Fin n)) (z o f : Fin n)
    (x : Reg n) (hz : x z = false) (ho : x o = true) :
    let p := cyclicFreshLabel w qs ps ds z o f
    let b := cyclicFixedLabelBits w (phaseReadWires x qs) (cyclicScanFromWires x ps ds f)
    p.size = n+b.2 ∧ phaseReadWires (p.program.run x) p.outputs = b.1 := by
  let m := phaseFreshMul ps z qs
  let xm := m.program.run x
  let d := phaseFreshDivmod w (ds.map m.lift) (m.lift z) (m.lift o) m.outputs
  let xd := d.program.run xm
  let Q := (qs.map m.lift).map d.lift
  let Z := d.lift (m.lift z)
  let O := d.lift (m.lift o)
  let b := phaseFreshSubtract w Q (d.outputs.1.take w) Z O
  let xb := b.program.run xd
  let r := phaseFreshDivmod w (Q.map b.lift) (b.lift Z) (b.lift O) b.outputs.1
  let xr := r.program.run xb
  let F := r.lift (b.lift (d.lift (m.lift f)))
  let u := phaseFreshMux w r.outputs.2 [] (r.lift (b.lift Z)) F
  let M := binomialBitMul (phaseReadWires x qs) (phaseReadWires x ps)
  let D := phaseFixedDivmod w (phaseReadWires x ds) M.1
  let B := binomialBitSubtract w (phaseReadWires x qs) (D.quotient.take w) true
  let R := phaseFixedDivmod w (phaseReadWires x qs) B.1.1
  have hmZ : xm (m.lift z) = false := (phase_fresh_block_lift_value m x z).trans hz
  have hmO : xm (m.lift o) = true := (phase_fresh_block_lift_value m x o).trans ho
  have hdZ : xd Z = false := (phase_fresh_block_lift_value d xm _).trans hmZ
  have hdO : xd O = true := (phase_fresh_block_lift_value d xm _).trans hmO
  have hbZ : xb (b.lift Z) = false := (phase_fresh_block_lift_value b xd _).trans hdZ
  have hbO : xb (b.lift O) = true := (phase_fresh_block_lift_value b xd _).trans hdO
  have hrZ : xr (r.lift (b.lift Z)) = false := (phase_fresh_block_lift_value r xb _).trans hbZ
  have hF : xr F = x f :=
    (phase_fresh_block_lift_value r xb _).trans ((phase_fresh_block_lift_value b xd _).trans
      ((phase_fresh_block_lift_value d xm _).trans (phase_fresh_block_lift_value m x _)))
  obtain ⟨hmW,hm⟩ := phase_fresh_mul_spec ps z qs x hz
  change phaseReadWires xm m.outputs = M.1 at hm
  have hmW' : m.size = n+M.2 := by
    rw [show M.2 = 5*(phaseReadWires x qs).length^2 +
      6*(phaseReadWires x qs).length*(phaseReadWires x ps).length from (binomial_bit_mul _ _).2.2]
    simpa only [phaseReadWires, List.length_map, Nat.add_assoc] using hmW
  obtain ⟨hdW,hd,_⟩ := phase_fresh_divmod_spec w (ds.map m.lift) (m.lift z) (m.lift o) m.outputs xm hmZ hmO
  rw [phase_fresh_read_lift, hm] at hd
  have hdW' : d.size = m.size+D.gates := by
    rw [show D.gates = M.1.length*(14*(w+1)) from phase_fixed_divmod_cost _ _ _]
    have hlen : m.outputs.length = M.1.length := by
      simpa only [phaseReadWires, List.length_map] using congrArg List.length hm
    rw [← hlen]
    exact hdW
  have hQ : phaseReadWires xd Q = phaseReadWires x qs :=
    (phase_fresh_read_lift d xm _).trans (phase_fresh_read_lift m x _)
  have htake : phaseReadWires xd (d.outputs.1.take w) = D.quotient.take w := by
    change (d.outputs.1.take w).map xd = D.quotient.take w
    rw [List.map_take]
    exact congrArg (fun ys => ys.take w) hd
  obtain ⟨hbW,hb⟩ := phase_fresh_subtract_spec w Q (d.outputs.1.take w) Z O xd hdZ
  rw [hQ, htake, hdO] at hb
  have hb' : phaseReadWires xb b.outputs.1 = B.1.1 := congrArg Prod.fst hb
  have hbW' : b.size = d.size+B.2 := by
    have hcost : B.2 = 6*w := phase_subtract_cost _ _ _ _
    rw [hcost]
    exact hbW
  obtain ⟨hrW,_,hr⟩ := phase_fresh_divmod_spec w (Q.map b.lift) (b.lift Z) (b.lift O) b.outputs.1 xb hbZ hbO
  rw [phase_fresh_read_lift, hQ, hb'] at hr
  have hrW' : r.size = b.size+R.gates := by
    rw [show R.gates = B.1.1.length*(14*(w+1)) from phase_fixed_divmod_cost _ _ _]
    have hlen : b.outputs.1.length = B.1.1.length := by
      simpa only [phaseReadWires, List.length_map] using congrArg List.length hb'
    rw [← hlen]
    exact hrW
  obtain ⟨huW,hu⟩ := phase_fresh_mux_spec w r.outputs.2 [] (r.lift (b.lift Z)) F xr hrZ
  rw [hF, hr] at hu
  constructor
  · change u.size = n+(M.2+D.gates+B.2+R.gates+3*w)
    change u.size = r.size+3*w at huW
    rw [huW,hrW',hbW',hdW',hmW']
    omega
  · change phaseReadWires ((m.program.then (d.program.then (b.program.then
      (r.program.then u.program)))).run x) u.outputs = phaseBitMux (x f) w R.remainder []
    simp only [phase_fresh_then_run]
    exact hu

/-- The generated source-basis circuit preserves the input and work bits,
and copies the converted label to disjoint output wires. -/
noncomputable def cyclicLabelCircuit {n : ℕ} (w : ℕ) (qs ps ds : List (Fin n)) (z o f : Fin n) :
    let p := cyclicFreshLabel w qs ps ds z o f
    Circuit (Reg (p.size+p.outputs.length)) :=
  let p := cyclicFreshLabel w qs ps ds z o f
  phaseFreshCircuit p.program p.outputs.get

/-- The fixed subtractor emits one result bit per column on every input. -/
private theorem cyclic_label_subtract_width (w : ℕ) (xs ys : List Bool) (c : Bool) :
    (binomialBitSubtract w xs ys c).1.1.length = w := by
  induction w generalizing xs ys c with
  | zero => rfl
  | succ w ih => simp only [binomialBitSubtract, List.length_cons, ih]

/-- The compiled label circuit is unitary and query-free. Its exact
width accounting gives a quadratic native Q bound for every record
including unsuccessful or malformed rational phase records. -/
theorem cyclic_label_circuit_resources {n : ℕ} (w : ℕ) (qs ps ds : List (Fin n)) (z o f : Fin n)
    (x : Reg n) (hz : x z = false) (ho : x o = true)
    (hq : qs.length ≤ w) (hp : ps.length ≤ w) :
    let p := cyclicFreshLabel w qs ps ds z o f
    let c := cyclicLabelCircuit w qs ps ds z o f
    IsUnitaryCircuit c ∧ QueryCount c = 0 ∧ p.outputs.length = w ∧
      p.size+p.outputs.length ≤ n+11*w^2+56*w*(w+1)+10*w ∧
      GateCount c ≤ 66*w^2+336*w*(w+1)+55*w := by
  let p := cyclicFreshLabel w qs ps ds z o f
  let s := cyclicScanFromWires x ps ds f
  let Q := phaseReadWires x qs
  let b := cyclicFixedLabelBits w Q s
  let M := binomialBitMul Q s.numerator
  let D := phaseFixedDivmod w s.denominator M.1
  let B := binomialBitSubtract w Q (D.quotient.take w) true
  let R := phaseFixedDivmod w Q B.1.1
  obtain ⟨hw,hread⟩ := cyclic_fresh_label_spec w qs ps ds z o f x hz ho
  change p.size = n+b.2 at hw
  change phaseReadWires (p.program.run x) p.outputs = b.1 at hread
  have hl : b.1.length = w := phase_bit_mux_length _ _ _ _
  have hlo : p.outputs.length = w := by
    simpa only [phaseReadWires, List.length_map, hl] using congrArg List.length hread
  have hq' : Q.length ≤ w := by simpa only [Q, phaseReadWires, List.length_map] using hq
  have hp' : s.numerator.length ≤ w := by
    simpa only [s, cyclicScanFromWires, phaseReadWires, List.length_map] using hp
  obtain ⟨_,hml,hmc⟩ := binomial_bit_mul Q s.numerator
  change M.1.length ≤ 2*Q.length+s.numerator.length at hml
  change M.2 = 5*Q.length^2+6*Q.length*s.numerator.length at hmc
  have hM : M.2 ≤ 11*w^2 := by
    rw [hmc]
    calc
      _ ≤ 5*w^2+6*w*w := by gcongr
      _ = _ := by ring
  have hg : b.2 ≤ 11*w^2+56*w*(w+1)+9*w := by
    change M.2+D.gates+B.2+R.gates+3*w ≤ _
    rw [show D.gates = M.1.length*(14*(w+1)) from phase_fixed_divmod_cost _ _ _,
      show R.gates = B.1.1.length*(14*(w+1)) from phase_fixed_divmod_cost _ _ _,
      show B.1.1.length = w from cyclic_label_subtract_width _ _ _ _,
      show B.2 = 6*w from phase_subtract_cost _ _ _ _]
    have hml' : M.1.length ≤ 3*w := by omega
    calc
      _ ≤ 11*w^2+3*w*(14*(w+1))+6*w+w*(14*(w+1))+3*w := by gcongr
      _ = _ := by ring
  obtain ⟨hu,hq0,hc⟩ := phase_fresh_circuit_resources p.program p.outputs.get
  refine ⟨hu,hq0,hlo,?_,?_⟩
  · change p.size+p.outputs.length ≤ _
    rw [hlo,hw]
    omega
  · change GateCount (phaseFreshCircuit p.program p.outputs.get) ≤ _
    calc
      _ ≤ 6*(p.size-n)+p.outputs.length := hc
      _ ≤ 6*(11*w^2+56*w*(w+1)+9*w)+w := by
        have hsub : p.size-n = b.2 := by omega
        rw [hlo,hsub]
        exact Nat.add_le_add_right (Nat.mul_le_mul_left 6 hg) _
      _ = _ := by ring

/-- On computational basis states the actual Q word XORs precisely
the little-endian label bit list, restoring every other wire. -/
theorem cyclic_label_circuit_on_ket {n : ℕ} (w : ℕ) (qs ps ds : List (Fin n)) (z o f : Fin n)
    (v : Reg ((cyclicFreshLabel w qs ps ds z o f).size+(cyclicFreshLabel w qs ps ds z o f).outputs.length))
    (hwork : ∀ i, n ≤ i.val → i.val < (cyclicFreshLabel w qs ps ds z o f).size → v i = false) :
    let p := cyclicFreshLabel w qs ps ds z o f
    let x : Reg n := fun i => v (i.castLE (p.program.bound.trans (Nat.le_add_right p.size p.outputs.length)))
    x z = false → x o = true →
    ∃ y,
      Run (1 : Matrix (Reg (p.size+p.outputs.length)) (Reg (p.size+p.outputs.length)) ℂ)
        (cyclicLabelCircuit w qs ps ds z o f) (Ket v) = Ket y ∧
      (∀ i, i.val < p.size → y i = v i) ∧
      (List.ofFn fun j : Fin p.outputs.length => y (Fin.natAdd p.size j) ^^ v (Fin.natAdd p.size j)) =
        (cyclicFixedLabelBits w (phaseReadWires x qs) (cyclicScanFromWires x ps ds f)).1 := by
  let p := cyclicFreshLabel w qs ps ds z o f
  let x : Reg n := fun i => v (i.castLE (p.program.bound.trans (Nat.le_add_right p.size p.outputs.length)))
  change x z = false → x o = true → _
  intro hz ho
  obtain ⟨hr,hk,hv⟩ := phase_fresh_circuit_on_ket p.program p.outputs.get v hwork
  obtain ⟨_,hbits⟩ := cyclic_fresh_label_spec w qs ps ds z o f x hz ho
  refine ⟨_,hr,hk,?_⟩
  calc
    _ = List.ofFn (fun j : Fin p.outputs.length => p.program.run x (p.outputs.get j)) := by
      apply congrArg List.ofFn
      funext j
      rw [hv j]
      cases v (Fin.natAdd p.size j) <;> cases p.program.run x (p.outputs.get j) <;> rfl
    _ = phaseReadWires (p.program.run x) p.outputs := List.ofFn_getElem_eq_map _ _
    _ = _ := hbits

/-- When a successful trial record gives the exact negative cyclic phase,
the native circuit XORs the corresponding positive Fourier label. -/
theorem cyclic_label_circuit_recovers {q n : ℕ} [NeZero q] (a : ZMod q)
    (w : ℕ) (qs ps ds : List (Fin n)) (z o f : Fin n)
    (hqw : qs.length ≤ w) (hpw : ps.length ≤ w) (hdw : ds.length ≤ w)
    (v : Reg ((cyclicFreshLabel w qs ps ds z o f).size+(cyclicFreshLabel w qs ps ds z o f).outputs.length))
    (hwork : ∀ i, n ≤ i.val → i.val < (cyclicFreshLabel w qs ps ds z o f).size → v i = false) :
    let p := cyclicFreshLabel w qs ps ds z o f
    let x : Reg n := fun i => v (i.castLE (p.program.bound.trans (Nat.le_add_right p.size p.outputs.length)))
    x z = false → x o = true →
    binomialBitValue (phaseReadWires x qs) = q →
    0 < binomialBitValue (phaseReadWires x ds) →
    (cyclicScanFromWires x ps ds f).read = some (((-a).val : ℚ)/(q : ℚ)) →
    ∃ y,
      Run (1 : Matrix (Reg (p.size+p.outputs.length)) (Reg (p.size+p.outputs.length)) ℂ)
        (cyclicLabelCircuit w qs ps ds z o f) (Ket v) = Ket y ∧
      (∀ i, i.val < p.size → y i = v i) ∧
      (binomialBitValue (List.ofFn fun j : Fin p.outputs.length =>
        y (Fin.natAdd p.size j) ^^ v (Fin.natAdd p.size j)) : ZMod q) = a := by
  let p := cyclicFreshLabel w qs ps ds z o f
  let x : Reg n := fun i => v (i.castLE (p.program.bound.trans (Nat.le_add_right p.size p.outputs.length)))
  change x z = false → x o = true → _ → _ → _ → _
  intro hz ho hq hd hphase
  obtain ⟨y,hr,hkeep,hy⟩ := cyclic_label_circuit_on_ket w qs ps ds z o f v hwork hz ho
  refine ⟨y,hr,hkeep,?_⟩
  rw [hy]
  exact cyclic_fixed_label_bits_recovers a w (phaseReadWires x qs) (cyclicScanFromWires x ps ds f)
    (by simpa only [phaseReadWires,List.length_map] using hqw)
    (by simpa only [cyclicScanFromWires,phaseReadWires,List.length_map] using hpw)
    (by simpa only [cyclicScanFromWires,phaseReadWires,List.length_map] using hdw)
    hq hd hphase

end Qatlib.Papers.AbelianStabil95.AbelianStabil.QFTAlgorithm
