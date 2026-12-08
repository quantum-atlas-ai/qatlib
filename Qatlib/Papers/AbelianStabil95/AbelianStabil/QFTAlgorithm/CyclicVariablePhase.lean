/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout.PhaseFreshMultiply
public import Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout.PhaseFreshDivider

@[expose] public section

/-!
# Variable-modulus arithmetic for the Fourier interaction

[Kitaev1995], Section 5, p. 21. To set a binary phase for the
operation Uq on the two inputs x and y, compute an integer
approximating their scaled product divided by q. The divisor
is read from data wires in the same word for every value.
-/

set_option autoImplicit false
set_option warningAsError true

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational
open Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout

namespace Qatlib.Papers.AbelianStabil95.AbelianStabil.QFTAlgorithm

/-- Prepending zero least-significant bits scales the unsigned value. -/
private theorem cyclic_prepend_zero_value (p : ℕ) (xs : List Bool) :
    binomialBitValue (List.replicate p false ++ xs) = 2^p*binomialBitValue xs := by
  induction p with
  | zero => simp
  | succ p ih => simp [List.replicate_succ,binomialBitValue,ih,pow_succ,Nat.mul_assoc,Nat.mul_left_comm]

/-- The same addressed arithmetic word multiplies x and y, scales
by a power of two, and divides by the possibly coherent q input. -/
def cyclicFreshPhaseFloor {N : ℕ} (w p : ℕ) (qs xs ys : List (Fin N)) (z one : Fin N) :
    PhaseFreshBlock N (fun m => List (Fin m)) :=
  let b := phaseFreshMul ys z xs
  let d := phaseFreshDivmod w (qs.map b.lift) (b.lift z) (b.lift one)
    (List.replicate p (b.lift z) ++ b.outputs)
  ⟨d.size,b.program.then d.program,d.outputs.1⟩

/-- The actual arithmetic returns the scaled product floor and uses
a polynomial number of work bits for bounded-width operands. -/
theorem cyclic_fresh_phase_floor_spec {N : ℕ} (w p : ℕ) (qs xs ys : List (Fin N)) (z one : Fin N)
    (v : Reg N) (hz : v z = false) (ho : v one = true)
    (hqw : qs.length ≤ w) (hxw : xs.length ≤ w) (hyw : ys.length ≤ w)
    (hq : 0 < binomialBitValue (phaseReadWires v qs)) :
    let F := cyclicFreshPhaseFloor w p qs xs ys z one
    let q := binomialBitValue (phaseReadWires v qs)
    let x := binomialBitValue (phaseReadWires v xs)
    let y := binomialBitValue (phaseReadWires v ys)
    binomialBitValue (phaseReadWires (F.program.run v) F.outputs) = 2^p*(x*y)/q ∧
      F.outputs.length ≤ p+3*w ∧ F.size ≤ N+11*w^2+(p+3*w)*(14*(w+1)) := by
  let b := phaseFreshMul ys z xs
  let u := b.program.run v
  let as := List.replicate p (b.lift z) ++ b.outputs
  let d := phaseFreshDivmod w (qs.map b.lift) (b.lift z) (b.lift one) as
  let qword := phaseReadWires v qs
  let prod := binomialBitMul (phaseReadWires v xs) (phaseReadWires v ys)
  let num := List.replicate p false ++ prod.1
  obtain ⟨hbs,hbspec⟩ := phase_fresh_mul_spec ys z xs v hz
  change phaseReadWires u b.outputs = prod.1 at hbspec
  have huz : u (b.lift z) = false := (phase_fresh_block_lift_value b v z).trans hz
  have huo : u (b.lift one) = true := (phase_fresh_block_lift_value b v one).trans ho
  have hqeq : phaseReadWires u (qs.map b.lift) = qword := phase_fresh_read_lift b v qs
  have hase : phaseReadWires u as = num := by
    change ((List.replicate p (b.lift z) ++ b.outputs).map u) = _
    rw [List.map_append,List.map_replicate,huz]
    exact congrArg (List.replicate p false ++ ·) hbspec
  obtain ⟨hds,hquot,_⟩ := phase_fresh_divmod_spec w (qs.map b.lift) (b.lift z) (b.lift one) as u huz huo
  rw [hqeq,hase] at hquot
  have hword : qword.length ≤ w := by simpa only [qword,phaseReadWires,List.length_map] using hqw
  obtain ⟨hval,_,hqlen,_,_,_⟩ := phase_fixed_divmod_spec w qword num hword hq
  obtain ⟨hprod,hplen,_⟩ := binomial_bit_mul (phaseReadWires v xs) (phaseReadWires v ys)
  have hplen₁ : prod.1.length ≤ 3*w := by
    change prod.1.length ≤ _ at hplen
    simp only [phaseReadWires,List.length_map] at hplen
    omega
  have hn : num.length ≤ p+3*w := by
    simp only [num,List.length_append,List.length_replicate]
    omega
  have has : as.length ≤ p+3*w := by
    simpa only [phaseReadWires,List.length_map] using (congrArg List.length hase).le.trans hn
  have hlen : d.outputs.1.length ≤ p+3*w := by
    have he := congrArg List.length hquot
    simp only [phaseReadWires,List.length_map] at he
    exact ((he.trans hqlen).le).trans hn
  refine ⟨?_,hlen,?_⟩
  · change binomialBitValue (phaseReadWires ((b.program.then d.program).run v) d.outputs.1) = _
    rw [phase_fresh_then_run,hquot,hval,show binomialBitValue num = _ from cyclic_prepend_zero_value _ _,hprod]
  · change d.size ≤ _
    change d.size = b.size+as.length*(14*(w+1)) at hds
    change b.size = N+5*xs.length^2+6*xs.length*ys.length at hbs
    have hmul : b.size ≤ N+5*w^2+6*w*w := by
      rw [hbs]
      gcongr
    calc
      _ = b.size+as.length*(14*(w+1)) := hds
      _ ≤ N+5*w^2+6*w*w+(p+3*w)*(14*(w+1)) :=
        Nat.add_le_add hmul (Nat.mul_le_mul_right (14*(w+1)) has)
      _ = _ := by ring

/-- Compile the scaled variable-modulus division into a native word
with the result copied into a separate clean output register. -/
noncomputable def cyclicVariablePhaseFloorWord {N : ℕ} (w p : ℕ) (qs xs ys : List (Fin N)) (z one : Fin N) :
    let f := cyclicFreshPhaseFloor w p qs xs ys z one
    Circuit (Reg (f.size+f.outputs.length)) :=
  let f := cyclicFreshPhaseFloor w p qs xs ys z one
  phaseFreshCircuit f.program f.outputs.get

/-- On every basis input the same native word preserves the modulus
and operands, restores the working bits and writes the scaled floor
in its output register. -/
theorem cyclic_variable_phase_floor_on_ket {N : ℕ} (w p : ℕ) (qs xs ys : List (Fin N)) (z one : Fin N)
    (hqw : qs.length ≤ w) (hxw : xs.length ≤ w) (hyw : ys.length ≤ w)
    (v : Reg ((cyclicFreshPhaseFloor w p qs xs ys z one).size +
      (cyclicFreshPhaseFloor w p qs xs ys z one).outputs.length)) :
    let f := cyclicFreshPhaseFloor w p qs xs ys z one
    let d := f.outputs.length
    let x : Reg N := fun i => v (i.castLE (f.program.bound.trans (Nat.le_add_right f.size d)))
    (∀ i, N ≤ i.val → i.val < f.size → v i = false) →
    (∀ j : Fin d, v (Fin.natAdd f.size j) = false) →
    x z = false → x one = true → 0 < binomialBitValue (phaseReadWires x qs) →
    let c := cyclicVariablePhaseFloorWord w p qs xs ys z one
    IsUnitaryCircuit c ∧ QueryCount c = 0 ∧
      GateCount c ≤ 66*w^2+6*((p+3*w)*(14*(w+1)))+(p+3*w) ∧
      ∃ y, Run 1 c (Ket v) = Ket y ∧ (∀ i, i.val < f.size → y i = v i) ∧
        binomialBitValue (List.ofFn (fun j : Fin d => y (Fin.natAdd f.size j))) =
          2^p*(binomialBitValue (phaseReadWires x xs)*binomialBitValue (phaseReadWires x ys))/
            binomialBitValue (phaseReadWires x qs) := by
  let f := cyclicFreshPhaseFloor w p qs xs ys z one
  let d := f.outputs.length
  let x : Reg N := fun i => v (i.castLE (f.program.bound.trans (Nat.le_add_right f.size d)))
  change (∀ i, N ≤ i.val → i.val < f.size → v i = false) →
    (∀ j : Fin d, v (Fin.natAdd f.size j) = false) →
    x z = false → x one = true → 0 < binomialBitValue (phaseReadWires x qs) → _
  intro hw hzero hz ho hq
  obtain ⟨hval,hlen,hsize⟩ := cyclic_fresh_phase_floor_spec w p qs xs ys z one x hz ho hqw hxw hyw hq
  obtain ⟨hu,hquery,hcost⟩ := phase_fresh_circuit_resources f.program f.outputs.get
  obtain ⟨hr,hkeep,hout⟩ := phase_fresh_circuit_on_ket f.program f.outputs.get v hw
  let y := phaseRunClassical (phaseCleanWord (f.program.address (Nat.le_add_right f.size d))
    (phaseFreshLayout f.outputs.get)) v
  refine ⟨hu,hquery,?_,y,hr,hkeep,?_⟩
  · change GateCount (phaseFreshCircuit f.program f.outputs.get) ≤ _
    change d ≤ p+3*w at hlen
    change f.size ≤ N+11*w^2+(p+3*w)*(14*(w+1)) at hsize
    have hspace : f.size-N ≤ 11*w^2+(p+3*w)*(14*(w+1)) := by omega
    calc
      _ ≤ 6*(f.size-N)+d := hcost
      _ ≤ 6*(11*w^2+(p+3*w)*(14*(w+1)))+(p+3*w) :=
        Nat.add_le_add (Nat.mul_le_mul_left 6 hspace) hlen
      _ = _ := by ring
  · have he : List.ofFn (fun j : Fin d => y (Fin.natAdd f.size j)) =
        phaseReadWires (f.program.run x) f.outputs := by
      calc
        _ = List.ofFn (fun j : Fin d => f.program.run x (f.outputs.get j)) := by
          apply congrArg List.ofFn
          funext j
          have he : y (Fin.natAdd f.size j) = (v (Fin.natAdd f.size j) ^^ f.program.run x (f.outputs.get j)) := hout j
          rw [he,hzero j,Bool.false_xor]
        _ = _ := List.ofFn_getElem_eq_map _ _
    rw [he]
    exact hval

/-- The binary floor angle stays within one dyadic unit of the source phase fraction. -/
theorem cyclic_phase_floor_fraction_error (x y q p : ℕ) (hq : 0 < q) :
    let k := 2^p*(x*y)/q
    let r : ℚ := ((x*y : ℕ) : ℚ)/q-(k : ℚ)/(2 : ℚ)^p
    0 ≤ r ∧ r < (1 : ℚ)/(2 : ℚ)^p := by
  let scale := (2 : ℕ)^p
  let z := scale*(x*y)
  let m := z%q
  let k := z/q
  have he : m+q*k = z := Nat.mod_add_div z q
  have hm : m < q := Nat.mod_lt _ hq
  have hq' : (0 : ℚ) < q := by exact_mod_cast hq
  have hs' : (0 : ℚ) < scale := by exact_mod_cast (show 0 < scale by unfold scale; positivity)
  have hsum : (m : ℚ)+(q : ℚ)*k = (scale : ℚ)*(x*y : ℕ) := by
    exact_mod_cast he
  have he' : (((x*y : ℕ) : ℚ)/q - (k : ℚ)/scale) = (m : ℚ)/(q*scale) := by
    field_simp
    nlinarith only [hsum]
  have hsmall : (m : ℚ) < q := by exact_mod_cast hm
  change 0 ≤ (((x*y : ℕ) : ℚ)/q - (k : ℚ)/(2 : ℚ)^p) ∧
    (((x*y : ℕ) : ℚ)/q - (k : ℚ)/(2 : ℚ)^p) < _
  have hscale : (scale : ℚ) = (2 : ℚ)^p := by unfold scale; push_cast; rfl
  rw [← hscale,he']
  refine ⟨by positivity,?_⟩
  rw [← div_div]
  exact div_lt_div_of_pos_right ((div_lt_one hq').mpr hsmall) hs'

end Qatlib.Papers.AbelianStabil95.AbelianStabil.QFTAlgorithm
