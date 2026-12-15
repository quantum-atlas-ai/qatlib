/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AbelianStabil95.AbelianStabil.QFTAlgorithm.CyclicRecordLabelValue
public import Qatlib.Papers.AbelianStabil95.AbelianStabil.QFTAlgorithm.CyclicShiftWord
public import Qatlib.Concepts.Linear.Access.MatrixAccess.RitzPipeline.BooleanDAGDivider

@[expose] public section

/-!
# Copying a raw record label to the source Y register

[Kitaev1995], Section 5, Equation (23). The arithmetic work
registers can be wider than the physical output register Y.
The clean copy uses exactly the low coordinates of the computed
residue, which are all the label bits required by the source.
-/

set_option autoImplicit false
set_option warningAsError true

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational
open Qatlib.Concepts.MatrixAccess.RitzPipeline
open Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout
open scoped BigOperators

namespace Qatlib.Papers.AbelianStabil95.AbelianStabil.QFTAlgorithm

/-- The little-endian word read as a finite register or as a list
has the same natural value. -/
private theorem cyclic_register_list_value (n : ℕ) (x : Reg n) :
    binomialBitValue (List.ofFn x) = booleanWordLSBValue n x := by
  induction n with
  | zero => simp [List.ofFn_zero,binomialBitValue,boolean_word_lsb_value]
  | succ n ih =>
    rw [List.ofFn_succ,binomialBitValue,ih]
    simp only [boolean_word_lsb_value,Fin.sum_univ_succ,Fin.val_zero,Fin.val_succ,pow_zero,mul_one,pow_succ]
    rw [Finset.mul_sum]
    congr 1
    · cases x 0 <;> rfl
    · apply Finset.sum_congr rfl
      intro i _
      ring

/-- The formal source Y register has enough bits for the computed
label even though the signed arithmetic uses longer words. -/
theorem cyclic_label_y_le {q n s : ℕ} (hn : 0 < n) (hs : 0 < s) :
    n ≤ (cyclicFreshRecordLabel q n s).outputs.length := by
  have hw := (cyclic_fresh_record_label_spec q n s (fun _ _ => false) hn hs).2.1
  rw [hw]
  have hp : n ≤ 1+2*phaseRationalWordWidth n := by
    unfold phaseRationalWordWidth
    nlinarith
  exact hp.trans (Nat.le_max_right _ _)

/-- The actual local circuit writes only the n low label bits. -/
noncomputable def cyclicRecordLabelYCircuit (q n s : ℕ) (hn : 0 < n) (hs : 0 < s) :
    Circuit (Reg ((cyclicFreshRecordLabel q n s).size+n)) :=
  let p := cyclicFreshRecordLabel q n s
  phaseFreshCircuit p.program (fun j : Fin n => p.outputs.get (j.castLE (cyclic_label_y_le hn hs)))

/-- The source-width C word is unitary and query-free with all
n output wires counted in the polynomial gate bound. -/
theorem cyclic_record_label_y_resources (q n s : ℕ) (hn : 0 < n) (hs : 0 < s) :
    let c := cyclicRecordLabelYCircuit q n s hn hs
    IsUnitaryCircuit c ∧ QueryCount c = 0 ∧ GateCount c ≤ 6*cyclicRecordLabelWork q n s+n := by
  let p := cyclicFreshRecordLabel q n s
  obtain ⟨hu,hq,hg⟩ := phase_fresh_circuit_resources p.program
    (fun j : Fin n => p.outputs.get (j.castLE (cyclic_label_y_le hn hs)))
  have hsize := (cyclic_fresh_record_label_spec q n s (fun _ _ => false) hn hs).1
  change p.size ≤ ((2*n-2)+1)*(s+s)+cyclicRecordLabelWork q n s at hsize
  exact ⟨hu,hq,hg.trans (by omega)⟩

/-- On a clean Y register the physical copy writes exactly the
source binary label, bit for bit and on every record. -/
theorem cyclic_record_label_y_on_ket {q : ℕ} [NeZero q] (n s : ℕ)
    (hn : 0 < n) (hs : 0 < s) (hq : q ≤ 2^n)
    (ω : MultiscalePhaseRecord ((2*n-2)+1) s)
    (v : Reg ((cyclicFreshRecordLabel q n s).size+n)) :
    let p := cyclicFreshRecordLabel q n s
    let N := ((2*n-2)+1)*(s+s)
    (∀ i, N ≤ i.val → i.val < p.size → v i = false) →
    (∀ j : Fin N, v (j.castLE (p.program.bound.trans (Nat.le_add_right p.size n))) =
      phaseTrialRecordReg ω j) →
    (∀ j : Fin n, v (Fin.natAdd p.size j) = false) →
    ∃ y, Run 1 (cyclicRecordLabelYCircuit q n s hn hs) (Ket v) = Ket y ∧
      (∀ i, i.val < p.size → y i = v i) ∧
      ∀ j : Fin n, y (Fin.natAdd p.size j) = cyclicResidueBits n (cyclicLabelWithDefault q n s ω) j := by
  let p := cyclicFreshRecordLabel q n s
  let N := ((2*n-2)+1)*(s+s)
  let outs := fun j : Fin n => p.outputs.get (j.castLE (cyclic_label_y_le hn hs))
  change (∀ i, N ≤ i.val → i.val < p.size → v i = false) →
    (∀ j : Fin N, v (j.castLE (p.program.bound.trans (Nat.le_add_right p.size n))) =
      phaseTrialRecordReg ω j) →
    (∀ j : Fin n, v (Fin.natAdd p.size j) = false) → _
  intro hwork hin hy
  let x : Reg N := fun j => v (j.castLE (p.program.bound.trans (Nat.le_add_right p.size n)))
  have hx : x = phaseTrialRecordReg ω := funext hin
  obtain ⟨hr,hk,hv⟩ := phase_fresh_circuit_on_ket p.program outs v hwork
  refine ⟨_,hr,hk,?_⟩
  let r : Reg n := fun j => p.program.run x (outs j)
  let bits := cyclicRecordLabelBits q n s ω
  let a := cyclicLabelWithDefault q n s ω
  have hopen : phaseReadWires (p.program.run x) p.outputs = bits := by
    rw [hx]
    exact (cyclic_fresh_record_label_spec q n s ω hn hs).2.2
  have hf : List.ofFn r = bits.take n := by
    have hlist : List.ofFn r = (phaseReadWires (p.program.run x) p.outputs).take n := by
      apply List.ext_get
      · simp only [List.length_ofFn,phaseReadWires,List.length_map,List.length_take]
        exact (min_eq_left (show n ≤ p.outputs.length from cyclic_label_y_le hn hs)).symm
      · intro j hj₁ hj₂
        simp only [List.get_eq_getElem,List.getElem_ofFn,List.getElem_take,phaseReadWires,List.getElem_map]
        rfl
    rwa [hopen] at hlist
  have hb : binomialBitValue bits < q := cyclic_record_label_lt n s ω
  have hbval : binomialBitValue bits = a.val := by
    have he := congrArg ZMod.val (cyclic_record_label_value n s ω hn hs : (binomialBitValue bits : ZMod q) = a)
    rw [ZMod.val_natCast] at he
    change binomialBitValue bits % q = a.val at he
    rwa [Nat.mod_eq_of_lt hb] at he
  have hval : booleanWordLSBValue n r = a.val := by
    rw [← cyclic_register_list_value, hf, binomial_bit_take_exact bits n (hb.trans_le hq), hbval]
  have he : r = cyclicResidueBits n a := by
    apply cyclic_lsb_injective n
    rw [hval,cyclic_residue_bits_value hq]
  intro j
  rw [hv j,hy j,Bool.false_xor]
  exact congrFun he j

end Qatlib.Papers.AbelianStabil95.AbelianStabil.QFTAlgorithm
