/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AbelianStabil95.AbelianStabil.QFTAlgorithm.CyclicFullPreparation
public import Qatlib.Papers.AbelianStabil95.AbelianStabil.QFTAlgorithm.CyclicNativeFourierReadout

@[expose] public section

/-!
# Placing the Fourier preparation on the native reader's addresses

[Kitaev1995], Section 5, Equation (25). The two binary registers
are the low data wires X and the exact reader label wires Y.
Every wire outside X and Y is a spectator of the preparation.
-/

set_option autoImplicit false
set_option warningAsError true

noncomputable section

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.CircuitLang.QueryWords
open Qatlib.Concepts.HspRecovery.ReductionCore
open Qatlib.Concepts.MatrixAccess.RitzPipeline
open Qatlib.Papers.AbelianStabil95.AbelianStabil.QFTAlgorithm
open Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout
open scoped BigOperators Classical

namespace Qatlib.Papers.AbelianStabil95.AbelianStabil.QFTAlgorithm

/-- Numerical binary addresses expressed in the little-endian reader convention. -/
def cyclicPrepBitEquiv (n : ℕ) : PrefixIndex n ≃ Reg n :=
  (bitVecEquiv n).symm.trans (Equiv.arrowCongr (Fin.revPerm (n := n)) (Equiv.refl Bool))

/-- The preparation and reader encode each cyclic residue with the same bits. -/
theorem cyclic_prep_bit_residue {q n : ℕ} [NeZero q] (hq : q ≤ 2^n) (a : ZMod q) :
    cyclicPrepBitEquiv n (cyclicAddress hq a) = cyclicResidueBits n a := by
  funext i
  change (bitVecEquiv n).symm (cyclicAddress hq a) (Fin.rev i) =
    (bitVecEquiv n).symm ⟨a.val%2^n,_⟩ (Fin.rev i)
  have h : (⟨a.val%2^n,Nat.mod_lt _ (by positivity)⟩ : PrefixIndex n) = cyclicAddress hq a :=
    Fin.ext (Nat.mod_eq_of_lt (a.val_lt.trans_le hq))
  rw [h]

/-- The X or Y address in the actual native readout layout. -/
def cyclicPrepWires {q n s w N : ℕ} (L : CyclicNativeLayout q n s w N) (hnw : n ≤ w) :
    Fin n ⊕ Fin n ↪ Fin N where
  toFun
    | .inl j => L.data ⟨j.val,by have := j.isLt; omega⟩
    | .inr j => L.decoder (Fin.natAdd (cyclicFreshRecordLabel q n s).size j)
  inj' := by
    intro x y h
    cases x with
    | inl x =>
      cases y with
      | inl y =>
        have hz := congrArg (fun i : Fin (w+Native.addWork w+w) => i.val) (L.data.injective h)
        exact congrArg Sum.inl (Fin.ext hz)
      | inr y => exact (L.disjoint _ _ h).elim
    | inr x =>
      cases y with
      | inl y => exact (L.disjoint _ _ h.symm).elim
      | inr y =>
        have hz := congrArg Fin.val (L.decoder.injective h)
        change (cyclicFreshRecordLabel q n s).size+x.val = (cyclicFreshRecordLabel q n s).size+y.val at hz
        exact congrArg Sum.inr (Fin.ext (by omega))

/-- The addresses outside the active set. -/
abbrev CyclicSpectators {A : Type} {N : ℕ} (e : A ↪ Fin N) :=
  {j : Fin N // ¬∃ i, e i = j}

/-- Selected and spectator wires together enumerate the physical register. -/
def cyclicScatter {A : Type} {N : ℕ} (e : A ↪ Fin N) :
    ((A → Bool) × (CyclicSpectators e → Bool)) ≃ Reg N where
  toFun x i := if h : ∃ j, e j = i then x.1 (Classical.choose h) else x.2 ⟨i,h⟩
  invFun x := (fun i => x (e i), fun j => x j.1)
  left_inv := by
    intro x
    apply Prod.ext
    · funext i
      have hi : ∃ j, e j = e i := ⟨i,rfl⟩
      change (if h : ∃ j, e j = e i then x.1 (Classical.choose h) else x.2 ⟨e i,h⟩) = x.1 i
      rw [dite_eq_left hi, e.injective (Classical.choose_spec hi)]
    · funext i
      exact dite_eq_right i.2
  right_inv := by
    intro x
    funext j
    change (if h : ∃ i, e i = j then x (e (Classical.choose h)) else x j) = x j
    split_ifs with h
    · rw [Classical.choose_spec h]
    · rfl

/-- At an active address, scattering reads the chosen local wire. -/
theorem cyclic_scatter_active {A : Type} {N : ℕ} (e : A ↪ Fin N)
    (x : A → Bool) (t : CyclicSpectators e → Bool) (i : A) :
    cyclicScatter e (x,t) (e i) = x i :=
  congrFun (congrArg Prod.fst ((cyclicScatter e).left_inv (x,t))) i

/-- At a spectator address, scattering reads the spectator bit. -/
theorem cyclic_scatter_other {A : Type} {N : ℕ} (e : A ↪ Fin N)
    (x : A → Bool) (t : CyclicSpectators e → Bool) (j : CyclicSpectators e) :
    cyclicScatter e (x,t) j.1 = t j :=
  congrFun (congrArg Prod.snd ((cyclicScatter e).left_inv (x,t))) j

/-- The exact source binary pair and its spectators share one physical basis. -/
def cyclicPrepPlaceEquiv {q n s w N : ℕ} (L : CyclicNativeLayout q n s w N) (hnw : n ≤ w) :
    ((PrefixIndex n × PrefixIndex n) × (CyclicSpectators (cyclicPrepWires L hnw) → Bool)) ≃ Reg N :=
  (Equiv.prodCongr ((Equiv.prodCongr (cyclicPrepBitEquiv n) (cyclicPrepBitEquiv n)).trans
    (Equiv.sumArrowEquivProdArrow (Fin n) (Fin n) Bool).symm) (Equiv.refl _)).trans
      (cyclicScatter (cyclicPrepWires L hnw))

/-- In a clean record, the placed two-register source basis is exactly
the same basis used by the native reader, including arithmetic work bits. -/
theorem cyclic_prep_place_basis {q n s w N : ℕ} [NeZero q] (L : CyclicNativeLayout q n s w N)
    (hnw : n ≤ w) (hq : q ≤ 2^n) (a b : ZMod q) :
    cyclicPrepPlaceEquiv L hnw ((cyclicAddress hq a,cyclicAddress hq b),fun _ => false) =
      cyclicNativeBasis L ((a,fun _ _ => false),b) := by
  let e := cyclicPrepWires L hnw
  let p := cyclicFreshRecordLabel q n s
  let d := cyclicCleanData w a
  let c := cyclicLocalRecord n s (fun _ _ => false) b
  let x : Fin n ⊕ Fin n → Bool := Sum.elim (cyclicResidueBits n a) (cyclicResidueBits n b)
  have hw : q ≤ 2^w := hq.trans (Nat.pow_le_pow_right (by decide) hnw)
  have hwide : cyclicResidueBits w a = Guarded.extend n w (cyclicResidueBits n a) := by
    apply Bits.lsb_injective w
    rw [Guarded.extend_value n w hnw,cyclic_residue_bits_value hw,cyclic_residue_bits_value hq]
  have hdat (j : Fin (w+Native.addWork w+w)) :
      d j = if hj : j.val < n then cyclicResidueBits n a ⟨j.val,hj⟩ else false := by
    unfold d cyclicCleanData booleanDAGInput
    rw [hwide]
    by_cases hj : j.val < n
    · have hj' : j.val < w := hj.trans_le hnw
      simp [hj,hj',Guarded.extend]
    · by_cases hj' : j.val < w
      · simp [hj,hj',Guarded.extend]
      · simp [hj,hj']
  have hdec (j : Fin (p.size+n)) (hj : j.val < p.size) : c j = false := by
    have he : j = (⟨j.val,hj⟩ : Fin p.size).castAdd n := Fin.ext rfl
    refine (congrArg c he).trans ?_
    unfold c cyclicLocalRecord
    rw [Fin.addCases_left]
    split_ifs <;> rfl
  have hslot (j : Fin (p.size+n)) (hj : p.size ≤ j.val) :
      ∃ k : Fin n, j = Fin.natAdd p.size k := by
    refine ⟨⟨j.val-p.size,by have := j.isLt; omega⟩,Fin.ext ?_⟩
    change j.val = p.size+(j.val-p.size)
    omega
  have hscatter : cyclicPrepPlaceEquiv L hnw
        ((cyclicAddress hq a,cyclicAddress hq b),fun _ => false) =
      cyclicScatter e (x,fun _ => false) := by
    change cyclicScatter e (Sum.elim (cyclicPrepBitEquiv n (cyclicAddress hq a))
      (cyclicPrepBitEquiv n (cyclicAddress hq b)),fun _ => false) = _
    rw [cyclic_prep_bit_residue,cyclic_prep_bit_residue]
  rw [hscatter]
  change cyclicScatter e (x,fun _ => false) = wireContextExtend L.data (wireContextExtend L.decoder (fun _ => false) c) d
  funext i
  by_cases he : ∃ j, e j = i
  · obtain ⟨j,rfl⟩ := he
    rw [cyclic_scatter_active]
    cases j with
    | inl j =>
      let k : Fin (w+Native.addWork w+w) := ⟨j.val,by have := j.isLt; omega⟩
      change cyclicResidueBits n a j =
        wireContextExtend L.data (wireContextExtend L.decoder (fun _ => false) c) d (L.data k)
      rw [(wire_context_extend _ N L.data _).1,hdat]
      have hk : k.val < n := j.isLt
      rw [dite_eq_left hk]
    | inr j =>
      let k := Fin.natAdd p.size j
      have ho : ¬ ∃ z, L.data z = L.decoder k := fun ⟨z,he⟩ => L.disjoint z k he
      change cyclicResidueBits n b j =
        wireContextExtend L.data (wireContextExtend L.decoder (fun _ => false) c) d (L.decoder k)
      rw [(wire_context_extend _ N L.data _).2.1 _ _ ho,(wire_context_extend _ N L.decoder _).1]
      exact (cyclic_local_record_label n s _ b j).symm
  · rw [show cyclicScatter e (x,fun _ => false) i = false from cyclic_scatter_other e x _ ⟨i,he⟩]
    by_cases hd : ∃ j, L.data j = i
    · obtain ⟨j,rfl⟩ := hd
      rw [(wire_context_extend _ N L.data _).1,hdat]
      have hn : ¬ j.val < n := by
        intro hj
        exact he ⟨.inl ⟨j.val,hj⟩,congrArg L.data (Fin.ext rfl)⟩
      rw [dite_eq_right hn]
    · rw [(wire_context_extend _ N L.data _).2.1 _ _ hd]
      by_cases hdec' : ∃ j, L.decoder j = i
      · obtain ⟨j,rfl⟩ := hdec'
        rw [(wire_context_extend _ N L.decoder _).1]
        apply (hdec j ?_).symm
        by_contra! hj
        obtain ⟨k,rfl⟩ := hslot j hj
        exact he ⟨.inr k,rfl⟩
      · exact ((wire_context_extend _ N L.decoder (fun _ => false)).2.1 c i hdec').symm

end Qatlib.Papers.AbelianStabil95.AbelianStabil.QFTAlgorithm
