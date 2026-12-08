/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AbelianStabil95.AbelianStabil.QFTAlgorithm.CyclicNativeTrialBank
public import Qatlib.Papers.AbelianStabil95.AbelianStabil.QFTAlgorithm.CyclicNativeCopyContext
public import Qatlib.Papers.AbelianStabil95.AbelianStabil.QFTAlgorithm.CyclicNativeReadout

@[expose] public section

/-!
# A shared physical layout for the cyclic Fourier reader

[Kitaev1995], Section 5, Equation (23). The trial bank and label
copy share exactly the compact source record addresses. The n
source Y bits lie at the end of the decoder block. The modular
translation has its own disjoint data and work addresses.
-/

set_option autoImplicit false
set_option warningAsError true

noncomputable section

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.CircuitLang.QueryWords
open Qatlib.Concepts.HspRecovery.ReductionCore
open Qatlib.Concepts.MatrixAccess.RitzPipeline
open Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout
open scoped BigOperators

namespace Qatlib.Papers.AbelianStabil95.AbelianStabil.QFTAlgorithm

/-- The disjoint physical addresses used by the data and the decoder. -/
structure CyclicNativeLayout (q n s w N : ℕ) where
  data : Fin (w+Native.addWork w+w) ↪ Fin N
  decoder : Fin ((cyclicFreshRecordLabel q n s).size+n) ↪ Fin N
  disjoint : ∀ i j, data i ≠ decoder j

/-- The first part of the decoder block is the compact trial record. -/
abbrev CyclicRecordCount (n s : ℕ) := ((2*n-2)+1)*(s+s)

/-- Every compact record bit is inside its assigned decoder block. -/
theorem cyclic_record_fits (q n s : ℕ) :
    CyclicRecordCount n s ≤ (cyclicFreshRecordLabel q n s).size+n :=
  (cyclicFreshRecordLabel q n s).program.bound.trans (Nat.le_add_right _ _)

/-- The compact trial positions are precisely those used by the native C word. -/
def CyclicNativeLayout.record {q n s w N : ℕ} (L : CyclicNativeLayout q n s w N) :
    TrialPosition ((2*n-2)+1) s ↪ Fin N where
  toFun t := L.decoder ((phaseTrialRecordAddress _ _ t.1 t.2).castLE (cyclic_record_fits q n s))
  inj' := fun {x y} h => by
    have he := L.decoder.injective h
    have hv := congrArg (fun i : Fin ((cyclicFreshRecordLabel q n s).size+n) => i.val) he
    exact finProdFinEquiv.injective (Fin.ext hv)

/-- The decoder register has its compact record, clean scratch
and exactly the n data-bearing coordinates of the source label. -/
def cyclicLocalRecord {q : ℕ} (n s : ℕ) (ω : MultiscalePhaseRecord ((2*n-2)+1) s)
    (a : ZMod q) : Reg ((cyclicFreshRecordLabel q n s).size+n) :=
  let p := cyclicFreshRecordLabel q n s
  Fin.addCases (fun i : Fin p.size =>
    if h : i.val < CyclicRecordCount n s then phaseTrialRecordReg ω ⟨i.val,h⟩ else false)
    (cyclicResidueBits n a)

/-- Compact record coordinates read the source bit directly. -/
theorem cyclic_local_record_at {q : ℕ} (n s : ℕ) (ω : MultiscalePhaseRecord ((2*n-2)+1) s)
    (a : ZMod q) (j : Fin (CyclicRecordCount n s)) :
    cyclicLocalRecord n s ω a (j.castLE (cyclic_record_fits q n s)) = phaseTrialRecordReg ω j := by
  let p := cyclicFreshRecordLabel q n s
  have he : j.castLE (cyclic_record_fits q n s) = (j.castLE p.program.bound).castAdd n := Fin.ext rfl
  rw [he]
  unfold cyclicLocalRecord
  rw [Fin.addCases_left]
  exact dite_eq_left j.isLt

/-- Scratch wires between the record and label start at zero. -/
theorem cyclic_local_record_work {q : ℕ} (n s : ℕ) (ω : MultiscalePhaseRecord ((2*n-2)+1) s)
    (a : ZMod q) (j : Fin ((cyclicFreshRecordLabel q n s).size+n))
    (hj : CyclicRecordCount n s ≤ j.val) (hp : j.val < (cyclicFreshRecordLabel q n s).size) :
    cyclicLocalRecord n s ω a j = false := by
  let p := cyclicFreshRecordLabel q n s
  have he : j = (⟨j.val,hp⟩ : Fin p.size).castAdd n := Fin.ext rfl
  rw [he]
  unfold cyclicLocalRecord
  rw [Fin.addCases_left]
  exact dite_eq_right (Nat.not_lt_of_le hj)

/-- The final n coordinates are exactly the source Y bits. -/
theorem cyclic_local_record_label {q : ℕ} (n s : ℕ) (ω : MultiscalePhaseRecord ((2*n-2)+1) s)
    (a : ZMod q) (j : Fin n) :
    cyclicLocalRecord n s ω a (Fin.natAdd (cyclicFreshRecordLabel q n s).size j) = cyclicResidueBits n a j := by
  unfold cyclicLocalRecord
  exact Fin.addCases_right _

/-- The cyclic zero residue is the clean all-zero Y word. -/
theorem cyclic_residue_bits_zero {q n : ℕ} [NeZero q] (hq : q ≤ 2^n) :
    cyclicResidueBits n (0 : ZMod q) = fun _ => false := by
  apply cyclic_lsb_injective n
  rw [cyclic_residue_bits_value hq, ZMod.val_zero]
  simp [boolean_word_lsb_value]

/-- Filling two disjoint wire blocks can be done in either order. -/
private theorem cyclic_disjoint_extend {a b N : ℕ} (e : Fin a ↪ Fin N) (f : Fin b ↪ Fin N)
    (hd : ∀ i j, e i ≠ f j) (s : Reg N) (x : Reg a) (y : Reg b) :
    wireContextExtend e (wireContextExtend f s y) x =
      wireContextExtend f (wireContextExtend e s x) y := by
  funext i
  by_cases he : ∃ j, e j = i
  · obtain ⟨j,rfl⟩ := he
    have hf : ¬ ∃ k, f k = e j := fun ⟨k,h⟩ => hd j k h.symm
    rw [(wire_context_extend a N e _).1, (wire_context_extend b N f _).2.1 _ _ hf,
      (wire_context_extend a N e _).1]
  · by_cases hf : ∃ j, f j = i
    · obtain ⟨j,rfl⟩ := hf
      rw [(wire_context_extend a N e _).2.1 _ _ he,(wire_context_extend b N f _).1,
        (wire_context_extend b N f _).1]
    · rw [(wire_context_extend a N e _).2.1 _ _ he,(wire_context_extend b N f _).2.1 _ _ hf,
        (wire_context_extend b N f _).2.1 _ _ hf,(wire_context_extend a N e _).2.1 _ _ he]

/-- Place the record and label next to the clean arithmetic data block. -/
def cyclicNativeBasis {q n s w N : ℕ} (L : CyclicNativeLayout q n s w N)
    (z : (ZMod q × MultiscalePhaseRecord ((2*n-2)+1) s) × ZMod q) : Reg N :=
  wireContextExtend L.data (wireContextExtend L.decoder (fun _ => false)
    (cyclicLocalRecord n s z.1.2 z.2)) (cyclicCleanData w z.1.1)

/-- The product-state layout and the local decoder layout agree on
every possible record and initial label. -/
theorem cyclic_native_basis_bank {q n s w N : ℕ} (L : CyclicNativeLayout q n s w N)
    (x a : ZMod q) (ω : MultiscalePhaseRecord ((2*n-2)+1) s) :
    cyclicNativeBasis L ((x,ω),a) =
      wireContextExtend L.data (cyclicBankContext L.record (wireContextExtend L.decoder (fun _ => false)
        (cyclicLocalRecord n s (fun _ _ => false) a)) (fun t => ω t.1 t.2)) (cyclicCleanData w x) := by
  unfold cyclicNativeBasis
  apply congrArg (fun z : Reg N => wireContextExtend L.data z (cyclicCleanData w x))
  funext i
  by_cases h : ∃ t, L.record t = i
  · obtain ⟨⟨j,k⟩,rfl⟩ := h
    have hb := L.record.injective.extend_apply (fun t : TrialPosition ((2*n-2)+1) s => ω t.1 t.2)
      (wireContextExtend L.decoder (fun _ => false) (cyclicLocalRecord n s (fun _ _ => false) a)) (j,k)
    change _ = Function.extend L.record _ _ (L.record (j,k))
    rw [hb]
    change wireContextExtend L.decoder (fun _ => false) (cyclicLocalRecord n s ω a)
      (L.decoder ((phaseTrialRecordAddress _ _ j k).castLE (cyclic_record_fits q n s))) = _
    rw [(wire_context_extend _ N L.decoder _).1,cyclic_local_record_at,phase_trial_record_reg_read]
  · rw [show cyclicBankContext L.record _ (fun t => ω t.1 t.2) i = _ from Function.extend_apply' _ _ i h]
    by_cases hd : ∃ j, L.decoder j = i
    · obtain ⟨j,rfl⟩ := hd
      rw [(wire_context_extend _ N L.decoder _).1,(wire_context_extend _ N L.decoder _).1]
      have hj : CyclicRecordCount n s ≤ j.val := by
        by_contra! hn
        let t := (finProdFinEquiv (m := ((2*n-2)+1)) (n := s+s)).symm ⟨j.val,hn⟩
        apply h
        refine ⟨t,congrArg L.decoder (Fin.ext ?_)⟩
        exact congrArg (fun z : Fin (CyclicRecordCount n s) => z.val)
          ((finProdFinEquiv (m := ((2*n-2)+1)) (n := s+s)).apply_symm_apply ⟨j.val,hn⟩)
      by_cases hp : j.val < (cyclicFreshRecordLabel q n s).size
      · rw [cyclic_local_record_work n s ω a j hj hp,cyclic_local_record_work n s _ a j hj hp]
      · let b : Fin n := ⟨j.val-(cyclicFreshRecordLabel q n s).size,by have := j.isLt; omega⟩
        have he : j = Fin.natAdd (cyclicFreshRecordLabel q n s).size b := by
          apply Fin.ext
          change j.val = _ + (j.val-_)
          omega
        rw [he,cyclic_local_record_label,cyclic_local_record_label]
    · rw [(wire_context_extend _ N L.decoder _).2.1 _ _ hd,
        (wire_context_extend _ N L.decoder _).2.1 _ _ hd]

/-- Each valid data, trial record and label tuple has a distinct physical basis register. -/
def cyclicNativeBasisEmbedding {q n s w N : ℕ} [NeZero q] (L : CyclicNativeLayout q n s w N)
    (hw : q ≤ 2^w) (hn : q ≤ 2^n) :
    ((ZMod q × MultiscalePhaseRecord ((2*n-2)+1) s) × ZMod q) ↪ Reg N where
  toFun := cyclicNativeBasis L
  inj' := by
    rintro ⟨⟨x,ω⟩,a⟩ ⟨⟨y,ζ⟩,b⟩ h
    unfold cyclicNativeBasis at h
    have hd : cyclicCleanData w x = cyclicCleanData w y := by
      funext i
      have hi := congrFun h (L.data i)
      rw [(wire_context_extend _ N L.data _).1,(wire_context_extend _ N L.data _).1] at hi
      exact hi
    have hx : x = y := by
      apply (cyclicResidueRegister hw).injective
      funext i
      change cyclicResidueBits w x i = cyclicResidueBits w y i
      let j : Fin (w+Native.addWork w+w) := ⟨i.val,by have := i.isLt; omega⟩
      have hi := congrFun hd j
      change booleanDAGInput w (Native.addWork w) w (cyclicResidueBits w x) (fun _ => false) j =
        booleanDAGInput w (Native.addWork w) w (cyclicResidueBits w y) (fun _ => false) j at hi
      simpa only [booleanDAGInput,j,dite_eq_left i.isLt] using hi
    have hr : cyclicLocalRecord n s ω a = cyclicLocalRecord n s ζ b := by
      funext j
      have hout : ¬ ∃ i, L.data i = L.decoder j := fun ⟨i,he⟩ => L.disjoint i j he
      have hi := congrFun h (L.decoder j)
      rw [(wire_context_extend _ N L.data _).2.1 _ _ hout,
        (wire_context_extend _ N L.data _).2.1 _ _ hout,
        (wire_context_extend _ N L.decoder _).1,(wire_context_extend _ N L.decoder _).1] at hi
      exact hi
    have ha : a = b := by
      apply (cyclicResidueRegister hn).injective
      funext j
      have hi := congrFun hr (Fin.natAdd (cyclicFreshRecordLabel q n s).size j)
      simp only [cyclic_local_record_label] at hi
      exact hi
    have hω : ω = ζ := by
      funext j k
      have hi := congrFun hr ((phaseTrialRecordAddress _ _ j k).castLE (cyclic_record_fits q n s))
      rw [cyclic_local_record_at,cyclic_local_record_at,phase_trial_record_reg_read,
        phase_trial_record_reg_read] at hi
      exact hi
    exact Prod.ext (Prod.ext hx hω) ha

/-- In the shared register, C writes exactly the binary label belonging
to its current record and restores the data and scratch. -/
theorem cyclic_native_copy_basis {q n s w N : ℕ} [NeZero q] (L : CyclicNativeLayout q n s w N)
    (hn : 0 < n) (hs : 0 < s) (hq : q ≤ 2^n)
    (x : ZMod q) (ω : MultiscalePhaseRecord ((2*n-2)+1) s) :
    Run 1 (cyclicNativeLabelCopy q n s hn hs L.decoder) (Ket (cyclicNativeBasis L ((x,ω),0))) =
      Ket (cyclicNativeBasis L ((x,ω),cyclicLabelWithDefault q n s ω)) := by
  let p := cyclicFreshRecordLabel q n s
  let v := cyclicLocalRecord n s ω (0 : ZMod q)
  let u := wireContextExtend L.data (fun _ => false) (cyclicCleanData w x)
  obtain ⟨y,hy,hkeep,hwrite⟩ := cyclic_native_label_copy_on_ket n s hn hs hq L.decoder u ω v
    (fun j hj hk => cyclic_local_record_work n s ω 0 j hj hk)
    (fun j => cyclic_local_record_at n s ω 0 j)
    (fun j => by
      change cyclicLocalRecord n s ω (0 : ZMod q) (Fin.natAdd p.size j) = false
      rw [cyclic_local_record_label,cyclic_residue_bits_zero hq])
  have hy' : y = cyclicLocalRecord n s ω (cyclicLabelWithDefault q n s ω) := by
    funext j
    refine Fin.addCases (m := p.size) (n := n) (motive := fun j => y j = _) ?_ ?_ j
    · intro i
      have hi := hkeep (i.castAdd n) i.isLt
      change y (i.castAdd n) = cyclicLocalRecord n s ω (0 : ZMod q) (i.castAdd n) at hi
      rw [hi]
      simp [cyclicLocalRecord]
    · intro i
      rw [hwrite,cyclic_local_record_label]
  unfold cyclicNativeBasis
  rw [cyclic_disjoint_extend L.data L.decoder L.disjoint,
    cyclic_disjoint_extend L.data L.decoder L.disjoint]
  exact hy.trans (congrArg (fun z => Ket (wireContextExtend L.decoder u z)) hy')

end Qatlib.Papers.AbelianStabil95.AbelianStabil.QFTAlgorithm
