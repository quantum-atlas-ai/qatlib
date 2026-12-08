/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AbelianStabil95.AbelianStabil.QFTAlgorithm.CyclicNativeLayout
public import Qatlib.Papers.AbelianStabil95.AbelianStabil.QFTAlgorithm.CyclicReadoutFromBank

@[expose] public section

/-!
# Native fixed-modulus Fourier label readout

[Kitaev1995], Section 5, Theorem 2 and Equation (23). A native
trial bank computes the whole source record. The placed label
word writes its n-bit residue to Y and the adjoint bank
uncomputes the trials. The physical Euclidean error includes
every workspace bit.
-/

set_option autoImplicit false
set_option warningAsError true

noncomputable section

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.CircuitLang.QueryWords
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.HspRecovery.KitaevReadout
open Qatlib.Concepts.HspRecovery.ReductionCore
open Qatlib.Concepts.MatrixAccess.RitzPipeline
open Qatlib.Papers.AbelianStabil95.AbelianStabil.QFTAlgorithm
open Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout
open scoped BigOperators

namespace Qatlib.Papers.AbelianStabil95.AbelianStabil.QFTAlgorithm

/-- A concrete shared register places the decoder first and
the disjoint translation work and data block second. -/
def cyclicNativeLayoutDefault (q n s w : ℕ) :
    CyclicNativeLayout q n s w ((cyclicFreshRecordLabel q n s).size+n+(w+Native.addWork w+w)) where
  data := Fin.natAddEmb _
  decoder := Fin.castAddEmb _
  disjoint := fun i j he => by
    have h := congrArg Fin.val he
    change (cyclicFreshRecordLabel q n s).size+n+i.val = j.val at h
    omega

/-- Any selected label function joins each record with exactly
its assigned label computational ket. -/
private theorem cyclic_basis_state_function_label {R A J : Type} [Fintype R] [Fintype A]
    [DecidableEq A] [DecidableEq J] (e : (R × A) ↪ J) (f : R → A) (v : QState R) :
    cyclicBasisState e (fun x => v x.1 * Ket (f x.1) x.2) =
      ∑ r, v r • Ket (e (r,f r)) := by
  unfold cyclicBasisState
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro r _
  rw [Finset.sum_eq_single (f r)]
  · simp [Qatlib.Foundations.PureStateMath.Ket]
  · intro b _ hb
    simp [Qatlib.Foundations.PureStateMath.Ket,hb]
  · simp

/-- The native bank state before reading uses the same data
and label amplitudes as the original partial readout. -/
def cyclicNativeInitial {q n s w N : ℕ} [NeZero q] (L : CyclicNativeLayout q n s w N)
    (v : QState (ZMod q)) (a : ZMod q) : QState (Reg N) :=
  cyclicNativeBankProduct L.data L.record (wireContextExtend L.decoder (fun _ => false)
    (cyclicLocalRecord n s (fun _ _ => false) a)) v (fun _ => Ket false)

/-- Every source record address is zero in the initial
state, in addition to the clean arithmetic workspace. -/
theorem cyclic_native_initial_basis {q n s w N : ℕ} [NeZero q] (L : CyclicNativeLayout q n s w N)
    (v : QState (ZMod q)) (a : ZMod q) :
    cyclicNativeInitial L v a =
      ∑ i, v i • Ket (cyclicNativeBasis L ((i,fun _ _ => false),a)) := by
  let T := TrialPosition ((2*n-2)+1) s
  let b₀ : T → Bool := fun _ => false
  unfold cyclicNativeInitial cyclicNativeBankProduct
  rw [Finset.sum_eq_single b₀]
  · apply Finset.sum_congr rfl
    intro i _
    have hprod : (∏ j : T, Qatlib.Foundations.PureStateMath.Ket false (b₀ j)) = 1 := by
      simp [b₀,Qatlib.Foundations.PureStateMath.Ket]
    rw [hprod,mul_one,cyclic_native_basis_bank L i a (fun _ _ => false)]
  · intro b _ hb
    obtain ⟨t,ht⟩ : ∃ t, b t ≠ false := by
      by_contra! h
      exact hb (funext h)
    have he : (∏ j : TrialPosition ((2*n-2)+1) s, Qatlib.Foundations.PureStateMath.Ket false (b j)) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ t)
      simp [Qatlib.Foundations.PureStateMath.Ket,ht]
    apply Finset.sum_eq_zero
    intro i _
    change (v i*(∏ j : TrialPosition ((2*n-2)+1) s,
      Qatlib.Foundations.PureStateMath.Ket false (b j))) • _ = _
    rw [he,mul_zero,zero_smul]
  · simp

/-- At the output of the native bank the actual record amplitudes
are the original coherent source amplitudes with the chosen Y label. -/
private theorem cyclic_native_recorded {q n s w N : ℕ} [NeZero q] (L : CyclicNativeLayout q n s w N)
    (hw : q ≤ 2^w) (hq : q ≤ 2^n) (v : QState (ZMod q)) (a : ZMod q) (φ : ℝ)
    (heig : permMatrix (Equiv.addRight (1 : ZMod q)) *ᵥ v = eigenPhase φ • v) :
    cyclicNativeBankProduct L.data L.record (wireContextExtend L.decoder (fun _ => false)
      (cyclicLocalRecord n s (fun _ _ => false) a)) v (coherentTrialBitState φ) =
    cyclicBasisState (cyclicNativeBasisEmbedding L hw hq)
      (TensorState (cyclicCoherentTrialRecord (permMatrix (Equiv.addRight (1 : ZMod q)))
        ((2*n-2)+1) s v) (Ket a)) := by
  let l := (2*n-2)+1
  let V := cyclicCoherentTrialRecord (permMatrix (Equiv.addRight (1 : ZMod q))) l s v
  let E := cyclicNativeBasisEmbedding L hw hq
  let F := cyclicTrialRecordEquiv l s
  change _ = cyclicBasisState E (fun x => V x.1*Ket a x.2)
  rw [cyclic_basis_state_function_label E (fun _ => a),Fintype.sum_prod_type,Finset.sum_comm]
  unfold cyclicNativeBankProduct
  rw [← F.symm.sum_comp]
  apply Finset.sum_congr rfl
  intro ω _
  apply Finset.sum_congr rfl
  intro i _
  change (v i*(∏ t : TrialPosition l s, coherentTrialBitState φ t (ω t.1 t.2))) •
    Ket (wireContextExtend L.data (cyclicBankContext L.record (wireContextExtend L.decoder (fun _ => false)
      (cyclicLocalRecord n s (fun _ _ => false) a)) (fun t => ω t.1 t.2)) (cyclicCleanData w i)) =
    V (i,ω) • Ket (cyclicNativeBasis L ((i,ω),a))
  rw [← cyclic_native_basis_bank L i a ω]
  congr 1
  change _ = cyclicCoherentTrialRecord _ l s v (i,ω)
  rw [cyclic_coherent_trial_record_factor _ _ _ _ _ heig,Fintype.prod_prod_type,mul_comm]
  rfl

/-- Acting on all coherent record amplitudes, the actual
placed word agrees with the original clean-label permutation. -/
private theorem cyclic_native_copy_state {q n s w N : ℕ} [NeZero q] (L : CyclicNativeLayout q n s w N)
    (hn : 0 < n) (hs : 0 < s) (hw : q ≤ 2^w) (hq : q ≤ 2^n)
    (v : QState (ZMod q × MultiscalePhaseRecord ((2*n-2)+1) s)) :
    let E := cyclicNativeBasisEmbedding L hw hq
    let f := fun b : ZMod q × MultiscalePhaseRecord ((2*n-2)+1) s => cyclicLabelWithDefault q n s b.2
    Run 1 (cyclicNativeLabelCopy q n s hn hs L.decoder)
      (cyclicBasisState E (TensorState v (Ket (0 : ZMod q)))) =
    cyclicBasisState E (permMatrix (recordLabelPermutation f) *ᵥ TensorState v (Ket (0 : ZMod q))) := by
  let E := cyclicNativeBasisEmbedding L hw hq
  let C := cyclicNativeLabelCopy q n s hn hs L.decoder
  let f := fun b : ZMod q × MultiscalePhaseRecord ((2*n-2)+1) s => cyclicLabelWithDefault q n s b.2
  change Run 1 C (cyclicBasisState E (fun x => v x.1*Ket (0 : ZMod q) x.2)) =
    cyclicBasisState E (permMatrix (recordLabelPermutation f) *ᵥ TensorState v (Ket (0 : ZMod q)))
  rw [record_label_copy_on_zero, cyclic_basis_state_function_label E f,
    cyclic_basis_state_function_label E (fun _ => (0 : ZMod q)),run_denote]
  change (Denote 1 C) *ᵥ (∑ b, v b • Ket (E (b,0))) = _
  simp only [Matrix.mulVec_sum,Matrix.mulVec_smul]
  apply Finset.sum_congr rfl
  rintro ⟨x,ω⟩ _
  have h := cyclic_native_copy_basis L hn hs hq x ω
  rw [run_denote] at h
  exact congrArg (fun z : QState (Reg N) => v (x,ω) • z) h

/-- There is at least one trial at each scale for the source precision. -/
theorem cyclic_native_sample_pos (n : ℕ) (ε : ℝ) (hε : 0 < ε) (hε₁ : ε < 1) :
    0 < multiscalePhaseSamples ((2*n-2)+1) ε := by
  let l := (2*n-2)+1
  have hl : (1 : ℝ) ≤ l := by
    exact_mod_cast (show 1 ≤ l by dsimp only [l]; omega)
  have hl0 : (0 : ℝ) < l := by linarith
  have hsmall : ε/(l : ℝ) < 4 := (div_lt_iff₀ hl0).mpr (by linarith)
  have harg : 1 < 4/(ε/(l : ℝ)) := (lt_div_iff₀ (div_pos hε hl0)).mpr (by simpa using hsmall)
  have hsin : 0 < Real.sin (Real.pi*(1/16)) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  unfold multiscalePhaseSamples
  exact Nat.ceil_pos.mpr (div_pos (mul_pos (by norm_num) (Real.log_pos harg)) (sq_pos_of_pos hsin))

/-- A fixed-modulus native Qq reads the Fourier label on the
actual n-bit Y register. It uses the native addressed trial
word, the placed native copy and the actual adjoint trial word.
The error includes the full physical state and all workspace. -/
theorem cyclic_native_fourier_readout {q n w N : ℕ} [NeZero q] (hn : 0 < n)
    (hq : q ≤ 2^n) (hw : q < 2^w) (ε : ℝ) (hε : 0 < ε) (hε₁ : ε < 1)
    (L : CyclicNativeLayout q n (multiscalePhaseSamples ((2*n-2)+1) ε) w N) :
    let l := (2*n-2)+1
    let s := multiscalePhaseSamples l ε
    ∃ bank : List (ReflectionGate N), reflectionLegal bank ∧
      let word := cyclicNativeReadoutWord bank (cyclicNativeLabelCopy q n s hn
        (cyclic_native_sample_pos n ε hε hε₁) L.decoder)
      IsUnitaryCircuit word ∧ QueryCount word = 0 ∧ GateCount word ≤ 2*(l*(s+s))*(2304*(1200*w^2+3845*w+1980)+3)+6*cyclicRecordLabelWork q n s+n ∧
      ∀ a : ZMod q,
        let v := fun i => characterQFT (ZMod q) (AddChar.zmodAddEquiv (n := q)).toEquiv i a
        ∑ x, ‖Run 1 word (cyclicNativeInitial L v 0) x - cyclicNativeInitial L v a x‖^2 ≤ 2*ε := by
  let l := (2*n-2)+1
  let s := multiscalePhaseSamples l ε
  let pos : List (TrialPosition l s) := Finset.univ.toList
  have hs : 0 < s := cyclic_native_sample_pos n ε hε hε₁
  obtain ⟨B,hB,hBc,hBr⟩ := cyclic_native_bank_word hw L.data L.record
    (fun i t => L.disjoint i _) pos (Finset.nodup_toList _)
  let C := cyclicNativeLabelCopy q n s hn hs L.decoder
  obtain ⟨hCu,hCq,hCc⟩ := cyclic_native_label_copy_resources q n s hn hs L.decoder
  obtain ⟨hu,hquery,hcost⟩ := cyclic_native_readout_resources B hB C hCu
  refine ⟨B,hB,hu,hquery.trans hCq,?_,?_⟩
  · have hplen : pos.length = l*(s+s) := by
      simp [pos,Fintype.card_prod]
    rw [hplen] at hBc
    rw [hcost]
    change GateCount C ≤ 6*cyclicRecordLabelWork q n s+n at hCc
    calc
      _ ≤ 2*((l*(s+s))*(2304*(1200*w^2+3845*w+1980)+3))+(6*cyclicRecordLabelWork q n s+n) :=
        Nat.add_le_add (Nat.mul_le_mul_left 2 hBc) hCc
      _ = _ := by ring
  · intro a
    let v : QState (ZMod q) := fun i => characterQFT (ZMod q) (AddChar.zmodAddEquiv (n := q)).toEquiv i a
    let U := permMatrix (Equiv.addRight (1 : ZMod q))
    let φ := (cyclicCanonicalPhase a : ℝ)
    let V := cyclicCoherentTrialRecord U l s v
    let E := cyclicNativeBasisEmbedding L hw.le hq
    have heig : U *ᵥ v = eigenPhase φ • v := cyclic_canonical_phase_eigenstate a
    have hb (y : ZMod q) : Run 1 (reflectionCompile B) (cyclicNativeInitial L v y) =
        cyclicBasisState E (TensorState V (Ket y)) := by
      unfold cyclicNativeInitial
      rw [hBr _ v φ heig _ (fun _ _ => rfl)]
      simp only [pos,Finset.mem_toList,Finset.mem_univ,ite_true]
      exact cyclic_native_recorded L hw.le hq v y φ heig
    change ∑ x, ‖Run 1 (cyclicNativeReadoutWord B C) (cyclicNativeInitial L v 0) x -
      cyclicNativeInitial L v a x‖^2 ≤ 2*ε
    rw [cyclic_native_readout_error_sq B hB C,hb 0,hb a,
      cyclic_native_copy_state L hn hs hw.le hq V,cyclic_basis_state_distance_sq]
    exact cyclic_source_record_copy_error n hn hq a ε hε hε₁

end Qatlib.Papers.AbelianStabil95.AbelianStabil.QFTAlgorithm
