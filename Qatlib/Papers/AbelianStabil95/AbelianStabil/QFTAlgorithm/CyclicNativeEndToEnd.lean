/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AbelianStabil95.AbelianStabil.QFTAlgorithm.CyclicPlacedPreparation
public import Qatlib.Papers.AbelianStabil95.AbelianStabil.QFTAlgorithm.CyclicSuperposition

@[expose] public section

/-!
# Equation (25) on the shared physical register

[Kitaev1995], Section 5. The source binary copies and addressed
Tq word are followed by the reversed adjoint of the native
label reader. The full-register error bound includes the n-bit
label and every work register. The preparation's count is still
an addressed count, including a source binary copy as one instruction.
-/

set_option autoImplicit false
set_option warningAsError true

noncomputable section

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.CircuitLang.QueryWords
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Papers.AbelianStabil95.AbelianStabil.QFTAlgorithm
open Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout
open scoped BigOperators

namespace Qatlib.Papers.AbelianStabil95.AbelianStabil.QFTAlgorithm

/-- Reverse a word and take the adjoint of each of its matrices.
The cyclic words use no query and evaluate at the identity oracle. -/
def cyclicWordAdjoint {I : Type} : Circuit I → Circuit I
  | [] => []
  | .gate g :: xs => cyclicWordAdjoint xs ++ [.gate gᴴ]
  | .query :: xs => cyclicWordAdjoint xs ++ [.query]

/-- At the identity oracle the reversed word implements the exact adjoint. -/
theorem cyclic_word_adjoint_denote {I : Type} [Fintype I] [DecidableEq I] (C : Circuit I) :
    Denote 1 (cyclicWordAdjoint C) = (Denote 1 C)ᴴ := by
  induction C with
  | nil => simp [cyclicWordAdjoint,denote_nil]
  | cons g gs ih =>
    cases g
    · simp [cyclicWordAdjoint,denote_append,denote_gate,denote_nil,ih,Matrix.conjTranspose_mul]
    · simp [cyclicWordAdjoint,denote_append,denote_query,denote_nil,ih]

/-- Reversing the physical word changes neither resource count. -/
theorem cyclic_word_adjoint_counts {I : Type} (C : Circuit I) :
    QueryCount (cyclicWordAdjoint C) = QueryCount C ∧
      GateCount (cyclicWordAdjoint C) = GateCount C := by
  induction C with
  | nil => exact ⟨rfl,rfl⟩
  | cons g gs ih =>
    cases g <;> simp [cyclicWordAdjoint,queryCount_append,gateCount_append,
      QueryCount,GateCount,ih.1,ih.2]

/-- The initialized physical state with a fixed source label is linear in its data input. -/
def cyclicNativeInputLinear {q n s w N : ℕ} [NeZero q] (L : CyclicNativeLayout q n s w N)
    (a : ZMod q) : QState (ZMod q) →ₗ[ℂ] QState (Reg N) where
  toFun v := ∑ i, v i • Ket (cyclicNativeBasis L ((i,fun _ _ => false),a))
  map_add' v u := by simp only [Pi.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' c v := by simp only [Pi.smul_apply,RingHom.id_apply,smul_eq_mul,smul_smul,Finset.smul_sum]

/-- The linear embedding is precisely the clean state of the native reader. -/
theorem cyclic_native_input_linear_eq {q n s w N : ℕ} [NeZero q] (L : CyclicNativeLayout q n s w N)
    (v : QState (ZMod q)) (a : ZMod q) :
    cyclicNativeInputLinear L a v = cyclicNativeInitial L v a :=
  (cyclic_native_initial_basis L v a).symm

/-- The actual reverse word erases the matching Fourier label with
the same full-register error as forward label writing. -/
theorem cyclic_native_reverse_error {q n s w N : ℕ} [NeZero q] (L : CyclicNativeLayout q n s w N)
    (C : Circuit (Reg N)) (hC : IsUnitaryCircuit C)
    (v : QState (ZMod q)) (a : ZMod q) :
    ∑ i, ‖Run 1 (cyclicWordAdjoint C) (cyclicNativeInitial L v a) i -
      cyclicNativeInitial L v 0 i‖^2 =
    ∑ i, ‖Run 1 C (cyclicNativeInitial L v 0) i - cyclicNativeInitial L v a i‖^2 := by
  simp only [run_denote,cyclic_word_adjoint_denote]
  exact coherent_readout_inverse_error_sq _ (denote_unitary _ (Submonoid.one_mem _) hC) _ _

/-- A single actual circuit implements the source Equation (25)
at fixed q. All output and work bits are included in the
squared error on arbitrary coherent data inputs. -/
theorem cyclic_native_eq25 {q n w N : ℕ} [NeZero q] (hn : 0 < n)
    (hq : q ≤ 2^n) (hnw : n ≤ w) (hw : q < 2^w) (ε : ℝ) (hε : 0 < ε) (hε₁ : ε < 1)
    (L : CyclicNativeLayout q n (multiscalePhaseSamples ((2*n-2)+1) ε) w N) :
    let l := (2*n-2)+1
    let s := multiscalePhaseSamples l ε
    ∃ bank : List (ReflectionGate N), reflectionLegal bank ∧
      let C := cyclicNativeReadoutWord bank (cyclicNativeLabelCopy q n s hn
        (cyclic_native_sample_pos n ε hε hε₁) L.decoder)
      let word := cyclicPlacedPrepWord L hnw ++ cyclicWordAdjoint C
      QueryCount word = 0 ∧
      GateCount word ≤ (cyclicPreparedGates q n).length +
        (2*(l*(s+s))*(2304*(1200*w^2+3845*w+1980)+3)+6*cyclicRecordLabelWork q n s+n) ∧
      ∀ v : QState (ZMod q),
        ∑ i, ‖Run 1 word (cyclicNativeInitial L v 0) i -
          cyclicNativeInitial L (cyclicFourierMatrix q *ᵥ v) 0 i‖^2 ≤
          (q : ℝ)*(2*ε)*(∑ a, ‖v a‖^2) := by
  let l := (2*n-2)+1
  let s := multiscalePhaseSamples l ε
  let hs := cyclic_native_sample_pos n ε hε hε₁
  obtain ⟨B,hB,hCu,hCq,hCg,hr⟩ := cyclic_native_fourier_readout hn hq hw ε hε hε₁ L
  let C := cyclicNativeReadoutWord B (cyclicNativeLabelCopy q n s hn hs L.decoder)
  let P := cyclicPlacedPrepWord L hnw
  let W := P ++ cyclicWordAdjoint C
  obtain ⟨hPq,hPg⟩ := cyclic_placed_prep_resources L hnw
  change QueryCount P = 0 at hPq
  change GateCount P = (cyclicPreparedGates q n).length at hPg
  change QueryCount C = 0 at hCq
  change GateCount C ≤ 2*(l*(s+s))*(2304*(1200*w^2+3845*w+1980)+3)+6*cyclicRecordLabelWork q n s+n at hCg
  have hW : W = cyclicPlacedPrepWord L hnw ++ cyclicWordAdjoint C := rfl
  refine ⟨B,hB,?_,?_,?_⟩
  · change QueryCount (P ++ cyclicWordAdjoint C) = 0
    rw [queryCount_append,(cyclic_word_adjoint_counts C).1,hPq,hCq]
  · change GateCount (P ++ cyclicWordAdjoint C) ≤ _
    rw [gateCount_append,(cyclic_word_adjoint_counts C).2,hPg]
    exact Nat.add_le_add_left hCg _
  · intro v
    let G := cyclicNativeInputLinear L (0 : ZMod q)
    let A := (Denote 1 W).mulVecLin.comp G
    let F := G.comp (cyclicFourierMatrix q).mulVecLin
    have hb (a : ZMod q) : ∑ i, ‖A (Ket a) i - F (Ket a) i‖^2 ≤ 2*ε := by
      let φ := fun j => cyclicFourierMatrix q j a
      have hF : cyclicFourierMatrix q *ᵥ Ket a = φ := characterQFT_mulVec_ket _ _
      change ∑ i, ‖((Denote 1 W) *ᵥ G (Ket a)) i -
        G (cyclicFourierMatrix q *ᵥ Ket a) i‖^2 ≤ 2*ε
      rw [show G (Ket a) = cyclicNativeInitial L (Ket a) 0 from cyclic_native_input_linear_eq L _ _,
        hF,show G φ = cyclicNativeInitial L φ 0 from cyclic_native_input_linear_eq L _ _]
      change ∑ i, ‖ApplyGate (Denote 1 W) (cyclicNativeInitial L (Ket a) 0) i -
        cyclicNativeInitial L φ 0 i‖^2 ≤ 2*ε
      rw [← run_denote,hW,run_append,cyclic_placed_prep_on_ket L hnw hq a]
      exact (cyclic_native_reverse_error L C hCu φ a).trans_le (hr a)
    have hA : A v = ∑ a, v a • A (Ket a) := calc
      _ = A (∑ a, v a • Ket a) := congrArg A (state_ket_expansion v)
      _ = _ := by simp only [map_sum,map_smul]
    have hF : F v = ∑ a, v a • F (Ket a) := calc
      _ = F (∑ a, v a • Ket a) := congrArg F (state_ket_expansion v)
      _ = _ := by simp only [map_sum,map_smul]
    have hb' (a : ZMod q) : ∑ i, ‖(1 *ᵥ A (Ket a)) i - F (Ket a) i‖^2 ≤ 2*ε := by
      rw [Matrix.one_mulVec]
      exact hb a
    change ∑ i, ‖Run 1 W (cyclicNativeInitial L v 0) i -
      cyclicNativeInitial L (cyclicFourierMatrix q *ᵥ v) 0 i‖^2 ≤ _
    rw [run_denote,← cyclic_native_input_linear_eq L v 0,
      ← cyclic_native_input_linear_eq L (cyclicFourierMatrix q *ᵥ v) 0]
    change ∑ i, ‖A v i - F v i‖^2 ≤ _
    rw [hA,hF]
    simpa only [Matrix.one_mulVec,ZMod.card] using
      matrix_superposition_error_sq 1 (fun a => A (Ket a)) (fun a => F (Ket a)) v (2*ε) hb'

end Qatlib.Papers.AbelianStabil95.AbelianStabil.QFTAlgorithm
