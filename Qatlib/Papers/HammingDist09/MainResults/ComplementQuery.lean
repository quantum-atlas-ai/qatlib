/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.HammingDist09.MainResults.AlgorithmA
public import Qatlib.Foundations.Information.States.PureStateMath.BornBridge.RepresentationBridge
public import Qatlib.Concepts.Linear.Spectrum.SpectralFilter.PhaseReadout.CountedPhaseReflection
import Qatlib.Concepts.Circuit.Gates.GateVocabulary.GateVocab.CircuitRelabel

/-!
# One-query learning of the complement class

[MeyerPommersheim2009], §4, states that when the word length is one modulo four,
Algorithm A can identify the unknown word up to complementation. We use the representative
whose first bit is zero. Fixing the leading query bit to zero makes the original bit oracle act
like the even-length oracle on the remaining bits. The lifted circuit makes one query to
the original oracle and measures the representative with probability one.
-/

@[expose] public section

set_option autoImplicit false

open Matrix
open Qatlib.Papers.HammingDist09.MainResults
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge (relabelState relabelGate applyGate_relabelGate)
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.QueryWordCore.QueryMachinery
open Qatlib.Concepts.QspSimulation.Achievability (WellFormedAdjointCircuit)
open Qatlib.Concepts.SpectralFilter.PhaseReadout (phaseLiftWord phaseLiftStep
  phaseLiftWord_counts phaseLiftWord_wellFormed)

namespace Qatlib.Papers.HammingDist09.MainResults

/-- The word in the given complement pair whose first bit is zero. -/
def complementRepresentative {m : ℕ} (a : Word (m + 1)) : Word (m + 1) :=
  if a 0 = 0 then a else compl a

/-- The chosen representative belongs to the given complement pair. -/
theorem complementRepresentative_mem {m : ℕ} (a : Word (m + 1)) :
    complementRepresentative a = a ∨ complementRepresentative a = compl a := by
  unfold complementRepresentative
  split_ifs <;> simp

/-- The chosen representative has first bit zero. -/
theorem complementRepresentative_zero {m : ℕ} (a : Word (m + 1)) :
    complementRepresentative a 0 = 0 := by
  unfold complementRepresentative
  split_ifs with h
  · exact h
  · rcases zmod2_eq_zero_or_one (a 0) with hzero | hone
    · exact (h hzero).elim
    · change a 0 + 1 = 0
      rw [hone]
      exact zmod2_add_self 1

/-- When the length is one modulo four, the representative defines the original concept. -/
theorem complementRepresentative_concept {m : ℕ} (hmod : (m + 1) % 4 = 1)
    (a : Word (m + 1)) : concept (complementRepresentative a) = concept a := by
  rcases complementRepresentative_mem a with h | h
  · rw [h]
  · rw [h, concept_compl hmod]

/-- Identify the original oracle's basis with a leading bit, the remaining query bits, and the
answer bit. -/
def leadingBitBasis (m : ℕ) : (ZMod 2 × (Word m × Bool)) ≃ (Word (m + 1) × Bool) :=
  (Equiv.prodAssoc (ZMod 2) (Word m) Bool).symm.trans
    ((Fin.consEquiv (fun _ : Fin (m + 1) => ZMod 2)).prodCongr (Equiv.refl Bool))

/-- Embed a state of the shorter query and answer registers with leading query bit fixed at zero. -/
noncomputable def fixedHeadState {m : ℕ} (ψ : QState (Word m × Bool)) :
    QState (Word (m + 1) × Bool) :=
  relabelState (leadingBitBasis m) (TensorState (Ket (0 : ZMod 2)) ψ)

private theorem fixedHeadState_apply {m : ℕ} (ψ : QState (Word m × Bool))
    (x : Word (m + 1)) (b : Bool) :
    fixedHeadState ψ (x, b) = if x 0 = 0 then ψ (Fin.tail x, b) else 0 := by
  change (if x 0 = 0 then 1 else 0) * ψ (Fin.tail x, b) = _
  split_ifs <;> simp

/-- Extend a gate of the shorter query and answer registers by identity on the first query bit. -/
noncomputable def fixedHeadGate {m : ℕ} (U : Matrix (Word m × Bool) (Word m × Bool) ℂ) :
    Matrix (Word (m + 1) × Bool) (Word (m + 1) × Bool) ℂ :=
  relabelGate (leadingBitBasis m) (TensorGate (1 : Matrix (ZMod 2) (ZMod 2) ℂ) U)

private theorem applyGate_fixedHeadGate {m : ℕ}
    (U : Matrix (Word m × Bool) (Word m × Bool) ℂ) (ψ : QState (Word m × Bool)) :
    ApplyGate (fixedHeadGate U) (fixedHeadState ψ) = fixedHeadState (ApplyGate U ψ) := by
  simp only [fixedHeadGate, fixedHeadState, applyGate_relabelGate, applyGate_tensorGate,
    applyGate_one]

private theorem oracleBit_eq_of_concept_eq {n : ℕ} {a a' : Word n}
    (h : concept a = concept a') : distanceBit a = distanceBit a' := by
  funext x
  have ha : b1 (dist a x) < 2 := Nat.mod_lt _ (by decide)
  have ha' : b1 (dist a' x) < 2 := Nat.mod_lt _ (by decide)
  have hval := congrArg ZMod.val (congrFun h x)
  simp only [concept, ZMod.val_natCast, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt ha'] at hval
  simp [distanceBit, hval]

private theorem distanceBit_fixed_head {m : ℕ} {a x : Word (m + 1)}
    (ha : a 0 = 0) (hx : x 0 = 0) : distanceBit a x = distanceBit (Fin.tail a) (Fin.tail x) := by
  have hd : Qatlib.Papers.HammingDist09.MainResults.dist a x =
      Qatlib.Papers.HammingDist09.MainResults.dist (Fin.tail a) (Fin.tail x) := by
    unfold Qatlib.Papers.HammingDist09.MainResults.dist
    rw [Fin.sum_univ_succ]
    simp [ha, hx, Fin.tail]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : a i.succ = x i.succ <;> simp [hi]
  exact congrArg (fun d => decide (b1 d = 1)) hd

/-- The original oracle, acting on the full query register restricted to leading bit zero,
intertwines the shorter oracle for the tail of the chosen representative. -/
theorem applyGate_originalOracle_fixedHead {m : ℕ} (hmod : (m + 1) % 4 = 1)
    (a : Word (m + 1)) (ψ : QState (Word m × Bool)) :
    ApplyGate (BitOracleOn (distanceBit a)) (fixedHeadState ψ) =
      fixedHeadState
        (ApplyGate (BitOracleOn (distanceBit (Fin.tail (complementRepresentative a)))) ψ) := by
  have horacle := oracleBit_eq_of_concept_eq (complementRepresentative_concept hmod a)
  rw [← horacle]
  funext p
  obtain ⟨x, b⟩ := p
  rw [applyGate_bitOracleOn]
  simp only [BitFlip, fixedHeadState_apply]
  split_ifs with hx
  · rw [applyGate_bitOracleOn]
    simp only [BitFlip, distanceBit_fixed_head (complementRepresentative_zero a) hx]
  · rfl

/-- Algorithm A on the tail of the query with the first query wire left fixed. Its query
instruction is evaluated with the original full-register oracle. -/
noncomputable def complementHammingWord (m : ℕ) : List (AdjointStep (Word (m + 1) × Bool)) :=
  phaseLiftWord fixedHeadGate (hammingWord m)

/-- For length one modulo four, the lifted word consists of unitary gates and the query. -/
theorem complementHammingWord_wellFormed {m : ℕ} (hmod : (m + 1) % 4 = 1) :
    WellFormedAdjointCircuit (complementHammingWord m) := by
  have heven : Even m := ⟨m / 2, by omega⟩
  apply phaseLiftWord_wellFormed fixedHeadGate _ (hammingWord_wellFormed heven)
  intro U hU
  exact (Qatlib.Concepts.GateVocabulary.GateVocab.relabelGate_mem_unitaryGroup _ _).2
    (tensorGate_unitary (Submonoid.one_mem _) hU)

/-- The lifted word uses the original oracle exactly once. -/
theorem complementHammingWord_queryCount (m : ℕ) :
    adjointQueryCount (complementHammingWord m) = 1 :=
  (phaseLiftWord_counts fixedHeadGate (hammingWord m)).1.trans (hammingWord_queryCount m)

private theorem bitOracleOn_conjTranspose {I : Type*} [Fintype I] [DecidableEq I]
    (f : I → Bool) : (BitOracleOn f)ᴴ = BitOracleOn f :=
  permMatrix_conjTranspose (bitFlip_involutive f)

private theorem evaluate_fixedHead {m : ℕ} (hmod : (m + 1) % 4 = 1)
    (a : Word (m + 1)) (cs : List (AdjointStep (Word m × Bool))) (ψ : QState (Word m × Bool)) :
    ApplyGate (evaluate (BitOracleOn (distanceBit a)) (phaseLiftWord fixedHeadGate cs))
        (fixedHeadState ψ) =
      fixedHeadState
        (ApplyGate (evaluate (BitOracleOn (distanceBit (Fin.tail (complementRepresentative a))))
          cs) ψ) := by
  induction cs with
  | nil => simp [phaseLiftWord, evaluate, applyGate_one]
  | cons c cs ih =>
    cases c <;> simp only [phaseLiftWord, List.map_cons, phaseLiftStep, evaluate,
      instructionMatrix, applyGate_mul] at ih ⊢
    · rw [ih, applyGate_fixedHeadGate]
    · rw [ih, applyGate_originalOracle_fixedHead hmod]
    · rw [ih, bitOracleOn_conjTranspose, bitOracleOn_conjTranspose,
        applyGate_originalOracle_fixedHead hmod]

private theorem word_eq_iff_head_tail {m : ℕ} (x r : Word (m + 1)) :
    x = r ↔ x 0 = r 0 ∧ Fin.tail x = Fin.tail r := by
  constructor
  · rintro rfl
    exact ⟨rfl, rfl⟩
  · rintro ⟨h0, ht⟩
    apply (Fin.consEquiv (fun _ : Fin (m + 1) => ZMod 2)).symm.injective
    exact Prod.ext h0 ht

private theorem fixedHeadState_ket {m : ℕ} :
    fixedHeadState (Ket ((0 : Word m), false)) = Ket ((0 : Word (m + 1)), false) := by
  funext p
  obtain ⟨x, b⟩ := p
  have htailZero : Fin.tail (0 : Word (m + 1)) = (0 : Word m) := rfl
  simp only [fixedHeadState_apply, Ket, Prod.mk.injEq, word_eq_iff_head_tail x (0 : Word (m + 1))]
  by_cases h : x 0 = 0 <;> simp [h, htailZero]

private theorem fixedHeadState_tensorState_ket {m : ℕ} (r : Word (m + 1)) (hr : r 0 = 0)
    (z : ℂ) (φ : QState Bool) :
    fixedHeadState (TensorState (z • Ket (Fin.tail r)) φ) = TensorState (z • Ket r) φ := by
  funext p
  obtain ⟨x, b⟩ := p
  simp only [fixedHeadState_apply, TensorState, Pi.smul_apply, smul_eq_mul, Ket,
    word_eq_iff_head_tail x r, hr]
  by_cases h : x 0 = 0 <;> simp [h]

/-- The circuit with one original oracle query outputs the first-bit-zero representative
of the hidden word's complement class, up to phase, with the answer qubit in the minus state. -/
theorem complementHammingWord_recovers {m : ℕ} (hmod : (m + 1) % 4 = 1) (a : Word (m + 1)) :
    ApplyGate (evaluate (BitOracleOn (distanceBit a)) (complementHammingWord m))
      (Ket ((0 : Word (m + 1)), false)) =
        TensorState (((-1 : ℂ) ^ b1 (wt (Fin.tail (complementRepresentative a)))) •
          Ket (complementRepresentative a)) Minus := by
  have heven : Even m := ⟨m / 2, by omega⟩
  rw [← fixedHeadState_ket, complementHammingWord, evaluate_fixedHead hmod,
    hammingWord_recovers heven]
  exact fixedHeadState_tensorState_ket _ (complementRepresentative_zero a) _ _

/-- Measuring the full query register succeeds with probability one in recovering the
first-bit-zero representative of the hidden complement class. -/
theorem complementHammingWord_success {m : ℕ} (hmod : (m + 1) % 4 = 1) (a : Word (m + 1)) :
    MeasureProb
      (ApplyGate (evaluate (BitOracleOn (distanceBit a)) (complementHammingWord m))
        (Ket ((0 : Word (m + 1)), false))) ({complementRepresentative a} ×ˢ Finset.univ) = 1 := by
  rw [complementHammingWord_recovers hmod, measureProb_tensorState_left normalized_minus]
  simp [MeasureProb, BornProb, Ket, norm_pow]

end Qatlib.Papers.HammingDist09.MainResults
