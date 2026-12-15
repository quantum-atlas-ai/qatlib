/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Query.Conversion.GramQueryCore.LowerBoundTools.AlphabetPhaseWordAssemblyQuan
public import Qatlib.Foundations.Information.States.PureStateMath.BornBridge.RepresentationBridge
public import Qatlib.Foundations.Information.States.PureStateMath.Tensor
public import Qatlib.Foundations.Circuit.Words.QueryWordCore.Circuit
public import Qatlib.Concepts.Search.Amplitude.AmplitudeCore.PreparedReadout.PreparedAmplitudeEstimation
public import Qatlib.Concepts.Circuit.Gates.GateVocabulary.GateVocab.CircuitRelabel
public import Qatlib.Papers.AmpEstBrass00.OffGridQPE
public import Qatlib.Papers.DistTesting09.AmpEstimation.OracleState

@[expose] public section

/-!
# Controlled membership phase and exact estimator query budget

The phase gadget in [arXiv:0907.3920v1](https://arxiv.org/pdf/0907.3920v1), Section 2,
charges each forward or inverse distribution-oracle invocation. Its action on a clean
answer register is independent of the unitary extension on the other basis states. Compiling the actual amplitude-estimation
word preserves all readout events. A separate scratch copy of the oracle workspace fills
any remaining budget at the same physical oracle port.
-/

set_option autoImplicit false
set_option warningAsError true

open Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.GramQueryCore.LowerBoundTools
open scoped BigOperators

namespace Qatlib.Papers.DistTesting09.AmpEstimation

variable {S Y : Type} [Fintype S] [Fintype Y] [DecidableEq S] [DecidableEq Y]

/-- The known sign gate flips precisely the controlled marked-answer basis states. -/
def membershipPhase (marked : Y → Bool) :
    Matrix (Bool × S × Y) (Bool × S × Y) ℂ :=
  Matrix.diagonal fun t => if t.1 && marked t.2.2 then -1 else 1

/-- The standard compute, controlled phase, and inverse-compute source word. -/
def membershipPhaseWord (marked : Y → Bool) : SourceWord (Bool × S × Y) :=
  [.inr false, .inl (membershipPhase marked), .inr true]

/-- The known diagonal phase gate is unitary for every marked set. -/
theorem membership_phase_unitary (marked : Y → Bool) :
    membershipPhase (S := S) marked ∈ Matrix.unitaryGroup (Bool × S × Y) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, membershipPhase,
      Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  classical
  ext i j
  by_cases hij : i = j
  · subst j
    simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
    cases hcontrol : i.1 <;> cases hmarked : marked i.2.2 <;> simp_all
  · simp [hij]

/-- The gadget contains one forward and one inverse oracle instruction, with a legal known gate. -/
theorem membership_phase_word_legal_and_calls (marked : Y → Bool) :
    sourceWordLegal (membershipPhaseWord (S := S) marked) ∧
      sourceWordCalls (membershipPhaseWord (S := S) marked) = 2 := by
  constructor
  · intro step hstep
    simp only [membershipPhaseWord, List.mem_cons, List.not_mem_nil, or_false] at hstep
    rcases hstep with rfl | rfl | rfl
    · trivial
    · exact membership_phase_unitary marked
    · trivial
  · rfl

/-- The actual gadget implements the controlled membership sign on every clean source basis
vector, for any unitary extension that computes the stipulated classical sample label. -/
theorem membership_phase_word_on_clean_basis (marked : Y → Bool)
    (sample : S → Y) (zeroLabel : Y)
    (U : Matrix (Bool × S × Y) (Bool × S × Y) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Bool × S × Y) ℂ)
    (hcompute : ∀ b s, ApplyGate U (Ket (b, s, zeroLabel)) = Ket (b, s, sample s))
    (b : Bool) (s : S) :
    ApplyGate (sourceWordMatrix U (membershipPhaseWord marked)) (Ket (b, s, zeroLabel)) =
      (if b && marked (sample s) then (-1 : ℂ) else 1) • Ket (b, s, zeroLabel) := by
  have hword : sourceWordMatrix U (membershipPhaseWord marked) =
      Uᴴ * (membershipPhase marked * U) := by
    simp [sourceWordMatrix, membershipPhaseWord]
  have hphase : ApplyGate (membershipPhase marked) (Ket (b, s, sample s)) =
      (if b && marked (sample s) then (-1 : ℂ) else 1) • Ket (b, s, sample s) := by
    ext i
    rw [ApplyGate, membershipPhase, Matrix.mulVec_diagonal]
    by_cases h : i = (b, s, sample s)
    · subst i
      simp [Ket]
    · simp [Ket, h]
  have hcancel : Uᴴ * U = 1 := by
    simpa only [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose] using hU
  rw [hword, applyGate_mul, applyGate_mul, hcompute, hphase]
  unfold ApplyGate
  rw [Matrix.mulVec_smul]
  rw [← show U *ᵥ Ket (b,s,zeroLabel) = Ket (b,s,sample s) from hcompute b s,
      Matrix.mulVec_mulVec, hcancel, Matrix.one_mulVec]

/-- The source action extends coherently to an arbitrary superposition of control and seed
indices, restoring the answer register to its designated clean label. -/
theorem membership_phase_word_on_superposition (marked : Y → Bool)
    (sample : S → Y) (zeroLabel : Y)
    (U : Matrix (Bool × S × Y) (Bool × S × Y) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Bool × S × Y) ℂ)
    (hcompute : ∀ b s, ApplyGate U (Ket (b, s, zeroLabel)) = Ket (b, s, sample s))
    (ψ : Bool × S → ℂ) :
    ApplyGate (sourceWordMatrix U (membershipPhaseWord marked))
      (∑ i : Bool × S, ψ i • Ket (i.1, i.2, zeroLabel)) =
      ∑ i : Bool × S, (ψ i * (if i.1 && marked (sample i.2) then (-1 : ℂ) else 1)) •
        Ket (i.1, i.2, zeroLabel) := by
  let V := sourceWordMatrix U (membershipPhaseWord marked)
  change V.mulVecLin _ = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul, Matrix.mulVecLin_apply]
  change ψ i • ApplyGate V (Ket (i.1, i.2, zeroLabel)) = _
  rw [membership_phase_word_on_clean_basis marked sample zeroLabel U hU hcompute, smul_smul]

open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Foundations.PureStateMath.BornBridge

/-- Adjoin the clean answer label to an ideal control-and-seed state. -/
noncomputable def cleanState (zeroLabel : Y) (ψ : QState (Bool × S)) : QState (Bool × S × Y) :=
  relabelState (Equiv.prodAssoc Bool S Y) (TensorState ψ (Ket zeroLabel))

/-- The ideal oracle applies the sample membership sign only on the active control branch. -/
def idealMark (marked : Y → Bool) (sample : S → Y) : Matrix (Bool × S) (Bool × S) ℂ :=
  Matrix.diagonal fun i => if i.1 && marked (sample i.2) then -1 else 1

/-- Extend a known control-and-seed gate by identity on the answer register. -/
noncomputable def liftKnown (G : Matrix (Bool × S) (Bool × S) ℂ) :
    Matrix (Bool × S × Y) (Bool × S × Y) ℂ :=
  relabelGate (Equiv.prodAssoc Bool S Y) (TensorGate G (1 : Matrix Y Y ℂ))

/-- Replace each ideal membership call in execution order with the paid source gadget. -/
noncomputable def compileMark (marked : Y → Bool) :
    Circuit (Bool × S) → SourceWord (Bool × S × Y)
  | [] => []
  | .gate G :: rest => [.inl (liftKnown G)] ++ compileMark marked rest
  | .query :: rest => membershipPhaseWord marked ++ compileMark marked rest

/-- The compiled word has two paid source calls per ideal membership query. -/
theorem compile_mark_calls (marked : Y → Bool) (C : Circuit (Bool × S)) :
    sourceWordCalls (compileMark marked C) = 2 * QueryCount C := by
  induction C with
  | nil => rfl
  | cons step rest ih =>
    cases step with
    | gate G =>
      rw [compileMark, sourceWordCalls_append, queryCount_gate, ih]
      exact Nat.zero_add _
    | query =>
      rw [compileMark, sourceWordCalls_append, (membership_phase_word_legal_and_calls
        (S := S) marked).2, queryCount_query, ih]
      omega

/-- Unitary gates stay legal when extended by identity, and the phase gadget is legal. -/
theorem compile_mark_legal (marked : Y → Bool) (C : Circuit (Bool × S))
    (hC : IsUnitaryCircuit C) : sourceWordLegal (compileMark marked C) := by
  induction C with
  | nil => simp [compileMark, sourceWordLegal]
  | cons step rest ih =>
    cases step with
    | gate G =>
      have ⟨hG, hrest⟩ := (isUnitaryCircuit_gate G rest).mp hC
      rw [compileMark]
      refine sourceWordLegal_append _ _ ?_ (ih hrest)
      intro step hstep
      simp only [List.mem_singleton] at hstep
      subst step
      exact Matrix.submatrix_equiv_mem_unitary.mpr
        (tensorGate_unitary hG (Submonoid.one_mem _))
    | query =>
      rw [compileMark]
      exact sourceWordLegal_append _ _ (membership_phase_word_legal_and_calls marked).1
        (ih ((isUnitaryCircuit_query rest).mp hC))

omit [Fintype Y] in
/-- The tensor embedding is the coherent sum of the clean answer basis vectors. -/
private theorem cleanState_sum (zeroLabel : Y) (ψ : QState (Bool × S)) :
    cleanState zeroLabel ψ = ∑ i : Bool × S, ψ i • Ket (i.1, i.2, zeroLabel) := by
  funext p
  obtain ⟨b, s, y⟩ := p
  rw [Finset.sum_apply]
  change ψ (b,s) * Ket zeroLabel y =
    ∑ i : Bool × S, ψ i * Ket (i.1, i.2, zeroLabel) (b,s,y)
  rw [Finset.sum_eq_single (b,s)]
  · by_cases hy : y = zeroLabel <;> simp [Ket, hy]
  · intro i _ hi
    have hindex : (b,s,y) ≠ (i.1,i.2,zeroLabel) := by
      intro h
      exact (Ne.symm hi) (congrArg (fun t : Bool × S × Y => (t.1,t.2.1)) h)
    rw [ket_apply, ite_eq_right hindex, mul_zero]
  · simp

/-- At every circuit step the compiled execution agrees with the ideal execution and
the answer register returns to its designated clean label. -/
theorem compile_mark_run (marked : Y → Bool) (sample : S → Y) (zeroLabel : Y)
    (U : Matrix (Bool × S × Y) (Bool × S × Y) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Bool × S × Y) ℂ)
    (hcompute : ∀ b s, ApplyGate U (Ket (b, s, zeroLabel)) = Ket (b, s, sample s))
    (C : Circuit (Bool × S)) (ψ : QState (Bool × S)) :
    ApplyGate (sourceWordMatrix U (compileMark marked C)) (cleanState zeroLabel ψ) =
      cleanState zeroLabel (Run (idealMark marked sample) C ψ) := by
  induction C generalizing ψ with
  | nil => simp [compileMark, sourceWordMatrix]
  | cons step rest ih =>
    cases step with
    | gate G =>
      rw [compileMark, sourceWordMatrix_append, applyGate_mul, run_gate, ← ih]
      congr 1
      simp only [sourceWordMatrix, List.map_cons, List.map_nil, List.reverse_singleton,
        List.prod_cons, List.prod_nil, mul_one]
      simp only [liftKnown, cleanState, applyGate_relabelGate, applyGate_tensorGate,
        applyGate_one]
    | query =>
      rw [compileMark, sourceWordMatrix_append, applyGate_mul, run_query, ← ih]
      congr 1
      rw [cleanState_sum, membership_phase_word_on_superposition marked sample zeroLabel
        U hU hcompute, cleanState_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [ApplyGate, idealMark, Matrix.mulVec_diagonal, mul_comm]

/-- Every ideal readout event has its original probability in the compiled circuit,
with the answer label marginalized out. -/
theorem compile_mark_readout (marked : Y → Bool) (sample : S → Y) (zeroLabel : Y)
    (U : Matrix (Bool × S × Y) (Bool × S × Y) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Bool × S × Y) ℂ)
    (hcompute : ∀ b s, ApplyGate U (Ket (b, s, zeroLabel)) = Ket (b, s, sample s))
    (C : Circuit (Bool × S)) (ψ : QState (Bool × S)) (event : Finset (Bool × S)) :
    MeasureProb (ApplyGate (sourceWordMatrix U (compileMark marked C)) (cleanState zeroLabel ψ))
      ((event ×ˢ (Finset.univ : Finset Y)).map (Equiv.prodAssoc Bool S Y)) =
      MeasureProb (Run (idealMark marked sample) C ψ) event := by
  rw [compile_mark_run marked sample zeroLabel U hU hcompute, cleanState,
    measureProb_relabelState]
  exact measureProb_tensorState_left (normalized_ket zeroLabel) _ _

open Qatlib.Concepts.AmplitudeCore.PreparedReadout
open Qatlib.Concepts.GateVocabulary.GateVocab
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Foundations.InstrumentCore.Measurement

/-- Place the phase-estimation control before the phase counter while retaining each register. -/
def counterSwap (m : ℕ) : (Fin m × (Bool × S)) ≃ Bool × (Fin m × S) where
  toFun p := (p.2.1, p.1, p.2.2)
  invFun p := (p.2.1, p.1, p.2.2)
  left_inv := by rintro ⟨z,b,s⟩; rfl
  right_inv := by rintro ⟨b,z,s⟩; rfl

omit [Fintype Y] [DecidableEq Y] in
/-- Relabeling the actual amplitude-estimation marking operation yields the ideal diagonal sign
on the control, counter, and seed basis. -/
private theorem mark_counter_swap (m : ℕ) (marked : Y → Bool) (sample : S → Y) :
    let marks : Finset S := Finset.univ.filter (fun s => marked (sample s))
    relabelGate (counterSwap m) (aeControlledGate m (preparedMark marks)) =
      idealMark marked (fun i : Fin m × S => sample i.2) := by
  classical
  dsimp only
  ext p q
  rcases p with ⟨b,z,s⟩
  rcases q with ⟨c,w,t⟩
  simp only [relabelGate, Matrix.reindex_apply, Matrix.submatrix_apply]
  change aeControlledGate m _ (z,b,s) (w,c,t) = _
  rw [aeControlledGate, tensorGate_apply]
  by_cases hzw : z = w
  · subst w
    simp only [Matrix.one_apply_eq, one_mul]
    unfold Qatlib.Concepts.LocalMachine.LocalTransport.controlOracle
      Qatlib.Concepts.BlockEncoding.LCU.select idealMark
    by_cases hbc : b = c
    · subst c
      by_cases hst : s = t
      · subst t
        cases b <;> cases hm : marked (sample s) <;>
          norm_num [preparedMark, Projector, Matrix.sub_apply, hm]
      · cases b <;> simp [preparedMark, Projector, Matrix.sub_apply, Matrix.diagonal, hst]
    · simp [Matrix.diagonal, hbc]
  · simp [Matrix.diagonal, hzw, idealMark]

/-- Replace every marking access in the actual counted amplitude-estimation circuit by its
distribution-oracle word, retaining the probability of any original finite readout event. -/
theorem est_core_word (m : ℕ) (hm : 2 ≤ m)
    (marked : Y → Bool) (sample : S → Y) (zeroLabel : Y)
    (U : Matrix (Bool × (Fin m × S) × Y) (Bool × (Fin m × S) × Y) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Bool × (Fin m × S) × Y) ℂ)
    (hcompute : ∀ b i, ApplyGate U (Ket (b, i, zeroLabel)) =
      Ket (b, i, sample i.2))
    (prep : Matrix S S ℂ) (seed : S) (hprep : prep ∈ Matrix.unitaryGroup S ℂ)
    (ψ : QState (Fin m × (Bool × S))) (event : Finset (Fin m × (Bool × S))) :
    let marks : Finset S := Finset.univ.filter (fun s => marked (sample s))
    let e := counterSwap (S := S) m
    let word := compileMark marked (relabelCircuit e (countedAECircuit m prep seed))
    let output := ApplyGate (sourceWordMatrix U word) (cleanState zeroLabel (relabelState e ψ))
    sourceWordLegal word ∧ sourceWordCalls word = 2 * (m - 1) ∧
      MeasureProb output (((event.map e.toEmbedding) ×ˢ (Finset.univ : Finset Y)).map
          (Equiv.prodAssoc Bool (Fin m × S) Y).toEmbedding) =
        MeasureProb (Run (aeControlledGate m (preparedMark marks)) (countedAECircuit m prep seed) ψ)
          event := by
  dsimp only
  let e := counterSwap (S := S) m
  let C := countedAECircuit m prep seed
  have hrel := relabelCircuit_legality_resources e C
  refine ⟨compile_mark_legal _ _ (hrel.1.mpr ?_), ?_, ?_⟩
  · exact (prepared_ae_expanded_access_and_output m hm prep seed
      (Finset.univ.filter (fun s => marked (sample s))) hprep).2.2.1
  · rw [compile_mark_calls, hrel.2.1, (prepared_ae_access_ledger m (by omega) prep seed).1]
  · rw [compile_mark_readout marked (fun i : Fin m × S => sample i.2) zeroLabel U hU hcompute,
      ← mark_counter_swap m marked sample]
    exact (run_relabelCircuit_readout e _ C ψ event).2

/-- Relayout the untouched control and counter around the original distribution oracle registers. -/
def sourceLayout (m : ℕ) :
    ((Bool × Fin m) × (S × Y)) ≃ Bool × (Fin m × S) × Y where
  toFun p := (p.1.1, (p.1.2, p.2.1), p.2.2)
  invFun p := ((p.1, p.2.1.1), (p.2.1.2, p.2.2))
  left_inv := by rintro ⟨⟨b,z⟩,⟨s,y⟩⟩; rfl
  right_inv := by rintro ⟨b,⟨z,s⟩,y⟩; rfl

/-- Extend the single original Eq. (1) oracle port by identity on the flag and counter. -/
noncomputable def sourcePort (m : ℕ) (O : Matrix (S × Y) (S × Y) ℂ) :
    Matrix (Bool × (Fin m × S) × Y) (Bool × (Fin m × S) × Y) ℂ :=
  relabelGate (sourceLayout m) (TensorGate (1 : Matrix (Bool × Fin m) (Bool × Fin m) ℂ) O)

/-- Adding only spectator registers retains unitarity of the original oracle. -/
theorem source_port_unitary (m : ℕ) (O : Matrix (S × Y) (S × Y) ℂ)
    (hO : O ∈ Matrix.unitaryGroup (S × Y) ℂ) :
    sourcePort m O ∈ Matrix.unitaryGroup (Bool × (Fin m × S) × Y) ℂ :=
  Matrix.submatrix_equiv_mem_unitary.mpr (tensorGate_unitary (Submonoid.one_mem _) hO)

omit [Fintype S] [Fintype Y] in
private theorem relabel_ket {I J : Type} [DecidableEq I] [DecidableEq J]
    (e : I ≃ J) (i : I) : relabelState e (Ket i) = Ket (e i) := by
  funext v
  simp [relabelState, Ket, Equiv.symm_apply_eq]

/-- The enlarged port invokes the given Eq. (1) oracle while keeping the counter and
control values unchanged. -/
theorem source_port_on_basis (m : ℕ) (sample : S → Y) (zeroLabel : Y)
    (O : Matrix (S × Y) (S × Y) ℂ)
    (hcompute : ∀ s, ApplyGate O (Ket (s, zeroLabel)) = Ket (s, sample s))
    (b : Bool) (i : Fin m × S) :
    ApplyGate (sourcePort m O) (Ket (b, i, zeroLabel)) =
      Ket (b, i, sample i.2) := by
  rcases i with ⟨z,s⟩
  have lift (y : Y) : relabelState (sourceLayout (S := S) (Y := Y) m)
      (TensorState (Ket (b,z)) (Ket (s,y))) = Ket (b,(z,s),y) := by
    rw [tensorState_ket_ket, relabel_ket]
    rfl
  rw [sourcePort, ← lift zeroLabel, applyGate_relabelGate, applyGate_tensorGate,
    applyGate_one, hcompute, lift]

variable {I : Type} [Fintype I] [DecidableEq I]

/-- Adjoin an untouched scratch copy to each known gate of a source word. -/
noncomputable def liftScratch (word : SourceWord I) : SourceWord (I × I) :=
  word.map fun
    | .inl G => .inl (TensorGate G (1 : Matrix I I ℂ))
    | .inr adj => .inr adj

/-- Swap the active and scratch registers, query once forward, then swap them back. -/
def scratchBlock : SourceWord (I × I) :=
  [.inl (permMatrix Prod.swap), .inr false, .inl (permMatrix Prod.swap)]

/-- One source word comprising the original algorithm and a prescribed number of
independent follow-up queries to the very same oracle port. -/
noncomputable def padOracleWord (word : SourceWord I) (deficit : ℕ) : SourceWord (I × I) :=
  liftScratch word ++ (List.replicate deficit (scratchBlock (I := I))).flatten

omit [Fintype I] in
private theorem lift_scratch_calls (word : SourceWord I) :
    sourceWordCalls (liftScratch word) = sourceWordCalls word := by
  induction word with
  | nil => rfl
  | cons step rest ih =>
    cases step <;> simp [liftScratch, sourceWordCalls] at ih ⊢ <;> omega

private theorem lift_scratch_matrix (U : Matrix I I ℂ) (word : SourceWord I) :
    sourceWordMatrix (TensorGate U (1 : Matrix I I ℂ)) (liftScratch word) =
      TensorGate (sourceWordMatrix U word) (1 : Matrix I I ℂ) := by
  induction word with
  | nil => simp [liftScratch, sourceWordMatrix, tensorGate_one]
  | cons step rest ih =>
    have hsplit : liftScratch (step :: rest) = liftScratch [step] ++ liftScratch rest := rfl
    rw [hsplit, sourceWordMatrix_append, ih]
    conv_rhs => rw [show step :: rest = [step] ++ rest by rfl, sourceWordMatrix_append]
    cases step with
    | inl G =>
      simp only [liftScratch, sourceWordMatrix, List.map_cons, List.map_nil,
        List.reverse_singleton, List.prod_cons, List.prod_nil, mul_one]
      rw [tensorGate_mul, Matrix.one_mul]
    | inr adj =>
      cases adj <;> simp [liftScratch, sourceWordMatrix, tensorGate_mul,
        tensorGate_conjTranspose]

private theorem lift_scratch_legal (word : SourceWord I) (hword : sourceWordLegal word) :
    sourceWordLegal (liftScratch word) := by
  intro step hs
  unfold liftScratch at hs
  obtain ⟨s, hmember, hstep⟩ := List.mem_map.mp hs
  rw [← hstep]
  cases s with
  | inl G => exact tensorGate_unitary (hword (.inl G) hmember) (Submonoid.one_mem _)
  | inr adj => trivial

private theorem scratch_block_legal : sourceWordLegal (scratchBlock (I := I)) := by
  intro step hs
  simp only [scratchBlock, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact permMatrix_unitary Prod.swap_swap
  · trivial
  · exact permMatrix_unitary Prod.swap_swap

private theorem swap_tensor_apply (ψ φ : QState I) :
    ApplyGate (permMatrix Prod.swap) (TensorState ψ φ) = TensorState φ ψ := by
  funext p
  rcases p with ⟨i,j⟩
  rw [applyGate_permMatrix Prod.swap_swap, tensorState_apply]
  change ψ j * φ i = φ i * ψ j
  exact mul_comm _ _

private theorem scratch_block_run (U : Matrix I I ℂ) (ψ φ : QState I) :
    ApplyGate (sourceWordMatrix (TensorGate U (1 : Matrix I I ℂ)) scratchBlock)
      (TensorState ψ φ) = TensorState ψ (ApplyGate U φ) := by
  simp only [scratchBlock, sourceWordMatrix, List.map_cons, List.map_nil, List.reverse_cons,
    List.reverse_nil, List.nil_append, List.append_assoc, List.prod_append,
    List.prod_cons, List.prod_nil, Bool.false_eq_true, ite_false, mul_one,
    applyGate_mul, swap_tensor_apply, applyGate_tensorGate, applyGate_one]

/-- A single enlarged word uses the same oracle port for the original and padding calls,
and any original readout event retains its probability once the scratch copy is marginalized. -/
theorem pad_word_exact_readout (U : Matrix I I ℂ) (hU : U ∈ Matrix.unitaryGroup I ℂ)
    (word : SourceWord I) (hword : sourceWordLegal word) (ψ φ : QState I)
    (hφ : Normalized φ) (event : Finset I) (deficit : ℕ) :
    let padded := padOracleWord word deficit
    let original := ApplyGate (sourceWordMatrix U word) ψ
    let out := ApplyGate (sourceWordMatrix (TensorGate U (1 : Matrix I I ℂ)) padded)
      (TensorState ψ φ)
    sourceWordLegal padded ∧ sourceWordCalls padded = sourceWordCalls word + deficit ∧
      MeasureProb out (event ×ˢ Finset.univ) = MeasureProb original event := by
  dsimp only
  have hpadding (ψ₀ φ₀ : QState I) (hφ₀ : Normalized φ₀) :
      let pad := (List.replicate deficit (scratchBlock (I := I))).flatten
      sourceWordLegal pad ∧ sourceWordCalls pad = deficit ∧
        MeasureProb (ApplyGate (sourceWordMatrix (TensorGate U (1 : Matrix I I ℂ)) pad)
          (TensorState ψ₀ φ₀)) (event ×ˢ Finset.univ) = MeasureProb ψ₀ event := by
    induction deficit generalizing φ₀ with
    | zero =>
      refine ⟨by simp [sourceWordLegal], rfl, ?_⟩
      simpa only [List.replicate_zero, List.flatten_nil, sourceWordMatrix, List.map_nil,
        List.reverse_nil, List.prod_nil, applyGate_one] using measureProb_tensorState_left hφ₀ ψ₀ event
    | succ n ih =>
      have ⟨hlegal, hcount, hprob⟩ := ih (ApplyGate U φ₀) (normalized_applyGate hU hφ₀)
      have hblock : sourceWordCalls (scratchBlock (I := I)) = 1 := rfl
      simp only [List.replicate_succ, List.flatten_cons]
      refine ⟨sourceWordLegal_append _ _ scratch_block_legal hlegal, ?_, ?_⟩
      · rw [sourceWordCalls_append, hblock, hcount, Nat.add_comm]
      · rwa [sourceWordMatrix_append, applyGate_mul, scratch_block_run]
  have ⟨hlegal, hcount, hprob⟩ := hpadding (ApplyGate (sourceWordMatrix U word) ψ) φ hφ
  refine ⟨sourceWordLegal_append _ _ (lift_scratch_legal word hword) hlegal, ?_, ?_⟩
  · rw [padOracleWord, sourceWordCalls_append, lift_scratch_calls, hcount]
  · rwa [padOracleWord, sourceWordMatrix_append, applyGate_mul, lift_scratch_matrix,
      applyGate_tensorGate, applyGate_one]


/-- The distribution estimator word uses a marking circuit of resolution `m` and
spends the rest of the prescribed `budget` in its independent scratch register. -/
noncomputable def exactEstWord (m budget : ℕ) (marked : Y → Bool)
    (prep : Matrix S S ℂ) (seed : S) :
    SourceWord ((Bool × (Fin m × S) × Y) × (Bool × (Fin m × S) × Y)) :=
  padOracleWord (compileMark marked (relabelCircuit (counterSwap m) (countedAECircuit m prep seed)))
    (budget - 2 * (m - 1))

/-- One legal word carries out the counted estimator and all budget padding, using exactly
the requested number of forward or inverse calls to the original distribution oracle. The
resulting readout probabilities agree with those of the original ideal estimator. -/
theorem exact_est_word_readout (m budget : ℕ) (hm : 2 ≤ m) (hbudget : 2 * (m - 1) ≤ budget)
    (marked : Y → Bool) (sample : S → Y) (zeroLabel : Y)
    (O : Matrix (S × Y) (S × Y) ℂ) (hO : O ∈ Matrix.unitaryGroup (S × Y) ℂ)
    (hcompute : ∀ s, ApplyGate O (Ket (s, zeroLabel)) = Ket (s, sample s))
    (prep : Matrix S S ℂ) (seed : S) (hprep : prep ∈ Matrix.unitaryGroup S ℂ)
    (ψ : QState (Fin m × (Bool × S))) (φ : QState (Bool × (Fin m × S) × Y))
    (hφ : Normalized φ) (event : Finset (Fin m × (Bool × S))) :
    let marks : Finset S := Finset.univ.filter (fun s => marked (sample s))
    let e := counterSwap (S := S) m
    let port := TensorGate (sourcePort m O) (1 : Matrix (Bool × (Fin m × S) × Y) _ ℂ)
    let word := exactEstWord m budget marked prep seed
    let out := ApplyGate (sourceWordMatrix port word)
      (TensorState (cleanState zeroLabel (relabelState e ψ)) φ)
    sourceWordLegal word ∧ sourceWordCalls word = budget ∧
      MeasureProb out
        ((((event.map e.toEmbedding) ×ˢ (Finset.univ : Finset Y)).map
          (Equiv.prodAssoc Bool (Fin m × S) Y).toEmbedding) ×ˢ Finset.univ) =
        MeasureProb (Run (aeControlledGate m (preparedMark marks)) (countedAECircuit m prep seed) ψ)
          event := by
  dsimp only
  have ⟨hlegal, hcount, hread⟩ := est_core_word m hm marked sample zeroLabel (sourcePort m O)
    (source_port_unitary m O hO) (source_port_on_basis m sample zeroLabel O hcompute)
    prep seed hprep ψ event
  have ⟨hpLegal, hpCount, hpRead⟩ := pad_word_exact_readout (sourcePort m O)
    (source_port_unitary m O hO) _ hlegal
    (cleanState zeroLabel (relabelState (counterSwap m) ψ)) φ hφ
    (((event.map (counterSwap m).toEmbedding) ×ˢ (Finset.univ : Finset Y)).map
      (Equiv.prodAssoc Bool (Fin m × S) Y).toEmbedding)
    (budget - 2 * (m - 1))
  refine ⟨hpLegal, ?_, hpRead.trans hread⟩
  rw [exactEstWord, hpCount, hcount, Nat.add_sub_of_le hbudget]

section Confidence

open Qatlib.Concepts.SpectralReadout.OffGridPhaseReadout
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open Qatlib.Papers.AmpEstBrass00.OffGridQPE
open Qatlib.Papers.DistTesting09.AmpEstimation
open scoped Classical

/-- The change in squared sine is bounded by the linear variance term and the squared
displacement. -/
private theorem sin_sq_displacement (θ t : ℝ) :
    |(Real.sin (θ+t))^2-(Real.sin θ)^2| ≤
      2*Real.sqrt ((Real.sin θ)^2*(1-(Real.sin θ)^2))*|t|+t^2 := by
  have hi := Real.sin_sq_add_cos_sq θ
  have ht := Real.abs_sin_le_abs (x := t)
  have hc := Real.abs_cos_le_one t
  have hdiff : |(Real.cos θ)^2-(Real.sin θ)^2| ≤ 1 := by
    apply abs_le.mpr
    constructor <;> nlinarith [sq_nonneg (Real.sin θ),sq_nonneg (Real.cos θ)]
  have he : (Real.sin (θ+t))^2-(Real.sin θ)^2 =
      2*Real.sin θ*Real.cos θ*Real.sin t*Real.cos t+
        ((Real.cos θ)^2-(Real.sin θ)^2)*(Real.sin t)^2 := by
    rw [Real.sin_add]
    nlinarith [Real.sin_sq_add_cos_sq t]
  have hsqrt : Real.sqrt ((Real.sin θ)^2*(1-(Real.sin θ)^2)) = |Real.sin θ*Real.cos θ| := by
    rw [show (Real.sin θ)^2*(1-(Real.sin θ)^2) = (Real.sin θ*Real.cos θ)^2 by
      nlinarith only [hi]]
    exact Real.sqrt_sq_eq_abs _
  rw [hsqrt,he]
  calc
    _ ≤ |2*Real.sin θ*Real.cos θ*Real.sin t*Real.cos t|+
        |((Real.cos θ)^2-(Real.sin θ)^2)*(Real.sin t)^2| := abs_add_le _ _
    _ ≤ 2*|Real.sin θ*Real.cos θ| *|t|+t^2 := by
      simp only [abs_mul,abs_pow,abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      have h1 : 2*|Real.sin θ*Real.cos θ| *|Real.sin t| *|Real.cos t| ≤
          2*|Real.sin θ*Real.cos θ| *|t| := by
        calc
          _ ≤ 2*|Real.sin θ*Real.cos θ| *|t| *1 :=
            mul_le_mul (mul_le_mul_of_nonneg_left ht (by positivity)) hc
              (abs_nonneg _) (by positivity)
          _ = _ := by ring
      have h2 : |(Real.cos θ)^2-(Real.sin θ)^2| *|Real.sin t|^2 ≤ t^2 := by
        calc
          _ ≤ 1*|t|^2 := mul_le_mul hdiff (pow_le_pow_left₀ (abs_nonneg _) ht 2)
            (by positivity) (by norm_num)
          _ = _ := by rw [sq_abs,one_mul]
      simpa only [abs_mul,mul_assoc] using add_le_add h1 h2

/-- Adding an integer multiple of π leaves squared sine unchanged. -/
private theorem sin_sq_integer_shift (t : ℝ) (n : ℤ) :
    (Real.sin (t+(n : ℝ)*Real.pi))^2=(Real.sin t)^2 := by
  rw [Real.sin_add_int_mul_pi,mul_pow]
  have hs : ((-1 : ℝ)^n)^2=1 := by
    rw [← sq_abs,abs_zpow]
    norm_num
  rw [hs,one_mul]

private theorem amplitude_window_error (M : ℕ) (hM : 0 < M) (φ k : ℝ) (z : Fin M)
    (hd : phaseDistance φ ((z.val : ℝ)/(M : ℝ)) ≤ k/(M : ℝ)) :
    let a := (Real.sin (Real.pi*φ))^2
    |aeEstimate M z-a| ≤ 2*Real.pi*k*Real.sqrt (a*(1-a))/(M : ℝ)+
      Real.pi^2*k^2/(M : ℝ)^2 := by
  let c : ℤ := ⌊φ-(z.val : ℝ)/(M : ℝ)+1/2⌋
  let t : ℝ := Real.pi*((z.val : ℝ)/(M : ℝ)-φ+(c : ℝ))
  have hm : 0 < (M : ℝ) := by exact_mod_cast hM
  have he : (Real.sin (Real.pi*φ+t))^2=aeEstimate M z := by
    rw [show Real.pi*φ+t = Real.pi*(z.val : ℝ)/(M : ℝ)+(c : ℝ)*Real.pi by dsimp [t]; ring,
      sin_sq_integer_shift]
    rfl
  have ht : |t|=Real.pi*phaseDistance φ ((z.val : ℝ)/(M : ℝ)) := by
    change |Real.pi*((z.val : ℝ)/(M : ℝ)-φ+(c : ℝ))| =
      Real.pi*|φ-(z.val : ℝ)/(M : ℝ)-(c : ℝ)|
    rw [show Real.pi*((z.val : ℝ)/(M : ℝ)-φ+(c : ℝ)) =
      -Real.pi*(φ-(z.val : ℝ)/(M : ℝ)-(c : ℝ)) by ring,
      abs_mul,abs_neg,abs_of_pos Real.pi_pos]
  have ht' : |t| ≤ Real.pi*k/(M : ℝ) := by
    rw [ht]
    simpa only [mul_div_assoc] using mul_le_mul_of_nonneg_left hd Real.pi_pos.le
  have h := sin_sq_displacement (Real.pi*φ) t
  rw [he] at h
  (try dsimp only)
  calc
    _ ≤ 2*Real.sqrt ((Real.sin (Real.pi*φ))^2*(1-(Real.sin (Real.pi*φ))^2))*|t|+t^2 := h
    _ ≤ 2*Real.sqrt ((Real.sin (Real.pi*φ))^2*(1-(Real.sin (Real.pi*φ))^2))*
        (Real.pi*k/(M : ℝ))+(Real.pi*k/(M : ℝ))^2 := by
      apply add_le_add
      · exact mul_le_mul_of_nonneg_left ht' (by positivity)
      · have hh := pow_le_pow_left₀ (abs_nonneg t) ht' 2
        simpa only [sq_abs] using hh
    _ = _ := by ring

/-- The BHMT phase tail transfers to a squared-sine error event of the same radius. -/
private theorem amplitude_kernel_tail (M : ℕ) (hM : 2 ≤ M) (φ k : ℝ) (hk : 1 < k) :
    let a := (Real.sin (Real.pi*φ))^2
    1 - 1/(2*(k-1)) ≤
      ∑ z ∈ Finset.univ.filter (fun z : Fin M => |aeEstimate M z-a| ≤
        2*Real.pi*k*Real.sqrt (a*(1-a))/(M : ℝ)+Real.pi^2*k^2/(M : ℝ)^2),
        ‖qpeKernel M φ z‖^2 := by
  dsimp only
  apply (offgrid_phase_window_tail M φ (by omega) k hk).trans
  unfold offGridWindowMass
  rw [← Finset.sum_filter]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
    exact amplitude_window_error M (by omega) φ k z hz
  · intro z _ _
    exact sq_nonneg _

variable {I : Type} [Fintype I] [DecidableEq I]

/-- Eq. (5): the same counted amplitude-estimation law satisfies the entire family of
confidence bounds, including endpoint inputs, without changing the circuit as `k` varies. -/
theorem prepared_ae_confidence (M : ℕ) (hM : 2 ≤ M) (A : Matrix I I ℂ)
    (j : I) (S : Finset I) (hA : A ∈ Matrix.unitaryGroup I ℂ) (k : ℝ) (hk : 1 < k) :
    let a := MeasureProb (preparedAAState A j) S
    ∑ z ∈ Finset.univ.filter (fun z : Fin M => |aeEstimate M z-a| ≤
        2*Real.pi*k*Real.sqrt (a*(1-a))/(M : ℝ)+Real.pi^2*k^2/(M : ℝ)^2),
      (aeLaw M A j S hA hM).prob z ≥ 1-1/(2*(k-1)) := by
  let a := MeasureProb (preparedAAState A j) S
  have hgeo := prepared_aa_good_bad_geometry A j S hA
  have ha0 : 0 ≤ a := hgeo.2.2.2.2.1
  have ha1 : a ≤ 1 := hgeo.2.2.2.2.2
  by_cases hzero : a=0
  · have hzero' : MeasureProb (preparedAAState A j) S=0 := hzero
    simp_rw [aeLaw_zero_mass M hM A j S hA hzero]
    have h := amplitude_kernel_tail M hM 0 k hk
    simpa [hzero'] using h
  by_cases hone : a=1
  · have hone' : MeasureProb (preparedAAState A j) S=1 := hone
    simp_rw [aeLaw_one_mass M hM A j S hA hone]
    have h := amplitude_kernel_tail M hM (1/2) k hk
    have hsin : (Real.sin (Real.pi*(1/2)))^2=(1 : ℝ) := by
      rw [mul_one_div, Real.sin_pi_div_two]
      norm_num
    simpa only [hone', hsin] using h
  have ha0' : 0 < a := lt_of_le_of_ne ha0 (Ne.symm hzero)
  have ha1' : a < 1 := lt_of_le_of_ne ha1 hone
  let θ := Real.arcsin (Real.sqrt a)
  have hθ0 : 0 < θ := Real.arcsin_pos.mpr (Real.sqrt_pos.mpr ha0')
  have hroot1 : Real.sqrt a < 1 := by
    simpa only [Real.sqrt_one] using Real.sqrt_lt_sqrt ha0 ha1'
  have hθ1 : θ < Real.pi/2 := Real.arcsin_lt_pi_div_two.mpr hroot1
  have hθa : a=(Real.sin θ)^2 := by
    rw [Real.sin_arcsin (by linarith [Real.sqrt_nonneg a]) hroot1.le]
    exact (Real.sq_sqrt ha0).symm
  have hp : (Real.sin (Real.pi*(θ/Real.pi)))^2=a := by
    rw [show Real.pi*(θ/Real.pi)=θ by field_simp]
    exact hθa.symm
  have hn : (Real.sin (Real.pi*(-θ/Real.pi)))^2=a := by
    rw [show Real.pi*(-θ/Real.pi)=-θ by field_simp,Real.sin_neg,neg_sq]
    exact hθa.symm
  have hlo := amplitude_kernel_tail M hM (θ/Real.pi) k hk
  have hhi := amplitude_kernel_tail M hM (-θ/Real.pi) k hk
  dsimp only at hlo hhi
  rw [hp] at hlo
  rw [hn] at hhi
  simp_rw [prepared_ae_two_phase_distribution M hM A j S hA θ hθ0 hθ1 hθa]
  rw [← Finset.sum_div, Finset.sum_add_distrib]
  linarith

/-- A single numerical constant suffices to convert the window at resolution
`budget / 2` to the two forms of Eq. (4), for a positive requested failure probability. -/
theorem budget_radius_le_error (budget : ℕ) (hB : 4 ≤ budget)
    (a δ ω : ℝ) (ha : 0 ≤ a) (hδ : 0 < δ) (hω : 0 < ω)
    (hωh : ω ≤ 1/2)
    (hb1 : 48 * Real.sqrt a / (ω * δ) ≤ (budget : ℝ))
    (hb2 : 48 / (ω * Real.sqrt δ) ≤ (budget : ℝ)) :
    let m : ℝ := ((budget / 2 : ℕ) : ℝ)
    let k : ℝ := 1 + 1 / (2 * ω)
    2 * Real.pi * k * Real.sqrt (a * (1-a)) / m + Real.pi^2*k^2/m^2 ≤ δ := by
  let m : ℝ := ((budget / 2 : ℕ) : ℝ)
  let k : ℝ := 1 + 1 / (2 * ω)
  let x := Real.pi * k / m
  have hm : 0 < m := by
    dsimp [m]
    exact_mod_cast (show 0 < budget / 2 by omega)
  have hb : 0 < (budget : ℝ) := by exact_mod_cast (show 0 < budget by omega)
  have hscale : (budget : ℝ) ≤ 3 * m := by
    dsimp [m]
    exact_mod_cast (show budget ≤ 3 * (budget / 2) by omega)
  have hk : 0 ≤ k := by dsimp [k]; positivity
  have hu : k ≤ 1/ω := by
    dsimp [k]
    apply (le_div_iff₀ hω).mpr
    have hc : 1/(2*ω)*ω = (1/2 : ℝ) := by field_simp
    rw [add_mul, one_mul, hc]
    linarith
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hxBound : x ≤ 12/(ω*(budget : ℝ)) := by
    have hpi : Real.pi ≤ 4 := Real.pi_lt_four.le
    have hnum : Real.pi*k ≤ 4/ω := by
      rw [← mul_one_div]
      exact mul_le_mul hpi hu hk (by norm_num)
    calc
      x ≤ (4/ω) / m := div_le_div_of_nonneg_right hnum hm.le
      _ ≤ 12/(ω*(budget : ℝ)) := by
        apply (div_le_div_iff₀ hm (mul_pos hω hb)).mpr
        rw [show 4/ω*(ω*(budget : ℝ)) = 4*(budget : ℝ) by field_simp]
        linarith
  have hsqrt : Real.sqrt (a*(1-a)) ≤ Real.sqrt a :=
    Real.sqrt_le_sqrt (mul_le_of_le_one_right ha (sub_le_self 1 ha))
  have h1 : 4*Real.sqrt a*x ≤ δ := by
    have h := (div_le_iff₀ (mul_pos hω hδ)).mp hb1
    calc
      _ ≤ 4*Real.sqrt a*(12/(ω*(budget : ℝ))) :=
        mul_le_mul_of_nonneg_left hxBound (by positivity)
      _ = (48*Real.sqrt a)/(ω*(budget : ℝ)) := by ring
      _ ≤ δ := (div_le_iff₀ (mul_pos hω hb)).mpr (by nlinarith only [h])
  have h2 : 4*x ≤ Real.sqrt δ := by
    have h := (div_le_iff₀ (mul_pos hω (Real.sqrt_pos.2 hδ))).mp hb2
    calc
      _ ≤ 4*(12/(ω*(budget : ℝ))) := mul_le_mul_of_nonneg_left hxBound (by norm_num)
      _ = 48/(ω*(budget : ℝ)) := by ring
      _ ≤ Real.sqrt δ := (div_le_iff₀ (mul_pos hω hb)).mpr (by nlinarith only [h])
  have hlinear : 2*Real.sqrt (a*(1-a))*x ≤ δ/2 :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsqrt (by norm_num)) hx).trans
      (by linarith only [h1])
  have hquad := pow_le_pow_left₀ (show 0 ≤ 4*x by positivity) h2 2
  rw [Real.sq_sqrt hδ.le] at hquad
  change 2 * Real.pi * k * Real.sqrt (a * (1-a)) / m + Real.pi^2*k^2/m^2 ≤ δ
  rw [show 2 * Real.pi * k * Real.sqrt (a * (1-a)) / m + Real.pi^2*k^2/m^2 =
      2 * Real.sqrt (a*(1-a)) * x + x^2 by dsimp [x]; ring]
  nlinarith only [hlinear, hquad, hδ]

/-- The Fourier preparation on the seed register makes the marking probability
exactly the mass of the chosen output set under the distribution oracle. -/
theorem uniform_seed_mass {S N : ℕ} (hS : 0 < S) (sample : Fin S → Fin N)
    (event : Finset (Fin N)) :
    MeasureProb (preparedAAState (QFTMatrix S) ⟨0,hS⟩)
      (Finset.univ.filter (fun s => sample s ∈ event)) =
        ∑ y ∈ event, (oracleDist sample hS).prob y := by
  rw [oracleDist_mass, preparedAAState, qftMatrix_ket_zero]
  unfold MeasureProb BornProb fiberCount
  rw [Finset.sum_const, nsmul_eq_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt (by positivity),
    div_eq_mul_inv]

/-- Mark the labels of the selected outputs in the original answer register. -/
def selectOutput {N : ℕ} (outputs : Finset (Fin N)) (label : Fin (N + 1)) : Bool :=
  decide (label ∈ outputs.map ⟨regIncl, regIncl_injective⟩)

/-- Running the actual source estimator and padding to the requested query budget gives
the original Theorem 5 estimates at every positive requested failure probability,
for budgets supporting the counted estimator. -/
theorem theorem5_est_prob {S N : ℕ} (hS : 0 < S) (budget : ℕ) (hB : 4 ≤ budget)
    (sample : Fin S → Fin N) (outputs : Finset (Fin N))
    (O : Matrix (Fin S × Fin (N+1)) (Fin S × Fin (N+1)) ℂ)
    (hO : O ∈ Matrix.unitaryGroup (Fin S × Fin (N+1)) ℂ)
    (hcompute : ∀ s, ApplyGate O (Ket (s, 0)) = Ket (s, regIncl (sample s))) :
    let m := budget / 2
    let e := counterSwap (S := Fin S) m
    let seed : Fin S := ⟨0,hS⟩
    let zeroCounter : Fin m := ⟨0,by omega⟩
    let init := TensorState (Ket zeroCounter) (TensorState (Ket false) (Ket seed))
    let scratch : QState (Bool × (Fin m × Fin S) × Fin (N+1)) :=
      Ket (false,(zeroCounter,seed),0)
    let port := TensorGate (sourcePort m O) (1 : Matrix _ _ ℂ)
    let word := exactEstWord m budget (selectOutput outputs) (QFTMatrix S) seed
    let state := ApplyGate (sourceWordMatrix port word)
      (TensorState (cleanState 0 (relabelState e init)) scratch)
    let liftEvent (P : Fin m → Prop) :=
      ((((Finset.univ.filter (fun p : Fin m × (Bool × Fin S) => P p.1)).map e.toEmbedding)
        ×ˢ (Finset.univ : Finset (Fin (N+1)))).map
          (Equiv.prodAssoc Bool (Fin m × Fin S) (Fin (N+1))).toEmbedding) ×ˢ Finset.univ
    let a := ∑ y ∈ outputs, (oracleDist sample hS).prob y
    sourceWordLegal word ∧ sourceWordCalls word = budget ∧
      (∀ δ ω : ℝ, 0 < δ → 0 < ω → ω ≤ 1/2 →
        48 * Real.sqrt a / (ω * δ) ≤ (budget : ℝ) →
        48 / (ω * Real.sqrt δ) ≤ (budget : ℝ) →
        1 - ω ≤ MeasureProb state (liftEvent (fun z => |aeEstimate m z-a| ≤ δ))) ∧
      (a = 0 → MeasureProb state (liftEvent (fun z => z = zeroCounter)) = 1) := by
  dsimp only
  let m := budget / 2
  have hm : 2 ≤ m := by dsimp [m]; omega
  have hcost : 2 * (m - 1) ≤ budget := by dsimp [m]; omega
  let seed : Fin S := ⟨0,hS⟩
  let prep := QFTMatrix S
  have hprep : prep ∈ Matrix.unitaryGroup (Fin S) ℂ := qftMatrix_unitary hS
  let marks := Finset.univ.filter (fun s : Fin S => selectOutput outputs (regIncl (sample s)))
  have hmarks : marks = Finset.univ.filter (fun s => sample s ∈ outputs) := by
    ext s
    simp [marks, selectOutput]
  have hmass : MeasureProb (preparedAAState prep seed) marks =
      ∑ y ∈ outputs, (oracleDist sample hS).prob y := by
    rw [hmarks]
    exact uniform_seed_mass hS sample outputs
  have hmain (P : Fin m → Prop) :=
    exact_est_word_readout m budget hm hcost (selectOutput outputs) (fun s => regIncl (sample s))
      0 O hO hcompute prep seed hprep
      (TensorState (Ket (⟨0,by omega⟩ : Fin m)) (TensorState (Ket false) (Ket seed)))
      (Ket (false,((⟨0,by omega⟩ : Fin m),seed),0)) (normalized_ket _)
      (Finset.univ.filter (fun p : Fin m × (Bool × Fin S) => P p.1))
  have hevent (P : Fin m → Prop) :=
    (hmain P).2.2.trans (aeLaw_event m hm prep seed marks hprep P).symm
  refine ⟨(hmain (fun _ => True)).1, (hmain (fun _ => True)).2.1, ?_, ?_⟩
  · intro δ ω hδ hω hωh hB1 hB2
    let a := ∑ y ∈ outputs, (oracleDist sample hS).prob y
    rw [hevent (fun z => |aeEstimate m z-a| ≤ δ)]
    let k := 1 + 1/(2*ω)
    have hk : 1 < k := by
      have hpos : 0 < 1 / (2*ω) := by positivity
      dsimp [k]
      linarith
    have ha : 0 ≤ a := Finset.sum_nonneg fun y _ => (oracleDist sample hS).nonneg y
    have hδ' := budget_radius_le_error budget hB a δ ω ha hδ hω hωh hB1 hB2
    have htail := prepared_ae_confidence m hm prep seed marks hprep k hk
    dsimp only at htail
    rw [hmass] at htail
    have hprob : 1 - 1/(2*(k-1)) = 1 - ω := by
      dsimp [k]
      rw [add_sub_cancel_left]
      field_simp
    rw [← hprob]
    apply htail.trans
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro z hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
      exact hz.trans hδ'
    · intro z _ _
      exact (aeLaw m prep seed marks hprep hm).nonneg z
  · intro hzero
    rw [hevent (fun z => z = (⟨0,by omega⟩ : Fin m))]
    have hz := (prepared_ae_bhmt_error_and_endpoints m hm prep seed marks hprep).2.1
      (hmass.trans hzero)
    rw [Finset.sum_eq_single (⟨0,by omega⟩ : Fin m)]
    · exact hz
    · intro z hz hne
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
      exact (hne hz).elim
    · simp

/-- The actual source estimator transfers its confidence bound to every counter
readout that accepts the full accuracy event. The source word and budget stay explicit. -/
theorem source_estimator_decision {S N : ℕ} (hS : 0 < S) (budget : ℕ) (hB : 4 ≤ budget)
    (sample : Fin S → Fin N) (outputs : Finset (Fin N))
    (O : Matrix (Fin S × Fin (N+1)) (Fin S × Fin (N+1)) ℂ)
    (hO : O ∈ Matrix.unitaryGroup (Fin S × Fin (N+1)) ℂ)
    (hcompute : ∀ s, ApplyGate O (Ket (s, 0)) = Ket (s, regIncl (sample s)))
    (P : Fin (budget / 2) → Prop) (δ ω : ℝ) :
    let m := budget / 2
    let e := counterSwap (S := Fin S) m
    let seed : Fin S := ⟨0,hS⟩
    let zeroCounter : Fin m := ⟨0,by omega⟩
    let init := TensorState (Ket zeroCounter) (TensorState (Ket false) (Ket seed))
    let scratch : QState (Bool × (Fin m × Fin S) × Fin (N+1)) :=
      Ket (false,(zeroCounter,seed),0)
    let port := TensorGate (sourcePort m O) (1 : Matrix _ _ ℂ)
    let word := exactEstWord m budget (selectOutput outputs) (QFTMatrix S) seed
    let state := ApplyGate (sourceWordMatrix port word)
      (TensorState (cleanState 0 (relabelState e init)) scratch)
    let liftEvent (P : Fin m → Prop) :=
      ((((Finset.univ.filter (fun p : Fin m × (Bool × Fin S) => P p.1)).map e.toEmbedding)
        ×ˢ (Finset.univ : Finset (Fin (N+1)))).map
          (Equiv.prodAssoc Bool (Fin m × Fin S) (Fin (N+1))).toEmbedding) ×ˢ Finset.univ
    let a := ∑ y ∈ outputs, (oracleDist sample hS).prob y
    0 < δ → 0 < ω → ω ≤ 1/2 →
      48 * Real.sqrt a / (ω * δ) ≤ (budget : ℝ) →
      48 / (ω * Real.sqrt δ) ≤ (budget : ℝ) →
      (∀ z : Fin m, |aeEstimate m z-a| ≤ δ → P z) →
      sourceWordLegal word ∧ sourceWordCalls word = budget ∧
        1 - ω ≤ MeasureProb state (liftEvent P) := by
  dsimp only
  intro hδ hω hωh hbudget₁ hbudget₂ himp
  obtain ⟨hlegal, hcalls, haccurate, _⟩ := theorem5_est_prob hS budget hB sample outputs O hO hcompute
  refine ⟨hlegal, hcalls, (haccurate δ ω hδ hω hωh hbudget₁ hbudget₂).trans ?_⟩
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · apply Finset.product_subset_product_left
    apply Finset.map_subset_map.mpr
    apply Finset.product_subset_product_left
    apply Finset.map_subset_map.mpr
    intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
    exact himp z.1 hz
  · intro i _ _
    exact sq_nonneg _

set_option maxHeartbeats 1200000 in
/-- The finite law of the estimator's counter model gives exactly the Born mass
of every decision event on the physical source word, independently of the oracle
extension outside the specified input basis states. -/
theorem source_estimator_law {S N : ℕ} (hS : 0 < S) (budget : ℕ) (hB : 4 ≤ budget)
    (sample : Fin S → Fin N) (outputs : Finset (Fin N))
    (O : Matrix (Fin S × Fin (N+1)) (Fin S × Fin (N+1)) ℂ)
    (hO : O ∈ Matrix.unitaryGroup (Fin S × Fin (N+1)) ℂ)
    (hcompute : ∀ s, ApplyGate O (Ket (s, 0)) = Ket (s, regIncl (sample s)))
    (P : Fin (budget / 2) → Prop) :
    let m := budget / 2
    let e := counterSwap (S := Fin S) m
    let seed : Fin S := ⟨0,hS⟩
    let zeroCounter : Fin m := ⟨0,by omega⟩
    let init := TensorState (Ket zeroCounter) (TensorState (Ket false) (Ket seed))
    let scratch : QState (Bool × (Fin m × Fin S) × Fin (N+1)) :=
      Ket (false,(zeroCounter,seed),0)
    let port := TensorGate (sourcePort m O) (1 : Matrix _ _ ℂ)
    let word := exactEstWord m budget (selectOutput outputs) (QFTMatrix S) seed
    let state := ApplyGate (sourceWordMatrix port word)
      (TensorState (cleanState 0 (relabelState e init)) scratch)
    let liftEvent (P : Fin m → Prop) :=
      ((((Finset.univ.filter (fun p : Fin m × (Bool × Fin S) => P p.1)).map e.toEmbedding)
        ×ˢ (Finset.univ : Finset (Fin (N+1)))).map
          (Equiv.prodAssoc Bool (Fin m × Fin S) (Fin (N+1))).toEmbedding) ×ˢ Finset.univ
    let prep := QFTMatrix S
    let marks := Finset.univ.filter (fun s : Fin S => selectOutput outputs (regIncl (sample s)))
    MeasureProb state (liftEvent P) =
      ∑ z ∈ Finset.univ.filter P, (aeLaw m prep seed marks (qftMatrix_unitary hS) (by omega)).prob z := by
  dsimp only
  let m := budget / 2
  have hm : 2 ≤ m := by dsimp [m]; omega
  have hcost : 2 * (m - 1) ≤ budget := by dsimp [m]; omega
  let seed : Fin S := ⟨0,hS⟩
  let prep := QFTMatrix S
  have hprep : prep ∈ Matrix.unitaryGroup (Fin S) ℂ := qftMatrix_unitary hS
  let marks := Finset.univ.filter (fun s : Fin S => selectOutput outputs (regIncl (sample s)))
  have hmain :=
    exact_est_word_readout m budget hm hcost (selectOutput outputs) (fun s => regIncl (sample s))
      0 O hO hcompute prep seed hprep
      (TensorState (Ket (⟨0,by omega⟩ : Fin m)) (TensorState (Ket false) (Ket seed)))
      (Ket (false,((⟨0,by omega⟩ : Fin m),seed),0)) (normalized_ket _)
      (Finset.univ.filter (fun p : Fin m × (Bool × Fin S) => P p.1))
  exact hmain.2.2.trans (aeLaw_event m hm prep seed marks hprep P).symm


/-- In the small-budget branch, every admissible positive-failure guarantee has
tolerance at least one. Returning zero then satisfies it on every outcome. -/
private theorem small_budget_tolerance (budget : ℕ) (hb : budget < 4)
    (δ ω : ℝ) (hδ : 0 < δ) (hω : 0 < ω) (hωh : ω ≤ 1/2)
    (hle : 48 / (ω * Real.sqrt δ) ≤ (budget : ℝ)) :
    1 ≤ δ := by
  by_contra! hlt
  have hs : Real.sqrt δ < 1 := by
    simpa only [Real.sqrt_one] using Real.sqrt_lt_sqrt hδ.le hlt
  have hp := (div_le_iff₀ (mul_pos hω (Real.sqrt_pos.mpr hδ))).mp hle
  have hh : ω * Real.sqrt δ ≤ 1 := by
    calc
      _ ≤ ω * 1 := mul_le_mul_of_nonneg_left hs.le hω.le
      _ ≤ _ := by linarith
  have hc : (budget : ℝ) < 4 := by exact_mod_cast hb
  have hd := mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α := ℝ) budget)
  nlinarith only [hp, hc, hd]

/-- The small-budget branch still uses exactly the required number of actual source oracle
calls and returns zero. Every requested accuracy in the stated regime holds surely. -/
theorem theorem5_small_budget {S N : ℕ} (hS : 0 < S) (budget : ℕ) (hb : budget < 4)
    (sample : Fin S → Fin N) (outputs : Finset (Fin N))
    (O : Matrix (Fin S × Fin (N+1)) (Fin S × Fin (N+1)) ℂ)
    (hO : O ∈ Matrix.unitaryGroup (Fin S × Fin (N+1)) ℂ) :
    let J := Fin S × Fin (N+1)
    let ψ : QState J := Ket ((⟨0,hS⟩ : Fin S), (0 : Fin (N+1)))
    let word := padOracleWord ([] : SourceWord J) budget
    let out := ApplyGate (sourceWordMatrix (TensorGate O (1 : Matrix J J ℂ)) word)
      (TensorState ψ ψ)
    let a := ∑ y ∈ outputs, (oracleDist sample hS).prob y
    sourceWordLegal word ∧ sourceWordCalls word = budget ∧
      MeasureProb out Finset.univ = 1 ∧
      (∀ δ ω : ℝ, 0 < δ → 0 < ω → ω ≤ 1/2 →
        48 * Real.sqrt a / (ω * δ) ≤ (budget : ℝ) →
        48 / (ω * Real.sqrt δ) ≤ (budget : ℝ) → |0-a| ≤ δ) := by
  dsimp only
  let ψ : QState (Fin S × Fin (N+1)) := Ket ((⟨0,hS⟩ : Fin S), (0 : Fin (N+1)))
  have hψ : Normalized ψ := normalized_ket _
  have h := pad_word_exact_readout O hO [] (by simp [sourceWordLegal])
    ψ ψ hψ Finset.univ budget
  dsimp only at h
  rw [Finset.univ_product_univ] at h
  have hcount : sourceWordCalls ([] : SourceWord (Fin S × Fin (N+1))) = 0 := rfl
  have hmatrix : sourceWordMatrix O [] = 1 := rfl
  rw [hcount, zero_add, hmatrix, applyGate_one, measureProb_univ hψ] at h
  refine ⟨h.1, h.2.1, h.2.2, ?_⟩
  intro δ ω hδ hω hωh _ hle
  have hd := small_budget_tolerance budget hb δ ω hδ hω hωh hle
  have hprep : QFTMatrix S ∈ Matrix.unitaryGroup (Fin S) ℂ := qftMatrix_unitary hS
  have hgeo := prepared_aa_good_bad_geometry (QFTMatrix S) ⟨0,hS⟩
    (Finset.univ.filter (fun s => sample s ∈ outputs)) hprep
  have ha0 := hgeo.2.2.2.2.1
  have ha1 := hgeo.2.2.2.2.2
  rw [uniform_seed_mass hS sample outputs] at ha0 ha1
  rw [zero_sub, abs_neg, abs_of_nonneg ha0]
  exact ha1.trans hd

end Confidence
end Qatlib.Papers.DistTesting09.AmpEstimation
