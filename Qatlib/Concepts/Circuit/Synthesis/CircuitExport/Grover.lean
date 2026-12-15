/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Circuit.Synthesis.CircuitExport.Programs
public import Qatlib.Concepts.Circuit.Synthesis.CircuitExport.Semantics
public import Qatlib.Concepts.Search.Amplitude.SearchStopping.KnownCount.Theorem1

@[expose] public section

/-! Exact source semantics of the width- and iteration-parameterized Grover generator. -/

namespace Qatlib.Concepts.CircuitExport

open Matrix Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Concepts.SearchStopping.KnownCount Qatlib.Concepts.QueryWordCore.QueryMachinery
open scoped Matrix Classical

/-- The indicated wire is set and every preceding wire is clear. -/
private def FirstOne {n : Nat} (state : Reg n) (wire : Fin n) : Prop :=
  (∀ i : Fin n, i < wire → state i = false) ∧ state wire = true

/-- The basis sign of a phase guarded by the first set bit. -/
private noncomputable def firstOneSign {n : Nat} (wire : Fin n) (state : Reg n) : ℂ :=
  if FirstOne state wire then -1 else 1

/-- At most one wire can be the first set bit. -/
private theorem first_one_unique {n : Nat} {state : Reg n} {i j : Fin n}
    (first : FirstOne state i) (second : FirstOne state j) : i = j := by
  rcases lt_trichotomy i j with before | same | after
  · exact False.elim (Bool.noConfusion ((second.1 i before).symm.trans first.2))
  · exact same
  · exact False.elim (Bool.noConfusion ((first.1 j after).symm.trans second.2))

/-- Every nonzero register has a first set bit. -/
private theorem first_one_exists {n : Nat} {state : Reg n} (nonzero : state ≠ ZeroStr n) :
    ∃ i, FirstOne state i := by
  let ones : Finset (Fin n) := Finset.univ.filter fun i => state i = true
  have existsBit : ones.Nonempty := by
    by_contra! empty
    apply nonzero
    funext i
    have missing : i ∉ ones := by rw [empty]; exact Finset.notMem_empty i
    simpa [ones, ZeroStr] using missing
  let i := ones.min' existsBit
  have hit : state i = true := (Finset.mem_filter.mp (ones.min'_mem existsBit)).2
  refine ⟨i, fun j earlier => ?_, hit⟩
  have absent : state j ≠ true := fun set =>
    (not_le_of_gt earlier) (ones.min'_le j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, set⟩))
  simpa using absent

/-- Placing `Z` on a wire negates precisely the basis states with that wire set. -/
private theorem place_single_z {n : Nat} (wire : Fin n) :
    (View.single wire).place (tensorPower 1 PauliZ) =
      diagonal (fun state : Reg n => if state wire then (-1 : ℂ) else 1) := by
  ext row col
  have outside (i : Fin n) : i ∉ Set.range (View.single wire) ↔ i ≠ wire := by
    change (¬ ∃ _ : Fin 1, wire = i) ↔ i ≠ wire
    simp [eq_comm]
  by_cases same : row = col
  · subst col
    simp [View.place, tensorPower, diagonal_apply, PauliZ]
    rfl
  · by_cases spectators : ∀ i : Fin n, i ≠ wire → row i = col i
    · have changed : row wire ≠ col wire := fun atWire => same (funext fun i => by
        by_cases equal : i = wire
        · simpa [equal] using atWire
        · exact spectators i equal)
      trans (0 : ℂ)
      · simp only [View.place, outside, ite_eq_left spectators, tensorPower, Matrix.of_apply, Fin.prod_univ_one]
        change PauliZ (row wire) (col wire) = 0
        exact diagonal_apply_ne _ changed
      · exact (diagonal_apply_ne _ same).symm
    · simp only [View.place, outside, ite_eq_right spectators, diagonal_apply, ite_eq_right same]

/-- One guarded `Z` implements the first-set-bit sign exactly. -/
private theorem first_one_matrix {slots : List Slot} {n : Nat} (bindings : Bindings slots)
    (wire : Fin n) : (firstOnePhase (slots := slots) wire).matrix bindings =
      diagonal (firstOneSign wire) := by
  unfold firstOnePhase
  split
  · rename_i first
    rw [Circuit.matrix, place_single_z]
    congr 1
    funext state
    simp [firstOneSign, FirstOne, first, Fin.lt_def]
  · rw [Circuit.matrix, Circuit.matrix, place_single_z]
    ext row col
    have active (state : Reg n) :
        state ∘ View.slice 0 wire.val (by have := wire.isLt; omega) =
          pattern (0 : Fin (2 ^ wire.val)) ↔
        ∀ i : Fin n, i < wire → state i = false := by
      constructor
      · intro equal i before
        have hit := congrFun equal ⟨i.val, before⟩
        have placed : Fin.castLE wire.isLt.le ⟨i.val, before⟩ = i := Fin.ext rfl
        simpa only [Function.comp_apply, View.slice_zero_apply, pattern, Fin.val_zero,
          Nat.zero_testBit, placed] using hit
      · intro clear
        funext i
        simpa only [Function.comp_apply, View.slice_zero_apply, pattern, Fin.val_zero,
          Nat.zero_testBit] using clear (Fin.castLE wire.isLt.le i) i.isLt
    by_cases same : row = col
    · subst col
      by_cases clear : ∀ i : Fin n, i < wire → row i = false <;> cases bit : row wire <;>
        simp [controlled, active, firstOneSign, FirstOne, clear, bit]
    · simp [controlled, Matrix.one_apply, same]

/-- The product of a word of diagonal operators is their entrywise diagonal product. -/
private theorem diagonal_word {n : Nat} {A : Type} (items : List A) (f : A → Reg n → ℂ) :
    matrixWord (items.map fun a => diagonal (f a)) = diagonal (fun x => (items.map fun a => f a x).prod) := by
  induction items with
  | nil => simp [matrixWord]
  | cons a tail ih =>
    rw [List.map_cons, matrixWord, ih, diagonal_mul_diagonal]
    congr 1
    funext x
    simp [mul_comm]

/-- The generated zero reflection fixes zero and exactly negates all other addresses. -/
theorem zero_reflection_matrix (slots : List Slot) (n : Nat) (bindings : Bindings slots) :
    (zeroReflection slots n).matrix bindings = ZeroPhaseReflection n := by
  rw [zeroReflection, Circuit.matrix_ofList, List.map_map]
  simp only [Function.comp_def, first_one_matrix]
  rw [diagonal_word]
  congr 1
  funext state
  rw [← List.ofFn_eq_map, Fin.prod_ofFn]
  by_cases zero : state = ZeroStr n
  · simp [zero, firstOneSign, FirstOne, ZeroStr]
  · obtain ⟨i, first⟩ := first_one_exists zero
    rw [Finset.prod_eq_single i]
    · simp [firstOneSign, first, zero]
    · intro j _ ne
      have other : ¬ FirstOne state j := fun candidate => ne (first_one_unique candidate first)
      simp [firstOneSign, other]
    · simp

/-- The generated circuit applies the standard Grover iterate exactly, for every phase binding. -/
theorem grover_matrix (n iterations : Nat) (bindings : Bindings [groverSlot n]) :
    let mark : Operator n := bindings 0
    (grover n iterations).matrix bindings =
      (Diffusion (Reg n) * mark) ^ iterations * HadamardN n := by
  simp only [grover, Circuit.ofList, Circuit.matrix, zero_reflection_matrix, one_mul,
    View.place_full, diffusion_eq_hadamardN_zeroPhaseReflection]
  let mark : Operator n := bindings 0
  change (HadamardN n * ZeroPhaseReflection n * HadamardN n * (View.full n).place mark) ^
    iterations * HadamardN n = (HadamardN n * ZeroPhaseReflection n * HadamardN n * mark) ^
    iterations * HadamardN n
  rw [View.place_full]

/-- A marked-set binding supplies its phase oracle to the generated program. -/
noncomputable def groverBinding {n : Nat} (marked : Finset (Reg n)) : Bindings [groverSlot n] :=
  singleBinding (slot := groverSlot n) (SetOracle marked)

/-- The repeated Qatlib query word acts by the corresponding power of the iterate. -/
private theorem run_grover_power {n : Nat} (U : Operator n) (iterations : Nat) (ψ : QState (Reg n)) :
    Qatlib.Foundations.QueryWordCore.Circuit.Run U (GroverCircuit (Reg n) iterations) ψ =
      ApplyGate ((Diffusion (Reg n) * U) ^ iterations) ψ := by
  induction iterations generalizing ψ with
  | zero => simp [GroverCircuit, Qatlib.Foundations.QueryWordCore.Circuit.RepeatCircuit, applyGate_one]
  | succ k ih =>
    rw [GroverCircuit, Qatlib.Foundations.QueryWordCore.Circuit.RepeatCircuit,
      Qatlib.Foundations.QueryWordCore.Circuit.run_append]
    change Qatlib.Foundations.QueryWordCore.Circuit.Run U (GroverCircuit (Reg n) k)
      (ApplyGate (Diffusion (Reg n)) (ApplyGate U ψ)) = _
    rw [ih, pow_succ, applyGate_mul, applyGate_mul]

/-- Reading the generated state gives exactly the Qatlib Grover state under the set-oracle contract. -/
theorem grover_state {n : Nat} (iterations : Nat) (marked : Finset (Reg n)) :
    ApplyGate ((grover n iterations).matrix (groverBinding marked)) (Ket (ZeroStr n)) =
      GroverState marked iterations := by
  rw [grover_matrix, applyGate_mul, applyGate_hadamardN_ket_zero, GroverState, run_grover_power]
  rfl

/-- Under the standard marked-fraction hypotheses, the exported search has the Qatlib Grover
success probability after the specified number of iterations. -/
theorem grover_success {n : Nat} (iterations : Nat) (marked : Finset (Reg n)) (θ : ℝ)
    (fraction : (Real.sin θ) ^ 2 = (marked.card : ℝ) / (Fintype.card (Reg n) : ℝ))
    (sinNonzero : Real.sin θ ≠ 0) (cosNonzero : Real.cos θ ≠ 0) :
    MeasureProb (ApplyGate ((grover n iterations).matrix (groverBinding marked)) (Ket (ZeroStr n)))
      marked = (Real.sin ((2 * iterations + 1) * θ)) ^ 2 := by
  rw [grover_state]
  exact measureProb_groverState Fintype.card_pos marked θ fraction sinNonzero cosNonzero iterations

end Qatlib.Concepts.CircuitExport
