/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Foundations.Information.States.PureStateMath.Qubit
public import Mathlib.Data.List.Count
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Distinct query counts in double-bracket diagonal optimization

[DB-DOI, Eqs. (17), (23), and (25)] distinguish input-Hamiltonian
simulation, warm-start calls, and diagonal operations. The words
below record the product in the printed left-to-right matrix order.
-/

set_option autoImplicit false

namespace Qatlib.Papers.GroundDBrak24.MainResults

/-- Instructions distinguished in the printed unrolled optimization word. -/
inductive DoiInstruction where
  | warm (inverse : Bool)
  | inputEvolution (time : ℝ)
  | diagonal (step : ℕ) (time : ℝ)

/-- The adjoint negates evolution time and exchanges the warm-start directions. -/
def DoiInstruction.adjoint : DoiInstruction → DoiInstruction
  | .warm inv => .warm (!inv)
  | .inputEvolution t => .inputEvolution (-t)
  | .diagonal k t => .diagonal k (-t)

/-- Reverse the order and adjoint the instructions in a product. -/
def doiAdjoint (w : List DoiInstruction) : List DoiInstruction :=
  w.reverse.map DoiInstruction.adjoint

/-- A warm-start instruction, with either direction counted. -/
def isWarm : DoiInstruction → Bool
  | .warm _ => true
  | _ => false

/-- An evolution under the input Hamiltonian, with either time direction counted. -/
def isInputEvolution : DoiInstruction → Bool
  | .inputEvolution _ => true
  | _ => false

/-- Eq. (17), with the previous frame at the same three matrix positions. -/
def doiFirstStep (w : List DoiInstruction) (k : ℕ) (r : ℝ) : List DoiInstruction :=
  w ++ [.diagonal k r] ++ doiAdjoint w ++ [.inputEvolution r] ++ w ++ [.diagonal k (-r)]

/-- Eq. (25) after replacing each rotated input evolution by a conjugation
of the original Hamiltonian evolution. -/
def doiHigherStep (w : List DoiInstruction) (k : ℕ) (r φ : ℝ) : List DoiInstruction :=
  w ++ [.diagonal k (r * φ)] ++ doiAdjoint w ++ [.inputEvolution r] ++ w ++
    [.diagonal k (-(r * (φ + 1)))] ++ doiAdjoint w ++ [.inputEvolution (-(r * (1 - φ)))] ++
    w ++ [.diagonal k r]

/-- Actual unpruned first-order product, rooted in the supplied warm start. -/
def doiFirstWord (r : ℕ → ℝ) : ℕ → List DoiInstruction
  | 0 => [.warm false]
  | k+1 => doiFirstStep (doiFirstWord r k) k (r k)

/-- Actual unpruned higher-order product, with the printed coefficient supplied. -/
def doiHigherWord (r : ℕ → ℝ) (φ : ℝ) : ℕ → List DoiInstruction
  | 0 => [.warm false]
  | k+1 => doiHigherStep (doiHigherWord r φ k) k (r k) φ

private theorem warm_count_adjoint (w : List DoiInstruction) :
    (doiAdjoint w).countP isWarm = w.countP isWarm := by
  have h : isWarm ∘ DoiInstruction.adjoint = isWarm := by funext i; cases i <;> rfl
  rw [doiAdjoint, List.countP_map, h, List.countP_reverse]

private theorem input_count_adjoint (w : List DoiInstruction) :
    (doiAdjoint w).countP isInputEvolution = w.countP isInputEvolution := by
  have h : isInputEvolution ∘ DoiInstruction.adjoint = isInputEvolution := by
    funext i
    cases i <;> rfl
  rw [doiAdjoint, List.countP_map, h, List.countP_reverse]

/-- The printed first-order word has three warm-start factors per parent.
Its input-Hamiltonian count instead satisfies twice the count plus one equals (3^k). -/
theorem doi_first_word_counts (r : ℕ → ℝ) (k : ℕ) :
    (doiFirstWord r k).countP isWarm = 3^k ∧
      2 * (doiFirstWord r k).countP isInputEvolution + 1 = 3^k := by
  induction k with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih =>
    rcases ih with ⟨hw, hi⟩
    constructor
    · simp [doiFirstWord, doiFirstStep, List.countP_append, warm_count_adjoint,
        isWarm, hw, pow_succ]
      omega
    · simp [doiFirstWord, doiFirstStep, List.countP_append, List.countP_cons, input_count_adjoint,
        isInputEvolution, pow_succ]
      omega

/-- The printed higher-order word has five warm-start factors per parent.
Its input-Hamiltonian count satisfies twice the count plus one equals (5^k). -/
theorem doi_higher_word_counts (r : ℕ → ℝ) (φ : ℝ) (k : ℕ) :
    (doiHigherWord r φ k).countP isWarm = 5^k ∧
      2 * (doiHigherWord r φ k).countP isInputEvolution + 1 = 5^k := by
  induction k with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih =>
    rcases ih with ⟨hw, hi⟩
    constructor
    · simp [doiHigherWord, doiHigherStep, List.countP_append, warm_count_adjoint,
        isWarm, hw, pow_succ]
      omega
    · simp [doiHigherWord, doiHigherStep, List.countP_append, List.countP_cons, input_count_adjoint,
        isInputEvolution, pow_succ]
      omega

/-- The second first-order step has the four actual input-Hamiltonian
occurrences and nine warm-start occurrences counted separately in Eq. (23). -/
theorem doi_second_step_counts (r : ℕ → ℝ) :
    (doiFirstWord r 2).countP isInputEvolution = 4 ∧
      (doiFirstWord r 2).countP isWarm = 9 := by
  rcases doi_first_word_counts r 2 with ⟨hw, hi⟩
  exact ⟨by omega, hw⟩

end Qatlib.Papers.GroundDBrak24.MainResults

namespace Qatlib.Papers.GroundDBrak24.MainResults

open scoped BigOperators

/-- A source product of n rotated input evolutions, separated by the
n+1 allowed diagonal factors and rooted in the previous prepared frame. -/
def doiGenStep (w : List DoiInstruction) (k n : ℕ)
    (d : Fin (n+1) → ℝ) (h : Fin n → ℝ) : List DoiInstruction :=
  w ++ [.diagonal k (d 0)] ++
    (List.ofFn (fun i : Fin n =>
      doiAdjoint w ++ [.inputEvolution (h i)] ++ w ++ [.diagonal k (d i.succ)])).flatten

/-- A completely unfolded sequence of such fixed-order source steps. -/
def doiGenWord (n : ℕ) (d : ℕ → Fin (n+1) → ℝ) (h : ℕ → Fin n → ℝ) :
    ℕ → List DoiInstruction
  | 0 => [.warm false]
  | k+1 => doiGenStep (doiGenWord n d h k) k n (d k) (h k)

/-- The printed recurrence factor counts warm-start copies, while the
input-operator count includes n fresh simulation factors each step. -/
theorem doi_gen_step_counts (w : List DoiInstruction) (k n : ℕ)
    (d : Fin (n+1) → ℝ) (h : Fin n → ℝ) :
    (doiGenStep w k n d h).countP isWarm = (2*n+1)*w.countP isWarm ∧
    (doiGenStep w k n d h).countP isInputEvolution =
      (2*n+1)*w.countP isInputEvolution+n := by
  constructor
  · simp [doiGenStep, List.countP_flatten, List.map_ofFn, List.countP_append, warm_count_adjoint,
      isWarm, List.sum_ofFn]
    ring
  · simp [doiGenStep, List.countP_flatten, List.map_ofFn, List.countP_append, List.countP_cons,
      input_count_adjoint, isInputEvolution, List.sum_ofFn]
    ring

/-- On the same general expanded source word, the exact input-Hamiltonian
count is half one less than the number of warm-start occurrences. -/
theorem doi_gen_word_counts (n k : ℕ) (d : ℕ → Fin (n+1) → ℝ) (h : ℕ → Fin n → ℝ) :
    (doiGenWord n d h k).countP isWarm = (2*n+1)^k ∧
      2*(doiGenWord n d h k).countP isInputEvolution+1 = (2*n+1)^k := by
  induction k with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih =>
    obtain ⟨hw, hH⟩ := doi_gen_step_counts (doiGenWord n d h k) k n (d k) (h k)
    constructor
    · rw [doiGenWord, hw, ih.1, pow_succ]
      ring
    · rw [doiGenWord, hH, pow_succ, ← ih.2]
      ring


/-- One rotated evolution gives exactly the first-order word of Eq. (17). -/
theorem doi_gen_first_step (w : List DoiInstruction) (k : ℕ) (r : ℝ) :
    doiGenStep w k 1 ![r, -r] ![r] = doiFirstStep w k r := by
  simp [doiGenStep, doiFirstStep, List.ofFn_succ, List.append_assoc]

/-- Two rotated evolutions give exactly the higher-order word of Eq. (25). -/
theorem doi_gen_higher_step (w : List DoiInstruction) (k : ℕ) (r φ : ℝ) :
    doiGenStep w k 2 ![r * φ, -(r * (φ + 1)), r] ![r, -(r * (1 - φ))] =
      doiHigherStep w k r φ := by
  simp [doiGenStep, doiHigherStep, List.ofFn_succ, List.append_assoc]

/-- The unpruned word has exponential cost in the number of steps whenever
at least one rotated evolution is used. Both valid cost currencies are retained. -/
theorem doi_gen_cost_bounds (n k : ℕ) (d : ℕ → Fin (n+1) → ℝ) (h : ℕ → Fin n → ℝ)
    (hn : 1 ≤ n) (hk : 1 ≤ k) :
    2^k ≤ (doiGenWord n d h k).countP isWarm ∧
    2^(k-1) ≤ (doiGenWord n d h k).countP isInputEvolution ∧
    (doiGenWord n d h k).countP isInputEvolution < (2*n+1)^k := by
  obtain ⟨hw, he⟩ := doi_gen_word_counts n k d h
  have hbase : 2 ≤ 2*n+1 := by omega
  have hl := Nat.pow_le_pow_left hbase k
  have hbase3 : 3 ≤ 2*n+1 := by omega
  have h3 := Nat.pow_le_pow_left hbase3 k
  have hboost : 2^k + 1 ≤ 3^k := by
    cases k with
    | zero => omega
    | succ k =>
        have hpow := Nat.pow_le_pow_left (by decide : 2 ≤ 3) k
        have hpos := Nat.pow_pos (by decide : 0 < 3) (n := k)
        simp only [pow_succ]
        omega
  have hd : 2 * 2^(k-1) = 2^k := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    simp [pow_succ, Nat.mul_comm]
  exact ⟨by omega, by omega, by omega⟩


open Qatlib.Foundations.PureStateMath
open scoped Matrix

/-- Interpret the unrolled instructions as the actual warm-start matrices
and Hamiltonian evolutions, with the signed times of the source formula. -/
noncomputable def doiInstrMatrix {I : Type} [Fintype I] [DecidableEq I]
    (U H : Matrix I I ℂ) (D : ℕ → Matrix I I ℂ) : DoiInstruction → Matrix I I ℂ
  | .warm inv => if inv then Uᴴ else U
  | .inputEvolution t => HamiltonianEvolution H (-t)
  | .diagonal k t => HamiltonianEvolution (D k) (-t)

/-- For a Hermitian generator the adjoint reverses the evolution time. -/
private theorem doi_evol_adj {I : Type} [Fintype I] [DecidableEq I]
    (H : Matrix I I ℂ) (t : ℝ) (h : H.IsHermitian) :
    (HamiltonianEvolution H t)ᴴ = HamiltonianEvolution H (-t) := by
  rw [HamiltonianEvolution, HamiltonianEvolution, ← Matrix.exp_conjTranspose,
    Matrix.conjTranspose_smul, h.eq]
  congr 2
  simp [RCLike.star_def, mul_neg]

/-- The adjoint instruction acts by matrix conjugate transpose. -/
private theorem doi_instr_adj {I : Type} [Fintype I] [DecidableEq I]
    (U H : Matrix I I ℂ) (D : ℕ → Matrix I I ℂ) (hH : H.IsHermitian)
    (hD : ∀ j, (D j).IsHermitian) (x : DoiInstruction) :
    doiInstrMatrix U H D x.adjoint = (doiInstrMatrix U H D x)ᴴ := by
  cases x with
  | warm inv => cases inv <;> simp [doiInstrMatrix, DoiInstruction.adjoint]
  | inputEvolution t => simp only [DoiInstruction.adjoint, doiInstrMatrix, doi_evol_adj H _ hH]
  | diagonal j t => simp only [DoiInstruction.adjoint, doiInstrMatrix, doi_evol_adj (D j) _ (hD j)]

/-- Reversing the word and adjointing its instructions implements the
adjoint of the actual previous frame. -/
theorem doi_word_adjoint {I : Type} [Fintype I] [DecidableEq I]
    (U H : Matrix I I ℂ) (D : ℕ → Matrix I I ℂ) (hH : H.IsHermitian)
    (hD : ∀ j, (D j).IsHermitian) (w : List DoiInstruction) :
    ((doiAdjoint w).map (doiInstrMatrix U H D)).prod = ((w.map (doiInstrMatrix U H D)).prod)ᴴ := by
  rw [Matrix.conjTranspose_list_prod]
  simp only [doiAdjoint, List.map_map, List.map_reverse, Function.comp_def, doi_instr_adj U H D hH hD]

/-- Multiplying the expanded instructions gives the same conjugated
rotated evolutions as the source product, in their stated matrix order. -/
theorem doi_gen_step_matrix {I : Type} [Fintype I] [DecidableEq I]
    (U H : Matrix I I ℂ) (D : ℕ → Matrix I I ℂ) (hH : H.IsHermitian)
    (hD : ∀ j, (D j).IsHermitian) (w : List DoiInstruction) (k n : ℕ)
    (d : Fin (n+1) → ℝ) (h : Fin n → ℝ) :
    let W := (w.map (doiInstrMatrix U H D)).prod
    ((doiGenStep w k n d h).map (doiInstrMatrix U H D)).prod =
      W * HamiltonianEvolution (D k) (-d 0) *
        (List.ofFn (fun i : Fin n => Wᴴ * HamiltonianEvolution H (-h i) * W *
          HamiltonianEvolution (D k) (-d i.succ))).prod := by
  intro W
  simp only [doiGenStep, List.map_append, List.prod_append, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, List.map_flatten, List.prod_flatten, List.map_ofFn,
    Function.comp_def, doiInstrMatrix, doi_word_adjoint U H D hH hD, mul_one, mul_assoc, W]

end Qatlib.Papers.GroundDBrak24.MainResults
