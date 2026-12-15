/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.HammingDist09.MainResults.AlgorithmA
public import Qatlib.Concepts.Query.LowerBounds.QueryComplexity.DegreeMethod.ClassicalQuery
public import Qatlib.Foundations.Information.States.PureStateMath.BornBridge.BornDistribution
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Learning from the standard additive Hamming oracle

[MeyerPommersheim2009], §1 and footnote 1, bounds the probability of identifying a
uniform hidden word with any number of queries to the standard two-dimensional additive
oracle. The entire oracle depends only on the parity of the hidden word. The bound applies to
any output law determined by the oracle and hence to adaptive decision trees and quantum
query words. The one-query value in §7 is attained from the equal-superposition input.
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators
open Matrix
open Qatlib.Papers.HammingDist09.MainResults
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge (bornDistribution bornDistribution_ket)
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.Execution.WorkspaceCP (adjoint_unitary)
open Qatlib.Concepts.QueryWordCore.QueryMachinery
open Qatlib.Concepts.QueryComplexity.DegreeMethod (BoolQueryTree)
open Qatlib.Concepts.QspSimulation.Achievability (WellFormedAdjointCircuit)

namespace Qatlib.Papers.HammingDist09.MainResults

/-- The parity of the Hamming weight of a binary word. -/
def weightParity {n : ℕ} (a : Word n) : ZMod 2 := wt a

/-- The bit added to the response by the standard additive oracle with a two-dimensional
response register. -/
def additiveDistanceBit {n : ℕ} (a x : Word n) : Bool :=
  decide ((Qatlib.Papers.HammingDist09.MainResults.dist a x : ZMod 2) = 1)

private theorem weightParity_zero (n : ℕ) : weightParity (0 : Word n) = 0 := by
  simp [weightParity, wt]

private theorem weightParity_unit {n : ℕ} (i : Fin n) : weightParity (unit i) = 1 := by
  simp [weightParity, wt_unit]

/-- Modulo two, the Hamming distance is the sum of the two weight parities. -/
theorem additiveDistanceBit_eq {n : ℕ} (a x : Word n) :
    additiveDistanceBit a x = decide (weightParity a + weightParity x = 1) := by
  have h := congrArg (fun d : ℕ => (d : ZMod 2)) (wt_add_wt_eq_dist_add a x)
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at h
  have htwo : (2 : ZMod 2) = 0 := by decide
  rw [htwo, zero_mul, add_zero] at h
  simp [additiveDistanceBit, weightParity, h]

/-- Two hidden words yield exactly the same additive oracle if and only if their weight
parities agree. -/
theorem additiveDistanceBit_eq_iff {n : ℕ} (a a' : Word n) :
    additiveDistanceBit a = additiveDistanceBit a' ↔ weightParity a = weightParity a' := by
  constructor
  · intro h
    have hzero := congrFun h (0 : Word n)
    rw [additiveDistanceBit_eq, additiveDistanceBit_eq, weightParity_zero, add_zero, add_zero]
      at hzero
    rcases zmod2_eq_zero_or_one (weightParity a) with ha | ha <;>
      rcases zmod2_eq_zero_or_one (weightParity a') with ha' | ha' <;>
      simp_all
  · intro h
    funext x
    rw [additiveDistanceBit_eq, additiveDistanceBit_eq, h]

private theorem weightParity_cons {m : ℕ} (b : ZMod 2) (x : Word m) :
    weightParity (Fin.cons b x) = b + weightParity x := by
  unfold weightParity wt
  rw [Fin.sum_univ_succ, Nat.cast_add]
  simp only [Fin.cons_zero, Fin.cons_succ]
  rcases zmod2_eq_zero_or_one b with rfl | rfl <;> simp

/-- Every positive word length `m + 1` has exactly `2 ^ m` hidden words in each of the two
additive-oracle classes. -/
theorem weightParity_fiber_card (m : ℕ) (p : ZMod 2) :
    Nat.card {a : Word (m + 1) // weightParity a = p} = 2 ^ m := by
  let e : {a : Word (m + 1) // weightParity a = p} ≃ Word m :=
    { toFun := fun a => Fin.tail a.1
      invFun := fun x => ⟨Fin.cons (p + weightParity x) x, by
        rw [weightParity_cons, add_assoc, zmod2_add_self, add_zero]⟩
      left_inv := fun a => by
        apply Subtype.ext
        have hp : a.val 0 + weightParity (Fin.tail a.val) = p := by
          rw [← weightParity_cons, Fin.cons_self_tail]
          exact a.property
        have hhead : p + weightParity (Fin.tail a.val) = a.val 0 := by
          calc
            _ = (a.val 0 + weightParity (Fin.tail a.val)) + weightParity (Fin.tail a.val) :=
              congrArg (fun z => z + weightParity (Fin.tail a.val)) hp.symm
            _ = _ := by rw [add_assoc, zmod2_add_self, add_zero]
        change Fin.cons (p + weightParity (Fin.tail a.val)) (Fin.tail a.val) = a.val
        rw [hhead, Fin.cons_self_tail]
      right_inv := fun x => by simp }
  rw [Nat.card_congr e, natCard_word]

/-- Uniform-prior probability of guessing the entire hidden word from the output PMF of a
procedure that depends on the supplied additive oracle. -/
noncomputable def additiveAverageSuccess {n : ℕ}
    (guess : (Word n → Bool) → PMF (Word n)) : ℝ :=
  (∑ a : Word n, (guess (additiveDistanceBit a) a).toReal) / (2 : ℝ) ^ n

private theorem pmf_sum_toReal {A : Type*} [Fintype A] (p : PMF A) :
    (∑ a, (p a).toReal) = 1 := by
  have hp := p.tsum_coe
  rw [tsum_fintype] at hp
  rw [← ENNReal.toReal_sum (fun a _ => p.apply_ne_top a), hp, ENNReal.toReal_one]

private theorem two_over_pow_succ (m : ℕ) : 2 / (2 : ℝ) ^ (m + 1) = 1 / (2 : ℝ) ^ m := by
  rw [pow_succ]
  field_simp

/-- Any number of oracle queries leaves full-word identification success at most
`1 / 2 ^ m` under the uniform prior on words of length `m + 1`. The output law can
depend arbitrarily on the oracle as a function. -/
theorem additiveAverageSuccess_le (m : ℕ)
    (guess : (Word (m + 1) → Bool) → PMF (Word (m + 1))) :
    additiveAverageSuccess guess ≤ 1 / (2 : ℝ) ^ m := by
  let evenLaw := guess (additiveDistanceBit (0 : Word (m + 1)))
  let oddLaw := guess (additiveDistanceBit (unit (0 : Fin (m + 1))))
  have hsum : (∑ a : Word (m + 1), (guess (additiveDistanceBit a) a).toReal) ≤ 2 := by
    calc
      _ ≤ ∑ a : Word (m + 1), ((evenLaw a).toReal + (oddLaw a).toReal) := by
        refine Finset.sum_le_sum fun a _ => ?_
        rcases zmod2_eq_zero_or_one (weightParity a) with ha | ha
        · have horacle := (additiveDistanceBit_eq_iff a 0).2
            (ha.trans (weightParity_zero (m + 1)).symm)
          rw [horacle]
          exact le_add_of_nonneg_right ENNReal.toReal_nonneg
        · have horacle := (additiveDistanceBit_eq_iff a (unit 0)).2
            (ha.trans (weightParity_unit 0).symm)
          rw [horacle]
          exact le_add_of_nonneg_left ENNReal.toReal_nonneg
      _ = 2 := by
        rw [Finset.sum_add_distrib, pmf_sum_toReal, pmf_sum_toReal]
        norm_num
  exact (div_le_div_of_nonneg_right hsum (by positivity)).trans_eq (two_over_pow_succ m)

/-- The additive-oracle upper bound applies to randomized adaptive Boolean decision trees,
regardless of their query depths. -/
theorem additiveClassicalSuccess_le (m : ℕ)
    (program : PMF (BoolQueryTree (Word (m + 1)) (Word (m + 1)))) :
    additiveAverageSuccess (fun f => program.map (fun tree => (tree.Run f).1)) ≤
      1 / (2 : ℝ) ^ m :=
  additiveAverageSuccess_le m _

/-- Run a counted unitary word against a matrix implementation of the Boolean oracle, then
push its Born measurement law forward through the decoder. -/
noncomputable def additiveQuantumGuess {n : ℕ} {H : Type*} [Fintype H] [DecidableEq H]
    (oracle : (Word n → Bool) → Matrix H H ℂ)
    (hOracle : ∀ f, oracle f ∈ Matrix.unitaryGroup H ℂ)
    (cs : List (AdjointStep H)) (hcs : WellFormedAdjointCircuit cs)
    (ψ : QState H) (hψ : Normalized ψ) (decode : H → Word n)
    (f : Word n → Bool) : PMF (Word n) :=
  (bornDistribution (ApplyGate (evaluate (oracle f) cs) ψ)
    (normalized_applyGate (hcs.evaluate_unitary (hOracle f)) hψ)).map decode

/-- The upper bound holds for an arbitrary counted word with a finite workspace using the
actual two-dimensional-response additive bit oracle. -/
theorem additiveQuantumSuccess_le (m : ℕ) {W : Type*} [Fintype W] [DecidableEq W]
    (cs : List (AdjointStep ((Word (m + 1) × Bool) × W))) (hcs : WellFormedAdjointCircuit cs)
    (ψ : QState ((Word (m + 1) × Bool) × W)) (hψ : Normalized ψ)
    (decode : ((Word (m + 1) × Bool) × W) → Word (m + 1)) :
    additiveAverageSuccess
        (additiveQuantumGuess (fun f => TensorGate (BitOracleOn f) (1 : Matrix W W ℂ))
          (fun f => tensorGate_unitary (bitOracleOn_unitary f) (Submonoid.one_mem _))
          cs hcs ψ hψ decode) ≤ 1 / (2 : ℝ) ^ m :=
  additiveAverageSuccess_le m _

private def parityGuess (m : ℕ) (b : Bool) : Word (m + 1) := if b then unit 0 else 0

private theorem additiveDistanceBit_xor {n : ℕ} (a x : Word n) :
    additiveDistanceBit a x =
      (additiveDistanceBit a 0 ^^ additiveDistanceBit 0 x) := by
  simp only [additiveDistanceBit_eq, weightParity_zero, add_zero, zero_add]
  rcases zmod2_eq_zero_or_one (weightParity a) with ha | ha <;>
    rcases zmod2_eq_zero_or_one (weightParity x) with hx | hx <;>
    rw [ha, hx] <;> decide

private theorem parityGuess_correct {m : ℕ} (a : Word (m + 1)) :
    a = parityGuess m (additiveDistanceBit a 0) ↔ a = 0 ∨ a = unit 0 := by
  constructor
  · intro h
    cases hbit : additiveDistanceBit a 0 with
    | false => exact Or.inl (by simpa [parityGuess, hbit] using h)
    | true => exact Or.inr (by simpa [parityGuess, hbit] using h)
  · rintro (rfl | rfl) <;>
      simp [parityGuess, additiveDistanceBit_eq, weightParity_zero, weightParity_unit]

private theorem parityGuess_average (m : ℕ) :
    additiveAverageSuccess (fun f => PMF.pure (parityGuess m (f 0))) = 1 / (2 : ℝ) ^ m := by
  have hne : (unit (0 : Fin (m + 1)) : Word (m + 1)) ≠ 0 := by
    intro h
    have hp := congrArg weightParity h
    rw [weightParity_unit, weightParity_zero] at hp
    exact (by decide : (1 : ZMod 2) ≠ 0) hp
  have hterm (a : Word (m + 1)) :
      (PMF.pure (parityGuess m (additiveDistanceBit a 0)) a).toReal =
        (if a = 0 then 1 else 0) + (if a = unit 0 then 1 else 0) := by
    rw [PMF.pure_apply, parityGuess_correct]
    by_cases h0 : a = 0 <;> by_cases h1 : a = unit 0 <;> simp_all
  unfold additiveAverageSuccess
  simp_rw [hterm]
  rw [Finset.sum_add_distrib]
  simpa only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, one_add_one_eq_two] using
    two_over_pow_succ m

/-- A single classical query at the all-zero word achieves the upper bound on average by
guessing one representative for each answer. -/
theorem additiveClassicalSuccess_oneQuery (m : ℕ) :
    ∃ t : BoolQueryTree (Word (m + 1)) (Word (m + 1)),
      t.MaxQueries = 1 ∧
        additiveAverageSuccess (fun f => PMF.pure (t.Run f).1) = 1 / (2 : ℝ) ^ m := by
  refine ⟨.ask 0 (.halt 0) (.halt (unit 0)), rfl, ?_⟩
  refine Eq.trans ?_ (parityGuess_average m)
  congr 1
  funext f
  cases hf : f 0 <;> simp [BoolQueryTree.Run, parityGuess, hf]

private theorem remove_query_weight {n : ℕ} (a : Word n) (ψ : QState (Word n)) :
    ApplyGate (BitOracleOn (additiveDistanceBit (0 : Word n)))
        (ApplyGate (BitOracleOn (additiveDistanceBit a)) (TensorState ψ (Ket false))) =
      TensorState ψ (Ket (additiveDistanceBit a 0)) := by
  funext p
  obtain ⟨x, b⟩ := p
  simp only [applyGate_bitOracleOn, BitFlip, TensorState]
  have hx : ((b ^^ additiveDistanceBit 0 x) ^^ additiveDistanceBit a x) =
      (b ^^ additiveDistanceBit a 0) := by
    rw [additiveDistanceBit_xor a x]
    cases additiveDistanceBit 0 x <;> cases additiveDistanceBit a 0 <;> cases b <;> decide
  rw [hx]
  cases additiveDistanceBit a 0 <;> cases b <;> simp [Ket]

private def placeParityGuess {m : ℕ} (p : Word (m + 1) × Bool) : Word (m + 1) × Bool :=
  (p.1 + parityGuess m p.2, p.2)

private theorem placeParityGuess_involutive (m : ℕ) :
    Function.Involutive (placeParityGuess (m := m)) := by
  rintro ⟨x, b⟩
  have hh : parityGuess m b + parityGuess m b = 0 := by
    funext i
    exact zmod2_add_self _
  change ((x + parityGuess m b) + parityGuess m b, b) = (x, b)
  rw [add_assoc, hh, add_zero]

private theorem bornDistribution_of_eq_ket {H : Type*} [Fintype H] [DecidableEq H]
    {ψ : QState H} {hψ : Normalized ψ} (i : H) (h : ψ = Ket i) :
    bornDistribution ψ hψ = PMF.pure i := by
  subst ψ
  exact bornDistribution_ket i

/-- One query to the original additive oracle attains the bound in the quantum model of
[MeyerPommersheim2009], §7. The query register is prepared by Walsh on the all-zero state and
the response starts at zero. Fixed unitary gates remove the query's parity from the response,
undo Walsh on the query register, and place the guess in the query register for measurement. -/
theorem additiveQuantumSuccess_oneQuery (m : ℕ) :
    ∃ (cs : List (AdjointStep (Word (m + 1) × Bool))) (hcs : WellFormedAdjointCircuit cs),
      adjointQueryCount cs = 1 ∧
        additiveAverageSuccess (additiveQuantumGuess BitOracleOn bitOracleOn_unitary cs hcs
          (TensorState (ApplyGate (walshGate (m + 1)) (Ket (0 : Word (m + 1)))) (Ket false))
          (normalized_tensorState
            (normalized_applyGate (walshGate_unitary (m + 1)) (normalized_ket 0))
            (normalized_ket false)) Prod.fst) = 1 / (2 : ℝ) ^ m := by
  let cs : List (AdjointStep (Word (m + 1) × Bool)) :=
    [.gate (permMatrix placeParityGuess),
     .gate (TensorGate (walshGate (m + 1))ᴴ 1),
     .gate (BitOracleOn (additiveDistanceBit 0)),
     .forward]
  have hcs : WellFormedAdjointCircuit cs := by
    simp only [cs, WellFormedAdjointCircuit.gate_cons_iff,
      WellFormedAdjointCircuit.forward_cons_iff, WellFormedAdjointCircuit.nil, and_true]
    exact ⟨permMatrix_unitary (placeParityGuess_involutive m),
      tensorGate_unitary (adjoint_unitary (walshGate_unitary (m + 1))) (Submonoid.one_mem _),
      bitOracleOn_unitary (additiveDistanceBit 0)⟩
  refine ⟨cs, hcs, rfl, ?_⟩
  have hwalsh : ApplyGate (walshGate (m + 1))ᴴ
      (ApplyGate (walshGate (m + 1)) (Ket (0 : Word (m + 1)))) = Ket (0 : Word (m + 1)) := by
    have hu := (Matrix.mem_unitaryGroup_iff'.mp (walshGate_unitary (m + 1)))
    rw [← applyGate_mul, ← Matrix.star_eq_conjTranspose, hu, applyGate_one]
  have hout (a : Word (m + 1)) :
      additiveQuantumGuess BitOracleOn bitOracleOn_unitary cs hcs
        (TensorState (ApplyGate (walshGate (m + 1)) (Ket (0 : Word (m + 1)))) (Ket false))
        (normalized_tensorState
          (normalized_applyGate (walshGate_unitary (m + 1)) (normalized_ket 0))
          (normalized_ket false)) Prod.fst (additiveDistanceBit a) =
        PMF.pure (parityGuess m (additiveDistanceBit a 0)) := by
    have hr : ApplyGate (evaluate (BitOracleOn (additiveDistanceBit a)) cs)
        (TensorState (ApplyGate (walshGate (m + 1)) (Ket (0 : Word (m + 1)))) (Ket false)) =
        Ket (parityGuess m (additiveDistanceBit a 0), additiveDistanceBit a 0) := by
      simp only [cs, evaluate, instructionMatrix, Matrix.mul_one, applyGate_mul]
      rw [remove_query_weight, applyGate_tensorGate, applyGate_one, hwalsh, tensorState_ket_ket,
        applyGate_permMatrix_ket (placeParityGuess_involutive m)]
      simp [placeParityGuess]
    unfold additiveQuantumGuess
    rw [bornDistribution_of_eq_ket _ hr, PMF.pure_map]
  unfold additiveAverageSuccess
  simp_rw [hout]
  exact parityGuess_average m

end Qatlib.Papers.HammingDist09.MainResults
