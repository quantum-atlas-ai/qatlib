/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Qatlib.Papers.BddDegreeCSP15.FourierTools.SourceModel
public import Qatlib.Papers.BddDegreeCSP15.FourierTools.SourceLemma22
public import Qatlib.Papers.BddDegreeCSP15.XorAlgorithms.SourceOddNegation
public import Qatlib.Papers.BddDegreeCSP15.InfluenceAlgo.SourceLinearMass
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FinCases

@[expose] public section


/-!
# BddDegreeCSP15 legacy-contract regression tests

arXiv:1505.03424v2 (Barak–Moitra–O'Donnell–Raghavendra–Regev–Steurer–
Trevisan–Vijayaraghavan–Witmer–Wright), "Beating the random assignment on
constraint satisfaction problems of bounded degree".

Positive cases exercise the migrated model on concrete instances: the AND
predicate on two signs realises Lemma 2.2 with exact variance `1/16`; the
linear-mass step of Lemma 4.3 evaluates on a concrete degree-one
polynomial; the `x` vs `¬x` step of Theorem 1.1 yields a witness on a
one-constraint instance.

Negative cases refute the earlier formal statements of Theorems 1.1 and 1.2
under their hypotheses — `0 < δ`, `0 < I.D`,
instance well-formedness — admit *contradictory* instances (two opposed
`k = 1` constraints with advantage `P ≡ 0`; two complementary predicates
on triangle-free scopes with `val ≡ μ ≡ 1/2`), for which no assignment can
beat the random value by `c/√D > 0`, so `successProb = 0 < 1 − δ`.
The source paper's guarantees exclude these instances.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace QatlibTests.BddDegreeCSP15Regression

open Qatlib.Papers.BddDegreeCSP15.FourierTools
open Qatlib.Papers.BddDegreeCSP15.XorAlgorithms
open Qatlib.Papers.BddDegreeCSP15.InfluenceAlgo

/-! ## Enumeration helpers for the four-point cube -/

/-- The sign cube `SignCube 2`, enumerated as `Fin 4`. -/
def cube2Fin : (Fin 2 → Bool) ≃ Fin 4 where
  toFun x := if x 0 then (if x 1 then 3 else 2) else (if x 1 then 1 else 0)
  invFun i :=
    match i with
    | 0 => ![false, false]
    | 1 => ![false, true]
    | 2 => ![true, false]
    | 3 => ![true, true]
  left_inv := by
    intro x
    cases h0 : x 0 <;> cases h1 : x 1 <;> simp [funext_iff, h0, h1]
  right_inv := by intro i; fin_cases i <;> simp

/-- Every sum over the four-point sign cube expands over its elements. -/
theorem sum_cube2 (g : SignCube 2 → ℝ) :
    ∑ x, g x = g ![false, false] + g ![false, true] + g ![true, false] + g ![true, true] := by
  rw [Fintype.sum_equiv cube2Fin g (fun i => g (cube2Fin.symm i)) (fun x => by simp),
    Fin.sum_univ_four]
  simp [cube2Fin]

/-- The four-point sign cube has four elements. -/
theorem card_cube2 : Fintype.card (SignCube 2) = 4 := by decide

/-! ## Positive case: Lemma 2.2 on the AND predicate -/

/-- The AND predicate on two signs, `{0,1}`-valued. -/
def and2P : SignCube 2 → ℝ := fun x => if x 0 && x 1 then 1 else 0

/-- The AND predicate is `{0,1}`-valued. -/
theorem and2P_cases (x : SignCube 2) : and2P x = 0 ∨ and2P x = 1 := by
  unfold and2P
  cases x 0 <;> cases x 1 <;> simp

/-- The AND predicate depends on every coordinate. -/
theorem and2P_dep (j : Fin 2) :
    ∃ x, and2P (setCoord x j true) ≠ and2P (setCoord x j false) := by
  fin_cases j
  · exact ⟨![false, true], by norm_num [and2P, setCoord, Function.update]⟩
  · exact ⟨![true, false], by norm_num [and2P, setCoord, Function.update]⟩

/-- Lemma 2.2 instantiated on the AND predicate: the `2^{-r}/16` variance
lower bound holds for the discrete derivative in every coordinate. -/
theorem and2_lemma22 (i : Fin 2) :
    (1/16) / (2 : ℝ) ^ 2 ≤ variance (deriv and2P i) :=
  lemma_2_2_variance_deriv 2 (by norm_num) and2P and2P_cases and2P_dep i

/-- Exact evaluation: `∂₀ AND` takes the values `1/2, 0, 1/2, 0` on the
cube, so its variance is exactly `1/16` — well above the Lemma 2.2 bound
`1/64`. -/
theorem and2_deriv0_variance : variance (deriv and2P 0) = 1/16 := by
  have havg : avg (deriv and2P 0) = 1/4 := by
    rw [avg_def, sum_cube2, card_cube2]
    norm_num [deriv, and2P, setCoord, Function.update]
  rw [variance_def, havg, avg_def, sum_cube2, card_cube2]
  norm_num [deriv, and2P, setCoord, Function.update]

/-! ## Positive case: linear-mass step on a concrete polynomial -/

/-- The coefficient function of the concrete polynomial: `3·x₀ − 2·x₁`. -/
def twoLinCoeff : Finset (Fin 2) → ℝ :=
  fun S => if S = ({0} : Finset (Fin 2)) then 3 else if S = {1} then -2 else 0

/-- A concrete degree-one polynomial with linear coefficients `3` and `−2`. -/
def twoLin : BoolPoly 2 1 where
  coeff := twoLinCoeff
  degree_le := by
    intro S hS
    by_cases h0 : S = ({0} : Finset (Fin 2))
    · simp [h0]
    · by_cases h1 : S = ({1} : Finset (Fin 2))
      · simp [h1]
      · simp [twoLinCoeff, h0, h1] at hS

/-- The concrete polynomial has linear mass `5`. -/
theorem twoLin_linearMass : twoLin.linearMass = 5 := by
  norm_num [BoolPoly.linearMass, BoolPoly.linearCoeff, twoLinCoeff, twoLin,
    Fin.sum_univ_two]

/-- The linear-mass sign-maximisation step (Lemma 4.3, first step)
evaluates on the concrete polynomial. -/
theorem twoLin_sign_max :
    (∑ i : Fin 2, twoLin.linearCoeff i * (if 0 ≤ twoLin.linearCoeff i then (1 : ℝ) else -1))
      = 5 := by
  rw [linear_part_sign_max]
  exact twoLin_linearMass

/-! ## Positive case: `x` vs `¬x` step on a one-constraint instance -/

/-- The scope family of the one-constraint instance. -/
def oneVarScope : Fin 1 → Finset (Fin 2) := fun _ => {0}

/-- The sign family of the one-constraint instance. -/
def oneVarSign : Fin 1 → ℝ := fun _ => 1

/-- A one-constraint Max-1XOR instance: `x₀ = 1` on two variables. -/
def oneVarKXOR : MaxKXORInstance 2 1 where
  m := 1
  scope := oneVarScope
  sign := oneVarSign
  arity := by intro ℓ; simp [Finset.card_singleton, oneVarScope]
  sign_unit := by
    intro ℓ
    show |(1 : ℝ)| = 1
    norm_num
  D := 1
  degree_le := by
    intro i
    fin_cases i <;> decide

/-- The all-true assignment has advantage `1/2` on the one-constraint
instance. -/
theorem oneVar_advantage_tt : oneVarKXOR.advantage ![true, false] = 1/2 := by
  have hsum : ∑ ℓ : Fin 1, oneVarSign ℓ
      * ∏ j ∈ oneVarScope ℓ, signOfBool (![true, false] j) = 1 := by
    rw [Fin.sum_univ_one]
    norm_num [oneVarSign, oneVarScope, Finset.prod_singleton]
  rw [MaxKXORInstance.advantage]
  have h : ∑ ℓ : Fin oneVarKXOR.m, oneVarKXOR.sign ℓ
      * ∏ j ∈ oneVarKXOR.scope ℓ, signOfBool (![true, false] j) = 1 := hsum
  rw [h]
  norm_num [oneVarKXOR]

/-- The `x` vs `¬x` step of Theorem 1.1 yields an assignment with
advantage at least `1/2`. -/
theorem oneVar_odd_negation_yields :
    ∃ y : SignCube 2, (1/2 : ℝ) ≤ oneVarKXOR.advantage y := by
  refine theorem_1_1_odd_negation 2 1 oneVarKXOR (by norm_num) (1/2) ![true, false] ?_
  rw [oneVar_advantage_tt]
  norm_num

/-! ## Counterexample to the earlier formal statement of Theorem 1.1 -/

/-- The sign family of the contradictory instance: `+1` then `−1`. -/
def contraSign : Fin 2 → ℝ := fun l => if l = 0 then 1 else -1

/-- The scope family of the contradictory instance: both constraints on
`x₀`. -/
def contraScope : Fin 2 → Finset (Fin 1) := fun _ => {0}

/-- The contradictory Max-kXOR instance on one variable: `x₀ = +1` and
`x₀ = −1` at once.  It satisfies every legacy hypothesis of Theorem 1.1
(unit signs, arity `k = 1`, degree bound `D = 2`), yet its advantage
polynomial is identically zero. -/
def contradictoryKXOR : MaxKXORInstance 1 1 where
  m := 2
  scope := contraScope
  sign := contraSign
  arity := by intro ℓ; simp [Finset.card_singleton, contraScope]
  sign_unit := by
    intro ℓ
    show |(if ℓ = 0 then (1 : ℝ) else -1)| = 1
    by_cases h : ℓ = 0
    · simp [h]
    · simp [h]
  D := 2
  degree_le := by
    intro i
    fin_cases i
    decide

/-- The contradictory instance has identically zero advantage: the two
constraints cancel at every assignment. -/
theorem contradictoryKXOR_advantage_zero (x : SignCube 1) :
    contradictoryKXOR.advantage x = 0 := by
  have hsum : ∑ ℓ : Fin 2, contraSign ℓ
      * ∏ j ∈ contraScope ℓ, signOfBool (x j) = 0 := by
    rw [Fin.sum_univ_two]
    norm_num [contraSign, contraScope, Finset.prod_singleton]
  rw [MaxKXORInstance.advantage]
  have h : ∑ ℓ : Fin contradictoryKXOR.m, contradictoryKXOR.sign ℓ
      * ∏ j ∈ contradictoryKXOR.scope ℓ, signOfBool (x j) = 0 := hsum
  rw [h]
  norm_num [contradictoryKXOR]

/-- The legacy Theorem 1.1 statement is refuted as stated: for *every*
`c > 0`, the contradictory instance (all legacy hypotheses satisfied,
`0 < δ = 1/2`, `0 < D`) makes the success event empty, so
`successProb = 0 < 1 − δ`.  The legacy statement quantifies over *all*
instances and drops the source's exclusion of contradictory instances. -/
theorem legacy_theorem_1_1_fails :
    ¬ ∃ (c : ℝ), 0 < c ∧
      ∀ (n k : ℕ) (I : MaxKXORInstance n k) (δ : ℝ),
        0 < δ → 0 < I.D →
        ∃ alg : RandomizedAlgorithm n,
          PolyTimeBound I.m n k alg ∧
          1 - δ ≤ successProb alg
            (fun x => decide (c / Real.sqrt (I.D : ℝ) ≤ |I.advantage x|)) := by
  rintro ⟨c, hc0, hmain⟩
  obtain ⟨alg, -, hsucc⟩ := hmain 1 1 contradictoryKXOR (1/2) (by norm_num) (by decide)
  have hcpos : 0 < c / Real.sqrt (2 : ℝ) :=
    div_pos hc0 (Real.sqrt_pos.2 (by norm_num))
  have hsum : ∀ r : Fin alg.randBits → Bool,
      (if decide (c / Real.sqrt ((contradictoryKXOR.D : ℝ))
            ≤ |contradictoryKXOR.advantage (alg.run r)|)
        then (1 : ℝ) else 0) = 0 := by
    intro r
    have hfalse : decide (c / Real.sqrt ((contradictoryKXOR.D : ℝ))
        ≤ |contradictoryKXOR.advantage (alg.run r)|) = false := by
      rw [decide_eq_false_iff_not, contradictoryKXOR_advantage_zero, abs_zero]
      show c / Real.sqrt (2 : ℝ) ≤ 0 → False
      exact fun h => not_le.2 hcpos h
    rw [hfalse]
    rfl
  rw [show successProb alg
      (fun x => decide (c / Real.sqrt ((contradictoryKXOR.D : ℝ))
        ≤ |contradictoryKXOR.advantage x|)) = 0 from by
      unfold successProb
      rw [Finset.sum_congr rfl (fun r _ => hsum r), Finset.sum_const_zero, zero_div]] at hsucc
  exact absurd hsucc (by norm_num)

/-! ## Counterexample to the earlier formal statement of Theorem 1.2 -/

/-- First complementary constraint: `x₀` itself, on scope `{0,1}`. -/
def complPred0 : Constraint 3 where
  scope := {0, 1}
  pred := fun x => if x 0 = true then 1 else 0
  pred01 := by
    intro x
    show (if x 0 = true then (1 : ℝ) else 0) = 0 ∨ (if x 0 = true then (1 : ℝ) else 0) = 1
    by_cases hx : x 0 = true
    · simp [hx]
    · simp [hx]

/-- Second complementary constraint: `¬x₀`, on scope `{0,2}`. -/
def complPred1 : Constraint 3 where
  scope := {0, 2}
  pred := fun x => if x 0 = true then 0 else 1
  pred01 := by
    intro x
    show (if x 0 = true then (0 : ℝ) else 1) = 0 ∨ (if x 0 = true then (0 : ℝ) else 1) = 1
    by_cases hx : x 0 = true
    · simp [hx]
    · simp [hx]

/-- The constraint family of the degenerate instance. -/
def degConstraints : Fin 2 → Constraint 3 := fun l => if l = 0 then complPred0 else complPred1

/-- The degenerate triangle-free instance: two complementary predicates on
scopes `{0,1}` and `{0,2}` (intersection `{0}`, so triangle-free).  Exactly
one constraint is satisfied by every assignment, so `val ≡ μ ≡ 1/2`; no
assignment beats `μ` by any positive amount. -/
def degenerateCSP : CSPInstance 3 2 where
  m := 2
  constraints := degConstraints
  arity_lower := by intro ℓ; fin_cases ℓ <;> decide
  arity_upper := by intro ℓ; fin_cases ℓ <;> decide
  D := 2
  degree_le := by
    intro i
    fin_cases i <;> decide
  triangle_free := by
    constructor
    · intro a b hab
      fin_cases a <;> fin_cases b <;>
        first
          | exact absurd rfl hab
          | decide
    · rintro ⟨a, b, c, hab, hbc, hac, -, -, -⟩
      fin_cases a <;> fin_cases b <;> fin_cases c <;>
        first
          | exact absurd rfl hab
          | exact absurd rfl hbc
          | exact absurd rfl hac

/-- On the degenerate instance exactly one of the two complementary
predicates fires, so every assignment has value `1/2`. -/
theorem degSum_one (x : SignCube 3) :
    ∑ ℓ : Fin 2, (degConstraints ℓ).pred x = 1 := by
  rw [Fin.sum_univ_two]
  cases hx : x 0 <;> norm_num [degConstraints, complPred0, complPred1, hx]

theorem degenerateCSP_val (x : SignCube 3) : degenerateCSP.val x = 1/2 := by
  rw [CSPInstance.val]
  have h : ∑ ℓ : Fin degenerateCSP.m, (degenerateCSP.constraints ℓ).pred x = 1 :=
    degSum_one x
  rw [h]
  norm_num [degenerateCSP]

/-- The random-assignment value of the degenerate instance is also `1/2`. -/
theorem degenerateCSP_mu : degenerateCSP.mu = 1/2 := by
  have h8 : Fintype.card (SignCube 3) = 8 := by decide
  rw [CSPInstance.mu]
  simp only [degenerateCSP_val]
  rw [avg_def, Finset.sum_const, Finset.card_univ, h8]
  norm_num

/-- The legacy Theorem 1.2 statement is refuted as stated: for *every*
`c > 0`, the degenerate instance (triangle-free, degree `D = 2`, all
legacy hypotheses satisfied, `0 < δ = 1/2`) has `val ≡ μ ≡ 1/2`, so the
success event `val ≥ μ + c/√D` is empty and `successProb = 0 < 1 − δ`.
The legacy statement quantifies over all triangle-free instances and
drops the source's exclusion of instances with `val ≡ μ`. -/
theorem legacy_theorem_1_2_fails :
    ¬ ∃ (c : ℝ), 0 < c ∧
      ∀ (n k : ℕ) (I : CSPInstance n k) (δ : ℝ),
        0 < δ → 0 < I.D →
        ∃ alg : RandomizedAlgorithm n,
          PolyTimeBound I.m n k alg ∧
          1 - δ ≤ successProb alg
            (fun x => decide (I.mu + c / Real.sqrt (I.D : ℝ) ≤ I.val x)) := by
  rintro ⟨c, hc0, hmain⟩
  obtain ⟨alg, -, hsucc⟩ := hmain 3 2 degenerateCSP (1/2) (by norm_num) (by decide)
  have hcpos : 0 < c / Real.sqrt (2 : ℝ) :=
    div_pos hc0 (Real.sqrt_pos.2 (by norm_num))
  have hsum : ∀ r : Fin alg.randBits → Bool,
      (if decide (degenerateCSP.mu + c / Real.sqrt ((degenerateCSP.D : ℝ))
            ≤ degenerateCSP.val (alg.run r))
        then (1 : ℝ) else 0) = 0 := by
    intro r
    have hfalse : decide (degenerateCSP.mu + c / Real.sqrt ((degenerateCSP.D : ℝ))
        ≤ degenerateCSP.val (alg.run r)) = false := by
      rw [decide_eq_false_iff_not, degenerateCSP_mu, degenerateCSP_val]
      show ¬ (1/2 + c / Real.sqrt (2 : ℝ) ≤ 1/2)
      intro h
      linarith
    rw [hfalse]
    rfl
  rw [show successProb alg
      (fun x => decide (degenerateCSP.mu + c / Real.sqrt ((degenerateCSP.D : ℝ))
        ≤ degenerateCSP.val x)) = 0 from by
      unfold successProb
      rw [Finset.sum_congr rfl (fun r _ => hsum r), Finset.sum_const_zero, zero_div]] at hsucc
  exact absurd hsucc (by norm_num)

end QatlibTests.BddDegreeCSP15Regression
