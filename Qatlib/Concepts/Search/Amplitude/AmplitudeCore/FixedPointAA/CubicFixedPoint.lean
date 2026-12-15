/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Foundations.Information.Instruments.InstrumentCore.ProjectiveMeasurementLaws
public import Qatlib.Foundations.Information.States.PureStateMath.Reflection.ReflectionLaws
import Mathlib.Tactic.LinearCombination

/-!
# Cubic fixed-point amplification on a finite register

A phase of sixty degrees on the good subspace and on the prepared vector
cubes the failure probability. The recursive access word uses the preparation,
its inverse, and the two selective phase operations. Its error and access
recurrences concern the finite ideal operations supplied to the word.
-/

@[expose] public section

namespace Qatlib.Concepts.AmplitudeCore.FixedPointAA

open Matrix
open Qatlib.Foundations.BornMetrics.EventProbability
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The complex phase at sixty degrees. -/
noncomputable def sixtyPhase : ℂ := ⟨1 / 2, Real.sqrt 3 / 2⟩

/-- The sixty-degree phase has unit magnitude. -/
theorem norm_sixty_phase : ‖sixtyPhase‖ = 1 := by
  have hs : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hn : ‖sixtyPhase‖ ^ 2 = 1 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    dsimp [sixtyPhase]
    nlinarith
  nlinarith [norm_nonneg sixtyPhase]

/-- The sixty-degree phase satisfies the quadratic of a primitive sixth root. -/
theorem sixty_phase_quadratic : sixtyPhase ^ 2 - sixtyPhase + 1 = 0 := by
  have hs : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  apply Complex.ext <;>
    simp [sixtyPhase, pow_two, Complex.mul_re, Complex.mul_im] <;> nlinarith

/-- Multiply the selected projector component by a phase and fix the complementary component. -/
noncomputable def selectivePhase (P : Matrix I I ℂ) (z : ℂ) : Matrix I I ℂ :=
  1 + (z - 1) • P

/-- An orthogonal projector and a unit-modulus phase give a unitary selective operation. -/
theorem selective_phase_unitary {P : Matrix I I ℂ} (hP : IsOrthogonalProjector P)
    {z : ℂ} (hz : ‖z‖ = 1) : selectivePhase P z ∈ Matrix.unitaryGroup I ℂ := by
  have hstar : Pᴴ = P := hP.2
  have hid : P * P = P := hP.1
  have hscalar : z * star z = 1 := by
    change z * (starRingEnd ℂ) z = 1
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]
    norm_num
  apply Matrix.mem_unitaryGroup_iff.mpr
  change selectivePhase P z * (selectivePhase P z)ᴴ = 1
  simp only [selectivePhase, Matrix.conjTranspose_add, Matrix.conjTranspose_one,
    Matrix.conjTranspose_smul, hstar, add_mul, mul_add, one_mul, mul_one,
    Matrix.mul_smul, Matrix.smul_mul, smul_smul, hid]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, star_sub, star_one]
  linear_combination P i j * hscalar

/-- Conjugating the seed phase by a unitary gives the phase on the prepared vector. -/
theorem prepared_selective_phase (A : Matrix I I ℂ) (seed : QState I)
    (hA : A ∈ Matrix.unitaryGroup I ℂ) (z : ℂ) :
    A * selectivePhase (outerProduct seed) z * Aᴴ =
      selectivePhase (outerProduct (A *ᵥ seed)) z := by
  have hout : A * outerProduct seed * Aᴴ = outerProduct (A *ᵥ seed) := by
    change A * Matrix.vecMulVec seed (fun i => star (seed i)) * Aᴴ =
      Matrix.vecMulVec (A *ᵥ seed) (fun i => star ((A *ᵥ seed) i))
    rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul]
    congr 1
    funext j
    simp [Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, mul_comm]
  have hAA : A * Aᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hA
  simp only [selectivePhase, mul_add, mul_one, add_mul, Matrix.mul_smul, Matrix.smul_mul, hAA, hout]

/-- The marked and prepared selective phases cube the complementary Born mass. -/
theorem sixty_phase_cubes_failure (P : Matrix I I ℂ) (hP : IsOrthogonalProjector P)
    (ψ : QState I) (hψ : Normalized ψ) :
    ProjectiveBranchMass P false
      ((selectivePhase (outerProduct ψ) sixtyPhase * selectivePhase P sixtyPhase) *ᵥ ψ) =
        ProjectiveBranchMass P false ψ ^ 3 := by
  let Q : Matrix I I ℂ := 1 - P
  let m := ProjectiveBranchMass P true ψ
  let b := ProjectiveBranchMass P false ψ
  let y := selectivePhase P sixtyPhase *ᵥ ψ
  have hsum : b + m = 1 := (projectiveBranchMass_add hP ψ).trans (measureProb_univ hψ)
  have hb : 0 ≤ b := projectiveBranchMass_nonneg P false ψ
  have hstar : Pᴴ = P := hP.2
  have hid : P * P = P := hP.1
  have hqp : Q * P = 0 := by simp [Q, sub_mul, hid]
  have hy : y = ψ + (sixtyPhase - 1) • (P *ᵥ ψ) := by
    simp [y, selectivePhase, Matrix.add_mulVec, Matrix.smul_mulVec]
  have hqy : Q *ᵥ y = Q *ᵥ ψ := by
    rw [hy, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hqp,
      zero_mulVec, smul_zero, add_zero]
  have hm : Inner ψ (P *ᵥ ψ) = (m : ℂ) := by
    calc
      _ = Inner (P *ᵥ ψ) (P *ᵥ ψ) := by
        rw [inner_mulVec_left_rect, hstar, Matrix.mulVec_mulVec, hid]
      _ = _ := by
        rw [inner_self, ← Complex.ofReal_sum]
        rfl
  have hinner : Inner ψ y = 1 + (sixtyPhase - 1) * (m : ℂ) := by
    rw [hy]
    have hin : Inner ψ (ψ + (sixtyPhase - 1) • (P *ᵥ ψ)) =
        Inner ψ ψ + (sixtyPhase - 1) * Inner ψ (P *ᵥ ψ) := by
      simp [Qatlib.Foundations.PureStateMath.Inner, dotProduct_add, dotProduct_smul]
    rw [hin, inner_self_eq_one hψ, hm]
  have hcoeff :
      1 + (sixtyPhase - 1) * (1 + (sixtyPhase - 1) * (m : ℂ)) = sixtyPhase * (b : ℂ) := by
    have hb' : (b : ℂ) = 1 - (m : ℂ) := by exact_mod_cast (eq_sub_of_add_eq hsum)
    rw [hb']
    linear_combination (m : ℂ) * sixty_phase_quadratic
  have hbranch :
      Q *ᵥ (selectivePhase (outerProduct ψ) sixtyPhase *ᵥ y) =
        (sixtyPhase * (b : ℂ)) • (Q *ᵥ ψ) := by
    rw [selectivePhase, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
      outerProduct_mulVec, smul_smul, Matrix.mulVec_add, Matrix.mulVec_smul, hqy, hinner, ← hcoeff,
      add_smul, one_smul]
  change MeasureProb (Q *ᵥ ((selectivePhase (outerProduct ψ) sixtyPhase *
    selectivePhase P sixtyPhase) *ᵥ ψ)) Finset.univ = b ^ 3
  rw [← Matrix.mulVec_mulVec, hbranch, measureProb_smul, norm_mul, norm_sixty_phase, one_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hb]
  change b ^ 2 * b = b ^ 3
  ring

/-- A recursive level uses two forward copies and one adjoint copy of the preceding preparation. -/
noncomputable def cubicPreparation (A : Matrix I I ℂ) (seed : QState I) (P : Matrix I I ℂ) :
    ℕ → Matrix I I ℂ
  | 0 => A
  | t + 1 =>
    let W := cubicPreparation A seed P t
    W * selectivePhase (outerProduct seed) sixtyPhase * Wᴴ * selectivePhase P sixtyPhase * W

/-- Every recursive word is unitary with an orthogonal good projector and a normalized seed. -/
theorem cubic_preparation_unitary {A : Matrix I I ℂ} (hA : A ∈ Matrix.unitaryGroup I ℂ)
    {P : Matrix I I ℂ} (hP : IsOrthogonalProjector P) {seed : QState I} (hs : Normalized seed)
    (t : ℕ) : cubicPreparation A seed P t ∈ Matrix.unitaryGroup I ℂ := by
  induction t with
  | zero => exact hA
  | succ t ih =>
    let W := cubicPreparation A seed P t
    have hAdj : Wᴴ ∈ Matrix.unitaryGroup I ℂ := by
      rw [← Matrix.star_eq_conjTranspose]
      exact Unitary.star_mem ih
    exact mul_mem (mul_mem (mul_mem (mul_mem ih
      (selective_phase_unitary (isOrthogonalProjector_outerProduct hs) norm_sixty_phase)) hAdj)
      (selective_phase_unitary hP norm_sixty_phase)) ih

/-- After `t` recursive levels, the initial failure mass has exponent `3^t`. -/
theorem cubic_preparation_failure {A : Matrix I I ℂ} (hA : A ∈ Matrix.unitaryGroup I ℂ)
    {P : Matrix I I ℂ} (hP : IsOrthogonalProjector P) {seed : QState I} (hs : Normalized seed)
    (t : ℕ) :
    ProjectiveBranchMass P false (cubicPreparation A seed P t *ᵥ seed) =
      ProjectiveBranchMass P false (A *ᵥ seed) ^ (3 ^ t) := by
  induction t with
  | zero => simp [cubicPreparation]
  | succ t ih =>
    let W := cubicPreparation A seed P t
    have hw := cubic_preparation_unitary hA hP hs t
    have hnorm : Normalized (W *ᵥ seed) := normalized_applyGate hw hs
    change ProjectiveBranchMass P false
      ((W * selectivePhase (outerProduct seed) sixtyPhase * Wᴴ *
        selectivePhase P sixtyPhase * W) *ᵥ seed) = _
    rw [← Matrix.mulVec_mulVec, prepared_selective_phase W seed hw, sixty_phase_cubes_failure P hP _ hnorm]
    change (ProjectiveBranchMass P false (cubicPreparation A seed P t *ᵥ seed)) ^ 3 = _
    rw [ih, ← pow_mul, pow_succ]

/-- A lower bound on the initial success amplitude gives a monotone lower bound
on the prepared state's success at every recursive level. -/
theorem cubic_preparation_success_lower_bound {A : Matrix I I ℂ}
    (hA : A ∈ Matrix.unitaryGroup I ℂ) {P : Matrix I I ℂ} (hP : IsOrthogonalProjector P)
    {seed : QState I} (hs : Normalized seed) {δ : ℝ}
    (hδ : 0 ≤ δ) (hm : δ ≤ Real.sqrt (ProjectiveBranchMass P true (A *ᵥ seed))) (t : ℕ) :
    1 - (1 - δ ^ 2) ^ (3 ^ t) ≤ ProjectiveBranchMass P true (cubicPreparation A seed P t *ᵥ seed) := by
  have hnorm : Normalized (A *ᵥ seed) := normalized_applyGate hA hs
  have hnorm' : Normalized (cubicPreparation A seed P t *ᵥ seed) :=
    normalized_applyGate (cubic_preparation_unitary hA hP hs t) hs
  have hsum := (projectiveBranchMass_add hP (A *ᵥ seed)).trans (measureProb_univ hnorm)
  have hsum' := (projectiveBranchMass_add hP (cubicPreparation A seed P t *ᵥ seed)).trans
    (measureProb_univ hnorm')
  have hδsq : δ ^ 2 ≤ ProjectiveBranchMass P true (A *ᵥ seed) := by
    calc
      _ ≤ (Real.sqrt (ProjectiveBranchMass P true (A *ᵥ seed))) ^ 2 :=
        pow_le_pow_left₀ hδ hm 2
      _ = _ := Real.sq_sqrt (projectiveBranchMass_nonneg P true _)
  have hbase : ProjectiveBranchMass P false (A *ᵥ seed) ≤ 1 - δ ^ 2 := by linarith
  have hpow := pow_le_pow_left₀ (projectiveBranchMass_nonneg P false _) hbase (3 ^ t)
  rw [cubic_preparation_failure hA hP hs t] at hsum'
  linarith

/-- On the real amplitude interval the certified lower bound increases with recursion depth. -/
theorem cubic_lower_bound_monotone {δ : ℝ} (hδ : 0 ≤ δ) (hd : δ ≤ 1) :
    Monotone fun t : ℕ => 1 - (1 - δ ^ 2) ^ (3 ^ t) := by
  intro a b hab
  have hsq : δ ^ 2 ≤ (1 : ℝ) := by
    simpa using pow_le_pow_left₀ hδ hd 2
  apply sub_le_sub_left
  exact pow_le_pow_of_le_one (sub_nonneg.mpr hsq) (by nlinarith)
    (Nat.pow_le_pow_right (by decide) hab)

/-- The successful branch of a rank-one mark gives the squared fidelity with that target. -/
theorem rank_one_success_is_fidelity (target ψ : QState I) (ht : Normalized target) :
    ProjectiveBranchMass (outerProduct target) true ψ = ‖Inner target ψ‖ ^ 2 := by
  change MeasureProb (outerProduct target *ᵥ ψ) Finset.univ = _
  rw [outerProduct_mulVec, measureProb_smul, measureProb_univ ht, mul_one]

/-- Addresses of the preparation unitary and the two selective phase operations. -/
inductive Access where
  | preparation
  | seedPhase
  | goodPhase
  deriving DecidableEq, Repr

/-- An access and a flag selecting its inverse. -/
abbrev SignedAccess := Access × Bool

/-- Reverse a word and invert each of its accesses. -/
def inverseAccessWord (word : List SignedAccess) : List SignedAccess :=
  word.reverse.map fun x => (x.1, !x.2)

/-- The recursive word with preparation and selective phase accesses explicitly listed. -/
def cubicAccessWord : ℕ → List SignedAccess
  | 0 => [(.preparation, false)]
  | t + 1 =>
    let w := cubicAccessWord t
    w ++ [(.seedPhase, false)] ++ inverseAccessWord w ++ [(.goodPhase, false)] ++ w

/-- Count both access directions to the specified operation. -/
def countAccess (op : Access) (word : List SignedAccess) : ℕ :=
  word.countP fun x => decide (x.1 = op)

/-- One recursive level uses three copies of every previous access and adds
one access to each selective phase operation. -/
theorem count_access_succ (op : Access) (t : ℕ) :
    countAccess op (cubicAccessWord (t + 1)) =
      3 * countAccess op (cubicAccessWord t) + if op = .preparation then 0 else 1 := by
  have happ (a b : List SignedAccess) :
      countAccess op (a ++ b) = countAccess op a + countAccess op b :=
    List.countP_append
  have hinv (w : List SignedAccess) : countAccess op (inverseAccessWord w) = countAccess op w := by
    simp only [countAccess, inverseAccessWord, List.countP_map, List.countP_reverse]
    rfl
  simp only [cubicAccessWord, happ, hinv]
  cases op <;> simp [countAccess] <;> omega

/-- A depth-`t` word uses exactly `3^t` preparation accesses and
`(3^t - 1) / 2` accesses to each selective phase, counting adjoints. -/
theorem cubic_access_budget (t : ℕ) :
    countAccess .preparation (cubicAccessWord t) = 3 ^ t ∧
    2 * countAccess .seedPhase (cubicAccessWord t) + 1 = 3 ^ t ∧
    2 * countAccess .goodPhase (cubicAccessWord t) + 1 = 3 ^ t := by
  induction t with
  | zero => decide
  | succ t ih =>
    obtain ⟨hprep, hseed, hgood⟩ := ih
    simp [count_access_succ, pow_succ]
    omega

/-- Interpret a signed access by the chosen operator or its adjoint. -/
noncomputable def evalAccess (operations : Access → Matrix I I ℂ) (x : SignedAccess) :
    Matrix I I ℂ :=
  if x.2 then (operations x.1)ᴴ else operations x.1

/-- Interpret the access list in matrix product order. -/
noncomputable def evalAccessWord (operations : Access → Matrix I I ℂ)
    (word : List SignedAccess) : Matrix I I ℂ :=
  (word.map (evalAccess operations)).prod

/-- Concatenating access lists multiplies the corresponding operators. -/
theorem eval_access_append (ops : Access → Matrix I I ℂ) (a b : List SignedAccess) :
    evalAccessWord ops (a ++ b) = evalAccessWord ops a * evalAccessWord ops b := by
  simp [evalAccessWord, List.prod_append]

/-- The reversed and inverted word implements the adjoint operator. -/
theorem eval_inverse_access_word (ops : Access → Matrix I I ℂ) (word : List SignedAccess) :
    evalAccessWord ops (inverseAccessWord word) = (evalAccessWord ops word)ᴴ := by
  induction word with
  | nil => simp [evalAccessWord, inverseAccessWord]
  | cons x rest ih =>
    have hx : evalAccess ops (x.1, !x.2) = (evalAccess ops x)ᴴ := by
      obtain ⟨a, b⟩ := x
      cases b <;> simp [evalAccess]
    rw [show inverseAccessWord (x :: rest) = inverseAccessWord rest ++ [(x.1, !x.2)] by
      simp [inverseAccessWord], eval_access_append, ih]
    simp [evalAccessWord, hx, Matrix.conjTranspose_mul]

/-- The explicitly counted access word evaluates to the recursive amplification operator. -/
theorem cubic_access_word_evaluates (A : Matrix I I ℂ) (seed : QState I)
    (P : Matrix I I ℂ) (t : ℕ) :
    let ops : Access → Matrix I I ℂ := fun kind =>
      match kind with
      | .preparation => A
      | .seedPhase => selectivePhase (outerProduct seed) sixtyPhase
      | .goodPhase => selectivePhase P sixtyPhase
    evalAccessWord ops (cubicAccessWord t) = cubicPreparation A seed P t := by
  let ops : Access → Matrix I I ℂ
    | .preparation => A
    | .seedPhase => selectivePhase (outerProduct seed) sixtyPhase
    | .goodPhase => selectivePhase P sixtyPhase
  change evalAccessWord ops (cubicAccessWord t) = cubicPreparation A seed P t
  induction t with
  | zero => simp [cubicAccessWord, cubicPreparation, evalAccessWord, evalAccess, ops]
  | succ t ih =>
    simp only [cubicAccessWord, cubicPreparation, eval_access_append, eval_inverse_access_word, ih]
    simp [evalAccessWord, evalAccess, ops, Matrix.mul_assoc]

end Qatlib.Concepts.AmplitudeCore.FixedPointAA
