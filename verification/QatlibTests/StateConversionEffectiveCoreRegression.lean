/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Foundations.PureStateMath.Qubit
public import Qatlib.Concepts.ConversionCore.WitnessCompile.StateConversionEffective

@[expose] public section


namespace QatlibTests.StateConversionEffectiveCoreRegression
open Qatlib.Concepts.QlsReadoutSpec.Amplification
open Qatlib.Concepts.PhaseErrorBound.PhaseErrorSum
open Qatlib.Concepts.GramQueryCore.LowerBoundTools

/-!
# Strict consumer for the effective state-conversion construction

This file is the strict consumer of the effective construction interface.
It exercises the *actual* objects that the package builds:

* the effective rational rectangular filtered γ₂ generator: its witness
  data, its budget, the **executable** rational feasibility test (including a
  rejected candidate), the two-sided value bracket, and the ε-optimality theorem.
* the source-frame adaptation of the fixed-gate engine: the native
  program of a synthesis word, its cost ledger, the zero padded-frame operator
  error on the engine's primitive subdomain, and the engine's own emitted word.
* the general-`d` rational → native emitter: legality, the absence of any
  oracle call, the gate count, the width, and the fact that the emitted program is
  a function of the public frame geometry only.
* the numerical-access → native emitter: the shared program shape with
  the rational path, the preservation of the public problem data under
  rationalisation, and the certified coordinate error of the numerical read-out.

The file uses its own namespace and does not import the regression anchor
that imports this file.
-/

set_option autoImplicit false
noncomputable section

namespace Tests.StateConversionEffectiveRegression

open Qatlib.Foundations.PureStateMath
open Matrix
open Qatlib.Concepts.BitWordCompiler.WordComposition
open Qatlib.Concepts.ConversionCore.WitnessCompile
open Qatlib.Concepts.GramQueryCore.FilteredNorm
open Qatlib.Concepts.ConversionCore.WitnessCompile.StateConversionEffective
open Qatlib.Concepts.NumericalWord.MixedWordError
open scoped Classical BigOperators Matrix.Norms.L2Operator ENNReal ComplexOrder

/-! ## The effective rational rectangular filtered γ₂ generator -/

/-- A non-trivial rational diagonal instance: three entries of different magnitude,
so that the scale is attained at one index only. -/
def diagEntries : Fin 3 → ℚ := fun i => if i = 0 then 3 else if i = 1 then 1 else 1 / 2

/-- The generator's row witness is the entry divided by the chosen scale. -/
example : (diagonalRectFactorization diagEntries 2).u 0 0 0 = 3 / 2 := rfl

/-- The generator's column witness is the chosen scale. -/
example : (diagonalRectFactorization diagEntries 2).v 0 1 0 = 2 := rfl

/-- The generator's budget is the square of the chosen scale. -/
example : (diagonalRectFactorization diagEntries 2).budget = 4 := by
  norm_num [diagonalRectFactorization]

/-- The generated witness is feasible: the *executable* rational check succeeds. -/
example : decide (RationalRectFactorization.rationalCertValid
    (diagonalRectFactorization diagEntries 2)) = true := by decide +kernel

/-- A candidate whose budget is too small is rejected by the same executable
check: the failure branch of the feasibility test. -/
def undersizedCandidate :
    RationalRectFactorization 1 1 (diagonalRectInstance diagEntries).A
      (diagonalRectInstance diagEntries).Z :=
  { u := (diagonalRectFactorization diagEntries 2).u
    v := (diagonalRectFactorization diagEntries 2).v
    budget := 1 }

example : decide (RationalRectFactorization.rationalCertValid undersizedCandidate) = false := by
  decide +kernel

/-- The scale of the concrete instance is its largest diagonal entry. -/
example : diagonalScaleReal diagEntries = 3 := by
  have hle : ‖(fun r => ((diagEntries r : ℚ) : ℂ))‖ ≤ 3 := by
    apply (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)).mpr
    intro i
    fin_cases i <;> norm_num [diagEntries]
  have hge : 3 ≤ ‖(fun r => ((diagEntries r : ℚ) : ℂ))‖ := by
    have h := norm_le_pi_norm (fun r => ((diagEntries r : ℚ) : ℂ)) (0 : Fin 3)
    simpa [diagEntries] using h
  simpa [diagonalScaleReal] using le_antisymm hle hge

/-- The two-sided value bracket for the concrete instance and the concrete scale. -/
example : ENNReal.ofReal (diagonalScaleReal diagEntries) ≤
      sourceRectValue (rectComplex (diagonalRectInstance diagEntries).A)
        (rectComplexZ (diagonalRectInstance diagEntries).Z) ∧
    sourceRectValue (rectComplex (diagonalRectInstance diagEntries).A)
        (rectComplexZ (diagonalRectInstance diagEntries).Z) ≤ ENNReal.ofReal ((2 : ℝ)^2) := by
  refine ⟨diagonal_value_lower_bound diagEntries, ?_⟩
  refine diagonal_value_upper_bound diagEntries 2 (by norm_num) ?_
  intro r
  fin_cases r <;> norm_num [diagEntries]

/-- The ε-optimality theorem, instantiated at the concrete instance and
a concrete tolerance. -/
example : ∃ (t : ℚ) (F : RationalRectFactorization 1 1
      (diagonalRectInstance diagEntries).A (diagonalRectInstance diagEntries).Z),
    0 < t ∧
    (∀ r, |(diagEntries r : ℝ)| ≤ (t : ℝ)^2) ∧
    ((t : ℝ)^2 ≤ diagonalScaleReal diagEntries + 1 / 100) ∧
    F.certValid ∧
    ENNReal.ofReal (diagonalScaleReal diagEntries) ≤
      sourceRectValue (rectComplex (diagonalRectInstance diagEntries).A)
        (rectComplexZ (diagonalRectInstance diagEntries).Z) ∧
    sourceRectValue (rectComplex (diagonalRectInstance diagEntries).A)
        (rectComplexZ (diagonalRectInstance diagEntries).Z) ≤ ENNReal.ofReal ((t : ℝ)^2) :=
  clause90_diagonal_near_optimal diagEntries (1 / 100) (by norm_num)

#print axioms clause90_diagonal_near_optimal
#print axioms diagonal_value_lower_bound
#print axioms diagonal_value_upper_bound
#print axioms diagonalRectFactorization_certValid
#print axioms rectFactorization_sourceCert

/-! ## The source-frame adaptation of the fixed-gate engine -/

/-- A legal synthesis word of the fixed-gate engine. -/
def testWord : SynthWord := ⟨2, [.h 0, .cp 0 0 1 true, .swap 0 1]⟩

/-- The native program of a synthesis word has the letters of the word. -/
example : (synthWordNativeProgram testWord).steps.length = testWord.letters.length := rfl

/-- The native program of a synthesis word makes no oracle call. -/
example : sourceNativeCalls (synthWordNativeProgram testWord) = 0 := by
  simp [synthWordNativeProgram, sourceNativeCalls]

/-- The *same-word cost adaptation*: the native gate count is the word length. -/
example : sourceNativeGates (synthWordNativeProgram testWord) = synthWordGates testWord := by
  simp [synthWordNativeProgram, sourceNativeGates, synthWordGates]

/-- The *same-word cost adaptation*: the known matrix of the native program is the
matrix of the word. -/
example : sourceNativeKnownMatrix (synthWordNativeProgram testWord)
    = localProgramMatrix testWord.letters := by
  simp [synthWordNativeProgram, sourceNativeKnownMatrix]

/-- The native program of a legal synthesis word is legal in the state-conversion
native frame. -/
example : ∀ (p : SynthWord), synthWordLegal p →
    sourceNativeLegal (sourceTwoLabelProblem) (synthWordNativeProgram p) :=
  fun p h => synthWordNativeProgram_legal _ p h

/-- The padded-frame operator error of the engine on its primitive
subdomain is exactly zero. -/
example : localProgramMatrix [(LocalQFTGate.h (0 : Fin 2))] * padClean 2 2
    - padClean 2 2 * localGateMatrix (LocalQFTGate.h (0 : Fin 2)) = 0 :=
  clause94_fixed_primitive_padded_error _

/-- The engine emits exactly the one-letter word on its primitive
subdomain, at every precision. -/
example : partialCompiler.emit 2 (LocalQFTGate.h (0 : Fin 2)) 3
    = [LocalQFTGate.h (0 : Fin 2)] :=
  clause94_engine_emit _ _ (by simp [isFixedPrimitive_iff_sourceFixedGate, sourceFixedGate])

/-- The explicit uniform polynomial ledger of the engine is available in the
state-conversion source frame. -/
example : ∃ C D : ℕ, ∀ (w : ℕ) (g : LocalQFTGate w) (k : ℕ),
    (partialCompiler.emit w g k).length ≤ C * (1 + synthInputBits w g k + k) ^ D ∧
    partialCompiler.anc w g k ≤ C * (1 + synthInputBits w g k + k) ^ D :=
  clause94_uniform_ledger

#print axioms synthWordNativeProgram_legal
#print axioms clause94_fixed_primitive_padded_error
#print axioms clause94_uniform_ledger

/-! ## The general-`d` rational → native conversion emitter -/

/-- A concrete rational problem with a public input table. -/
def testProblem : SourceRationalProblem where
  count := 2
  dimension := 2
  addresses := 1
  alphabet := 1
  input := fun x _ => x
  start := fun _ h => (if h = 0 then 1 else 0, 0)
  target := fun _ h => (if h = 0 then 1 else 0, 0)

/-- The general-`d` emitter is legal for the concrete problem. -/
example : sourceNativeLegal testProblem (rationalToNativeProgram testProblem 2) :=
  rationalToNativeProgram_legal testProblem 2

/-- The general-`d` emitter makes no oracle call: the run-time unknown input
label never enters the program. -/
example : sourceNativeCalls (rationalToNativeProgram testProblem 2) = 0 :=
  rationalToNativeProgram_calls testProblem 2

/-- The general-`d` emitter uses exactly the three letters of the branch-tag flip. -/
example : sourceNativeGates (rationalToNativeProgram testProblem 2) = 3 :=
  rationalToNativeProgram_gates testProblem 2

/-- The general-`d` emitter's width is the frame width plus the precision margin. -/
example : (rationalToNativeProgram testProblem 2).width
    = nativeFrameWidth testProblem + 2 :=
  rationalToNativeProgram_width testProblem 2

/-- The general-`d` emitter's steps are the branch-tag flip of the native frame:
the program is a function of the public frame geometry only. -/
example : (rationalToNativeProgram testProblem 2).steps
    = (nativeFlipWord (nativeFrameWidth testProblem + 2) (nativeTagWire testProblem)
        (nativeTagWire_lt testProblem 2)).map (fun g => SourceNativeStep.local g) :=
  rationalToNativeProgram_steps testProblem 2

#print axioms rationalToNativeProgram_legal
#print axioms rationalToNativeProgram_calls
#print axioms rationalToNativeProgram_gates

/-! ## The emitter acts on the native frame -/

/-- A concrete rational problem with two input labels and three coordinates, used
for the *frame* checks of the rational → native emitter. -/
def frameProblem : SourceRationalProblem where
  count := 2
  dimension := 3
  addresses := 1
  alphabet := 1
  input := fun _ _ => 0
  start := fun _ h => if h = 0 then (1, 0) else (0, 0)
  target := fun _ h => if h = 0 then (1, 0) else (0, 0)

/-- The first input label of the concrete frame problem. -/
def frameInput : Fin frameProblem.count := ⟨0, by decide⟩

/-- The matrix of the general-`d` rational → native emitter is the three fixed
gates `H`, `Z`, `H` on the branch-tag wire of the native frame. -/
example : ∀ (d : SourceRationalProblem) (k : ℕ) (x : Fin d.count),
    sourceNativeMatrix d x (rationalToNativeProgram d k)
      = localGateMatrix (.h ⟨tagWire d, nativeTagWire_lt d k⟩) *
        (localGateMatrix (.cp ⟨tagWire d, nativeTagWire_lt d k⟩ ⟨tagWire d, nativeTagWire_lt d k⟩ 1 true) *
          localGateMatrix (.h ⟨tagWire d, nativeTagWire_lt d k⟩)) :=
  fun d k x => rationalToNativeProgram_matrix d k x

/-- **The frame check.**  On the concrete problem the emitter really moves the
state from the start branch to the target branch: the clean native frame of the
start state is carried to the clean native frame of the target branch. -/
example : ∀ (ψ : Qatlib.Foundations.PureStateMath.QState (Fin frameProblem.dimension)),
    sourceNativeMatrix frameProblem frameInput (rationalToNativeProgram frameProblem 3) *ᵥ
        (sourceNativeClean frameProblem (rationalToNativeProgram frameProblem 3).width
          false ψ)
      = sourceNativeClean frameProblem (rationalToNativeProgram frameProblem 3).width
          true ψ :=
  fun ψ => rationalToNativeProgram_frame frameProblem 3 frameInput ψ

/-- The coherent output overlap of the emitter is the overlap of the two clean
states: the emitter delivers the start state in the target branch, so the coherent
overlap of the contract is exactly the inner product of the clean start and
clean target states. -/
example : ∀ (d : SourceRationalProblem) (k : ℕ) (x : Fin d.count),
    (∑ q, star ((sourceNativeMatrix d x (rationalToNativeProgram d k) *ᵥ
        sourceNativeClean d (rationalToNativeProgram d k).width false
          (sourceRationalState (d.start x))) q) *
        (sourceNativeClean d (rationalToNativeProgram d k).width true
          (sourceRationalState (d.target x))) q).re
      = (∑ q, star (sourceNativeClean d (rationalToNativeProgram d k).width true
          (sourceRationalState (d.start x)) q) *
        (sourceNativeClean d (rationalToNativeProgram d k).width true
          (sourceRationalState (d.target x))) q).re :=
  fun d k x => rationalToNative_coherent_overlap d k x

/-- The noncoherent output overlap of the emitter against the garbage target of the
contract is again the overlap of the two clean states. -/
example : ∀ (d : SourceRationalProblem) (k : ℕ) (x : Fin d.count)
    (ξ : Qatlib.Foundations.PureStateMath.QState (Bool × Fin d.dimension)),
    ‖∑ q, star ((sourceNativeMatrix d x (rationalToNativeProgram d k) *ᵥ
        sourceNativeClean d (rationalToNativeProgram d k).width false
          (sourceRationalState (d.start x))) q) *
        (sourceNativeGarbageTarget d (rationalToNativeProgram d k).width
          (sourceRationalState (d.target x)) ξ) q‖
      = ‖∑ q, star (sourceNativeClean d (rationalToNativeProgram d k).width true
          (sourceRationalState (d.start x)) q) *
        (sourceNativeGarbageTarget d (rationalToNativeProgram d k).width
          (sourceRationalState (d.target x)) ξ) q‖ :=
  fun d k x ξ => rationalToNative_noncoherent_overlap d k x ξ

#print axioms rationalToNativeProgram_matrix
#print axioms rationalToNativeProgram_frame
#print axioms rationalToNative_coherent_overlap
#print axioms rationalToNative_noncoherent_overlap

/-! ## The monomial subdomain and its explicit dual certificate -/

/-- A concrete *non-diagonal* monomial instance: a partial permutation of `Fin 3`
into `Fin 3` that exchanges the first two coordinates, with three rational
amplitudes.  The diagonal family of the first stage is the special case in which
the partial permutation is the identity. -/
def swapPerm : PartialPermutation (Fin 3) (Fin 3) where
  col := fun i => if i = 0 then 1 else if i = 1 then 0 else 2
  support := {⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩}

/-- The amplitudes of the concrete monomial instance. -/
def swapAmps : Fin 3 → ℚ := fun i => if i = 0 then 3 else if i = 1 then 1 else 2

/-- The selected columns of the concrete partial permutation are pairwise distinct:
this is the decidable certificate that the instance is monomial. -/
example : ∀ r1 ∈ swapPerm.support, ∀ r2 ∈ swapPerm.support,
    swapPerm.col r1 = swapPerm.col r2 → r1 = r2 := by decide

/-- The target of the concrete monomial instance is genuinely *non-diagonal*: the
first row carries its amplitude in the second column. -/
example : (monomialRectInstance swapPerm swapAmps).A ⟨0, by decide⟩ ⟨1, by decide⟩ = 3 ∧
    (monomialRectInstance swapPerm swapAmps).A ⟨1, by decide⟩ ⟨0, by decide⟩ = 1 := by
  decide

/-- The dual certificate of the concrete monomial instance is feasible, and the
value of the instance is bounded below by the *computed* scale of the instance. -/
example : (∀ j : Fin 1, ‖(rectComplexZ (monomialRectInstance swapPerm swapAmps).Z j).hadamard
        (monomialDualMatrix swapPerm)‖ ≤ 1) ∧
    ENNReal.ofReal (monomialScaleReal swapPerm swapAmps) ≤
      sourceRectValue (rectComplex (monomialRectInstance swapPerm swapAmps).A)
        (rectComplexZ (monomialRectInstance swapPerm swapAmps).Z) :=
  ⟨monomialDual_feasible swapPerm swapAmps (by decide),
    monomial_value_lower_bound swapPerm swapAmps (by decide)⟩

/-- The generator of the monomial subdomain produces a *certified* rational
factorization of the concrete non-diagonal instance. -/
example : (monomialRectFactorization swapPerm swapAmps 3).certValid := by
  apply monomialRectFactorization_certValid swapPerm swapAmps 3 (by norm_num)
  intro r _
  fin_cases r <;> simp [swapAmps] <;> norm_num

/-- The value of the concrete non-diagonal instance is bracketed from above by the
budget of the generated factorization. -/
example : sourceRectValue (rectComplex (monomialRectInstance swapPerm swapAmps).A)
        (rectComplexZ (monomialRectInstance swapPerm swapAmps).Z)
      ≤ ENNReal.ofReal ((3 : ℝ) ^ 2) := by
  apply monomial_value_upper_bound swapPerm swapAmps 3 (by norm_num)
  intro r _
  fin_cases r <;> simp [swapAmps] <;> norm_num

/-- The near-optimality theorem on the monomial subdomain: for every positive
tolerance there is a rational scale whose generated factorization is feasible and
whose budget sits within the tolerance of the true value of the concrete
non-diagonal instance. -/
example : ∃ (t : ℚ) (F : RationalRectFactorization 1 1
        (monomialRectInstance swapPerm swapAmps).A
        (monomialRectInstance swapPerm swapAmps).Z),
      0 < t ∧
      (∀ r ∈ swapPerm.support, |(swapAmps r : ℝ)| ≤ (t : ℝ)^2) ∧
      ((t : ℝ)^2 ≤ monomialScaleReal swapPerm swapAmps + 1) ∧
      F.certValid ∧
      ENNReal.ofReal (monomialScaleReal swapPerm swapAmps) ≤
        sourceRectValue (rectComplex (monomialRectInstance swapPerm swapAmps).A)
          (rectComplexZ (monomialRectInstance swapPerm swapAmps).Z) ∧
      sourceRectValue (rectComplex (monomialRectInstance swapPerm swapAmps).A)
          (rectComplexZ (monomialRectInstance swapPerm swapAmps).Z)
        ≤ ENNReal.ofReal ((t : ℝ)^2) :=
  clause90_monomial_near_optimal swapPerm swapAmps (by decide) 1 (by norm_num)

#print axioms monomialRectFactorization_certValid
#print axioms monomialDual_feasible
#print axioms monomial_value_lower_bound
#print axioms monomial_value_upper_bound
#print axioms clause90_monomial_near_optimal
#print axioms partialPerm_l2_opNorm_le
#print axioms partialMonomial_l2_opNorm_ge

/-! ## The numeric content of the emitter's coherent overlap -/

/-- The coordinate state of the concrete frame problem concentrated at its first
coordinate. -/
def frameE0 : Qatlib.Foundations.PureStateMath.QState (Fin frameProblem.dimension) := Pi.single ⟨0, by decide⟩ 1

/-- The coordinate state of the concrete frame problem concentrated at its second
coordinate. -/
def frameE1 : Qatlib.Foundations.PureStateMath.QState (Fin frameProblem.dimension) := Pi.single ⟨1, by decide⟩ 1

/-- **The numeric lower bound of the native frame.**  On the concrete frame problem
the clean states of two *equal* coordinate states have the overlap `1`: at a
faithful width the native frame is an isometric embedding of the coordinate space,
so the frame does not lose any overlap. -/
example : (∑ q, star (sourceNativeClean frameProblem
          (rationalToNativeProgram frameProblem 3).width true frameE0 q) *
        (sourceNativeClean frameProblem (rationalToNativeProgram frameProblem 3).width true
          frameE0 q)) = 1 := by
  rw [rationalToNativeProgram_width frameProblem 3]
  rw [clean_overlap_same (frameFaithful_native frameProblem 3)]
  simp [frameE0, Pi.single_apply]

/-- **The failure branch.**  Two *orthogonal* coordinate states have overlap `0`, so
the lower bound above does not hold for states that are not close: the emitter
converts the branch of the frame, and the distance of the states is the conversion
error. -/
example : (∑ q, star (sourceNativeClean frameProblem
          (rationalToNativeProgram frameProblem 3).width true frameE0 q) *
        (sourceNativeClean frameProblem (rationalToNativeProgram frameProblem 3).width true
          frameE1 q)) = 0 := by
  rw [rationalToNativeProgram_width frameProblem 3]
  rw [clean_overlap_same (frameFaithful_native frameProblem 3)]
  simp [frameE0, frameE1, Pi.single_apply]

/-- **The branch orthogonality of the concrete frame.**  The clean start branch and
the clean target branch of the concrete frame are orthogonal: the tag bit separates
the two branches of the native frame. -/
example : (∑ q, star (sourceNativeClean frameProblem
          (rationalToNativeProgram frameProblem 3).width false frameE0 q) *
        (sourceNativeClean frameProblem (rationalToNativeProgram frameProblem 3).width true
          frameE0 q)) = 0 := by
  rw [rationalToNativeProgram_width frameProblem 3]
  exact clean_overlap_diff (frameFaithful_native frameProblem 3) frameE0 frameE0

/-- **The concrete coherent overlap of the emitter.**  On the concrete frame problem
the start and the target state agree, so the coherent overlap of the general-`d`
emitter against the clean target state is exactly `1`: the emitter delivers the
start state in the target branch, and the frame preserves the overlap. -/
def frameEmitterOut : Qatlib.Foundations.PureStateMath.QState (Reg (rationalToNativeProgram frameProblem 3).width) :=
  (sourceNativeMatrix frameProblem frameInput (rationalToNativeProgram frameProblem 3)) *ᵥ
    (sourceNativeClean frameProblem (rationalToNativeProgram frameProblem 3).width false
      (sourceRationalState (frameProblem.start frameInput)))

example : (∑ q, star (frameEmitterOut q) *
    (sourceNativeClean frameProblem (rationalToNativeProgram frameProblem 3).width true
      (sourceRationalState (frameProblem.target frameInput)) q)) = 1 := by
  simp only [frameEmitterOut]
  rw [rationalToNative_coherent_overlap_numeric frameProblem 3 frameInput]
  show (∑ x : Fin 3, star (sourceRationalState (frameProblem.start frameInput) x) *
      sourceRationalState (frameProblem.target frameInput) x) = 1
  simp [sourceRationalState, frameProblem, Fin.sum_univ_succ]

#print axioms rationalToNative_coherent_overlap_numeric
#print axioms rationalToNative_branch_orthogonal
#print axioms rationalToNative_coherent_re_eq
#print axioms clean_overlap_same
#print axioms clean_overlap_diff
#print axioms framePos_injective
#print axioms framePos_tag_ne

/-! ## The numerical-access → native conversion emitter -/

/-- The numerical-access → native emitter shares the program shape of the rational
path: it is the rational emitter of the rationalised problem.  The access promise
is a premise: without certified access there is no rationalisation at all, and the
emitter does not fall back to zero coordinates. -/
example : ∀ (d : SourceRealProblem) (hacc : sourceRealAccess d) (k : ℕ),
    (realToNativeProgram d hacc k).steps
      = (rationalToNativeProgram (rationalizeReal d hacc k) k).steps :=
  fun d hacc k => realToNativeProgram_steps d hacc k

/-- The rationalisation of a real problem keeps the public problem data. -/
example : ∀ (d : SourceRealProblem) (hacc : sourceRealAccess d) (R : ℕ),
    (rationalizeReal d hacc R).input = d.input ∧
    (rationalizeReal d hacc R).count = d.count ∧
    (rationalizeReal d hacc R).alphabet = d.alphabet :=
  fun d hacc R => ⟨rationalizeReal_input d hacc R, rationalizeReal_count d hacc R,
    rationalizeReal_alphabet d hacc R⟩

/-- The certified error of the rationalised coordinates of the numerical path. -/
example : ∀ (d : SourceRealProblem) (_hacc : sourceRealAccess d) (R : ℕ)
    (x : Fin d.count) (h : Fin d.dimension) (target : Bool),
    ∃ a b : ℚ,
      ‖((a : ℂ) + (b : ℂ) * Complex.I) - (if target then d.target x h else d.start x h)‖
        ≤ (1 / 2 : ℝ)^R :=
  fun d hacc R x h target => rationalizeReal_error d hacc R x h target

/-- The generator consumes the Gram input of the numerical path. -/
example : ∀ (d : SourceRealProblem) (hacc : sourceRealAccess d) (R : ℕ),
    (rationalGramInstance d hacc R).A = rationalGram d hacc R ∧
      (rationalGramInstance d hacc R).Z = (fun _ => 1) :=
  fun d hacc R => clause96_gram_instance d hacc R

/-- The certified error of the numerical read-out: the rational pair differs from
the true complex coordinate by at most `2^(-r)`. -/
example : ∀ (d : SourceRealProblem) (x : Fin d.count) (h : Fin d.dimension)
    (target : Bool) (r t : ℕ), sourceCoordinateAfter d x h target r t →
    ∃ a b : ℚ,
      ‖((a : ℂ) + (b : ℂ) * Complex.I) - (if target then d.target x h else d.start x h)‖
        ≤ (1 / 2 : ℝ)^r :=
  fun _d _x _h _target _r _t hc => realCoordinateAfter_error hc

#print axioms realToNativeProgram_steps
#print axioms rationalizeReal_input
#print axioms rationalizeReal_error
#print axioms clause96_gram_instance
#print axioms clause96_gram_generator

end Tests.StateConversionEffectiveRegression

end

end QatlibTests.StateConversionEffectiveCoreRegression
