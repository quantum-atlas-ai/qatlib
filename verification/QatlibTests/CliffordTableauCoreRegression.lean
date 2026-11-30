/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.PauliClifford.ExactRank.BooleanCharacters
public import Qatlib.Concepts.PauliClifford.ExactRank.StabilizerRank
public import Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
public import QatlibTests.CliffordCompletionCoreRegression
public import Qatlib.Concepts.PauliClifford.PauliAlgebra.StabilizerDesign
public import QatlibTests.CliffordStabilizerCoreRegression

@[expose] public section


namespace QatlibTests.CliffordTableauCoreRegression
open QatlibTests.CliffordCompletionCoreRegression.Tests.CliffordTableauConstructionRegression
open QatlibTests.CliffordCompletionCoreRegression
open QatlibTests.CliffordStabilizerCoreRegression.Qatlib.Stage.CliffordStabilizer.Regression
open QatlibTests.CliffordStabilizerCoreRegression
open Qatlib.Concepts.PauliClifford.PauliAlgebra.Row

/-!
# Strict construction consumers

This file is the **strict consumer** (in the namespace
`QatlibTests.CliffordTableauConstructionRegression`) of the actual programs and results of
`Qatlib.Concepts.PauliClifford.PauliAlgebra.StabilizerDesign`.

The content actually consumed:

* **Independence, redundancy and the group-level `-I` exclusion**
  * `independent_X_Z`: two letterwise-commuting, distinct single-qubit generators `[X, Z]`
    satisfy `IndependentGenerators` (no nonempty subset has a trivial word-level product);
  * `X_Z_mask_products_distinct`: the four mask products of `[X, Z]` are pairwise distinct;
  * `redundant_X_X_not_independent`: the redundant generators `[X, X]` do **not** satisfy
    independence (taking both generators gives a trivial word), and two distinct subsets give
    the same word-level product;
  * `minusI_generated_not_listed`: the **product** of the generators `[X, -X]` gives `-I`,
    but `-I` itself is **not** in the generator list — exactly the difference between the
    "group-level `-I` exclusion" and "`-I` is not in the list";
  * `empty_register_*`: for `n = 0` (the empty register) the generator list is empty, the
    mask product is the identity, and the trace of a trivial-word Pauli is `1`;
  * `trace_X_zero`: the actual operator trace of the single-qubit `X` is `0`.
* **Multi-row anticommuting measurements**
  * Born branch laws of multi-row anticommuting measurements and the tableau update rule
    (see the sections below);
  * the **independence of the updated generators** and the **new code-space dimension**
    (`tZI_IZ_generators_independent` /
    `measured_generators_symplectic_independent` / `measured_generators_independent` /
    `measured_codeSpace_dim`), together with the two **record-feedback** facts
    (`record_feedback_other_row_unchanged` / `record_feedback_measured_row_sign`).
-/

set_option autoImplicit false

namespace CliffordTableauConstructionRegression

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.PauliClifford.PauliAlgebra
open Qatlib.Concepts.PauliClifford.PauliAlgebra.PauliCliffordLawsProofs
open Qatlib.Concepts.PauliClifford.PauliAlgebra.CliffordTableauConstruction
open Qatlib.Concepts.PauliClifford.PauliAlgebra.StabilizerDesign
open Matrix

open scoped Classical

/-! ## Independence, redundancy and the `-I` exclusion of the generated group -/

/-- The single-qubit Pauli word `X`. -/
def wordX1 : PauliWord 1 := fun _ => .X

/-- The single-qubit Pauli word `Z`. -/
def wordZ1 : PauliWord 1 := fun _ => .Z

/-- The single-qubit `X` Pauli element (phase `0`). -/
def gX : PauliElem 1 := ⟨wordX1, 0⟩

/-- The single-qubit `Z` Pauli element (phase `0`). -/
def gZ : PauliElem 1 := ⟨wordZ1, 0⟩

/-- The single-qubit `-X` Pauli element (phase `2`). -/
def gNegX : PauliElem 1 := ⟨wordX1, 2⟩

/-- The single-qubit `-I` Pauli element. -/
def gMinusI : PauliElem 1 := ⟨fun _ => .I, 2⟩

/-- The three nonempty subsets of the independent generators `[X, Z]` all have nontrivial
word-level products. -/
theorem X_Z_mask_products_nontrivial :
    maskWordProduct [gX, gZ] ([true, false] : Mask) ≠ trivialWord
      ∧ maskWordProduct [gX, gZ] ([false, true] : Mask) ≠ trivialWord
      ∧ maskWordProduct [gX, gZ] ([true, true] : Mask) ≠ trivialWord := by
  decide

/-- The four mask products of `[X, Z]` are pairwise distinct. -/
theorem X_Z_mask_products_distinct :
    maskWordProduct [gX, gZ] ([false, false] : Mask)
        ≠ maskWordProduct [gX, gZ] ([true, false] : Mask)
      ∧ maskWordProduct [gX, gZ] ([false, false] : Mask)
        ≠ maskWordProduct [gX, gZ] ([false, true] : Mask)
      ∧ maskWordProduct [gX, gZ] ([false, false] : Mask)
        ≠ maskWordProduct [gX, gZ] ([true, true] : Mask)
      ∧ maskWordProduct [gX, gZ] ([true, false] : Mask)
        ≠ maskWordProduct [gX, gZ] ([false, true] : Mask)
      ∧ maskWordProduct [gX, gZ] ([true, false] : Mask)
        ≠ maskWordProduct [gX, gZ] ([true, true] : Mask)
      ∧ maskWordProduct [gX, gZ] ([false, true] : Mask)
        ≠ maskWordProduct [gX, gZ] ([true, true] : Mask) := by
  decide

/-- Two distinct subsets of the redundant generators `[X, X]` give the same word-level
product. -/
theorem redundant_X_X : maskWordProduct [gX, gX] ([true, false] : Mask)
    = maskWordProduct [gX, gX] ([false, true] : Mask) := by
  decide

/-- The redundant generators `[X, X]` do not satisfy independence: taking both generators
gives a trivial word. -/
theorem redundant_X_X_not_independent : ¬ IndependentGenerators [gX, gX] := by
  intro h
  have hne : ∃ b ∈ ([true, true] : Mask), b = true := ⟨true, by simp, rfl⟩
  have h1 := h ([true, true] : Mask) (by simp) hne
  have htriv : maskWordProduct [gX, gX] ([true, true] : Mask) = trivialWord := by
    decide
  rw [htriv] at h1
  exact h1 rfl

/-- **A counterexample to the group-level `-I` exclusion**: the product of the generators
`[X, -X]` gives `-I`, but the list does not contain `-I`. -/
theorem minusI_generated_not_listed :
    maskProduct [gX, gNegX] ([true, true] : Mask) = gMinusI := by
  decide

/-- `-I` is not in the generator list `[X, -X]` ("-`I` is not in the list" does not suffice
to exclude it). -/
theorem minusI_not_in_list : gMinusI ∉ [gX, gNegX] := by
  decide

/-- `-I` is indeed in the subgroup generated by `[X, -X]`. -/
theorem minusI_in_generatedSubgroup :
    gMinusI ∈ generatedSubgroup [gX, gNegX] := by
  have hlen : ([true, true] : Mask).length = ([gX, gNegX] : List (PauliElem 1)).length := by decide
  exact ⟨[true, true], ⟨hlen, minusI_generated_not_listed⟩⟩

/-! ## The empty register (`n = 0`) -/

/-- On the empty register the generator list is empty and the mask product is the identity. -/
theorem empty_register_maskProduct : maskProduct ([] : List (PauliElem 0)) ([] : Mask) = 1 := by
  rfl

/-- The generator list on the empty register satisfies independence (there are no nonempty
subsets): the only mask gives the trivial word. -/
theorem empty_register_independent : IndependentGenerators ([] : List (PauliElem 0)) := by
  intro m hm hne
  have h0 : m.length = 0 := by simpa using hm
  cases m with
  | nil => simp at hne
  | cons b m => simp at h0

/-- On the empty register the trivial-word Pauli has trace `1` (`2^0`). -/
theorem empty_register_trace : Matrix.trace (op (⟨fun _ => .I, 0⟩ : PauliElem 0)) = 1 := by
  rw [trace_op_trivial]
  norm_num

/-- A non-identity Pauli has trace zero (the single-qubit `X`). -/
theorem trace_X_zero : Matrix.trace (op gX) = 0 := by
  refine trace_op_eq_zero_of_word_ne 1 gX ?_
  exact ⟨⟨0, by decide⟩, by decide⟩

/-! ## Two-qubit independent generators, `2^k` counting, projector traces and the group-level
`-I` exclusion

The consumers below use the **two-qubit** concrete generators `[X ⊗ I, I ⊗ Z]` (pairwise
commuting, letterwise commuting, and word-level independent), so that:

* independent generators produce exactly `2^k = 4` **distinct** Pauli elements;
* the trace of the averaged projector `projectorAux` is `2^(n-k)` (`1` for `n = k = 2`; `2`
  for a single generator);
* mask XOR is compatible with the Klein four-group multiplication;
* the group-level `-I` exclusion is guaranteed by independence, while "`-I` is not in the
  list" alone is not sufficient (see the counterexample above). -/

/-- The two-qubit Pauli word `X ⊗ I`. -/
def wordXI : PauliWord 2 := fun i => if i = 0 then .X else .I

/-- The two-qubit Pauli word `I ⊗ Z`. -/
def wordIZ : PauliWord 2 := fun i => if i = 1 then .Z else .I

/-- The Pauli element of `X ⊗ I` (phase `0`). -/
def gXI : PauliElem 2 := ⟨wordXI, 0⟩

/-- The Pauli element of `I ⊗ Z` (phase `0`). -/
def gIZ : PauliElem 2 := ⟨wordIZ, 0⟩

/-- `[X ⊗ I, I ⊗ Z]` is word-level independent: no nonempty subset has a trivial word-level
product. -/
theorem XI_IZ_independent : IndependentGenerators [gXI, gIZ] := by
  intro m hm hne
  cases m with
  | nil => simp at hm
  | cons b m₀ =>
    cases m₀ with
    | nil => simp at hm
    | cons b' m'' =>
      have hm'' : m'' = [] := by simpa using hm
      subst hm''
      cases b with
      | false =>
          cases b' with
          | false => simp at hne
          | true => decide
      | true =>
          cases b' with
          | false => decide
          | true => decide

/-- The single generator `[X ⊗ I]` is also word-level independent. -/
theorem XI_independent : IndependentGenerators [gXI] := by
  intro m hm hne
  cases m with
  | nil => simp at hm
  | cons b m₀ =>
      have hm₀ : m₀ = [] := by simpa using hm
      subst hm₀
      cases b with
      | false => simp at hne
      | true => decide

/-- Mask XOR is compatible with the Klein four-group multiplication (the concrete instance
`[X ⊗ I, I ⊗ Z]`). -/
theorem maskWordProduct_xor_XI_IZ :
    maskWordProduct [gXI, gIZ] (maskXor ([true, false] : Mask) ([false, true] : Mask))
      = maskWordProduct [gXI, gIZ] ([true, false] : Mask)
        * maskWordProduct [gXI, gIZ] ([false, true] : Mask) := by
  exact maskWordProduct_xor [gXI, gIZ] ([true, false] : Mask) ([false, true] : Mask)
    (by decide) (by decide)

/-- The subgroup generated by `[X ⊗ I, I ⊗ Z]` has exactly `2^2` elements. -/
theorem card_generatedSubgroup_XI_IZ :
    Finset.card (Finset.image (fun m => maskProduct [gXI, gIZ] (List.ofFn m))
      (Finset.univ : Finset (Fin 2 → Bool))) = 2 ^ 2 := by
  have hgs : ([gXI, gIZ] : List (PauliElem 2)).length = 2 := by decide
  exact card_generatedSubgroup [gXI, gIZ] hgs XI_IZ_independent

/-- The four mask products of `[X ⊗ I, I ⊗ Z]` are pairwise distinct (the concrete
realization of `2^2 = 4` distinct elements). -/
theorem XI_IZ_four_mask_products_distinct :
    maskProduct [gXI, gIZ] ([false, false] : Mask)
        ≠ maskProduct [gXI, gIZ] ([true, false] : Mask)
      ∧ maskProduct [gXI, gIZ] ([false, false] : Mask)
        ≠ maskProduct [gXI, gIZ] ([false, true] : Mask)
      ∧ maskProduct [gXI, gIZ] ([false, false] : Mask)
        ≠ maskProduct [gXI, gIZ] ([true, true] : Mask)
      ∧ maskProduct [gXI, gIZ] ([true, false] : Mask)
        ≠ maskProduct [gXI, gIZ] ([false, true] : Mask)
      ∧ maskProduct [gXI, gIZ] ([true, false] : Mask)
        ≠ maskProduct [gXI, gIZ] ([true, true] : Mask)
      ∧ maskProduct [gXI, gIZ] ([false, true] : Mask)
        ≠ maskProduct [gXI, gIZ] ([true, true] : Mask) := by
  decide

/-- The trace of the averaged projector `projectorAux [X ⊗ I, I ⊗ Z]` is `2^(2-2) = 1`. -/
theorem projectorAux_XI_IZ_trace :
    Matrix.trace (projectorAux [gXI, gIZ]) = (2 : ℂ) ^ (2 - 2) := by
  have hgs : ([gXI, gIZ] : List (PauliElem 2)).length = 2 := by decide
  have hk : (2 : ℕ) ≤ 2 := by decide
  exact trace_projectorAux_eq_pow [gXI, gIZ] hgs hk XI_IZ_independent

/-- The trace of the averaged projector `projectorAux [X ⊗ I]` is `2^(2-1) = 2`. -/
theorem projectorAux_XI_trace :
    Matrix.trace (projectorAux [gXI]) = (2 : ℂ) ^ (2 - 1) := by
  have hgs : ([gXI] : List (PauliElem 2)).length = 1 := by decide
  have hk : (1 : ℕ) ≤ 2 := by decide
  exact trace_projectorAux_eq_pow [gXI] hgs hk XI_independent

/-- The group-level `-I` exclusion is guaranteed by word-level independence. -/
theorem XI_IZ_no_minusI :
    ¬ ContainsMinusI (generatedSubgroup [gXI, gIZ]) :=
  not_contains_minusI_of_independent [gXI, gIZ] XI_IZ_independent

/-- **An equivalent characterization of the group-level `-I` exclusion** (the concrete
instance `[X ⊗ I, I ⊗ Z]`). -/
theorem minusI_iff_exists_mask_XI_IZ :
    ContainsMinusI (generatedSubgroup [gXI, gIZ])
      ↔ ∃ m : Mask, m.length = 2 ∧ maskProduct [gXI, gIZ] m = minusI 2 :=
  contains_minusI_iff_exists_mask [gXI, gIZ]

/-! ## Pauli words and the GF(2) symplectic representation (strict consumers)

The consumers below verify on **concrete words** that the symplectic vector uniquely
determines the Pauli word, that Klein four-group multiplication corresponds to GF(2) addition
on symplectic vectors, that the trivial word corresponds to the zero vector, and that a
nonempty subset of independent generators gives a **nonzero** symplectic sum. -/

/-- The single-qubit word `X`. -/
def wordX1' : PauliWord 1 := fun _ => .X

/-- The single-qubit word `Y`. -/
def wordY1' : PauliWord 1 := fun _ => .Y

/-- The single-qubit word `Z`. -/
def wordZ1' : PauliWord 1 := fun _ => .Z

/-- `X · Y = Z` (the Klein four-letter alphabet). -/
theorem pauliMul1_XY : pauliMul1 .X .Y = .Z := rfl

/-- The symplectic vector uniquely determines the Pauli word (the concrete instance
`X ≠ Y`). -/
theorem symplecticVec_ne_of_X_ne_Y : symplecticVec (wordX1' : PauliWord 1) ≠ symplecticVec wordY1' := by
  intro h
  have := symplecticVec_injective h
  exact absurd this (by decide)

/-- Klein four-group multiplication corresponds to GF(2) addition on symplectic vectors
(the concrete instance `X · Y = Z`). -/
theorem symplecticVec_mul_XY :
    symplecticVec (wordX1' * wordY1' : PauliWord 1)
      = symplecticVec (wordX1' : PauliWord 1) + symplecticVec wordY1' := by
  exact symplecticVec_mul (wordX1' : PauliWord 1) wordY1'

/-- The symplectic vector of the trivial word is the zero vector. -/
theorem symplecticVec_trivial_zero :
    symplecticVec (trivialWord : PauliWord 1) = 0 := symplecticVec_trivialWord

/-- The symplectic vector of a nontrivial word is nonzero (the concrete instance `X`). -/
theorem symplecticVec_X_ne_zero : symplecticVec (wordX1' : PauliWord 1) ≠ 0 := by
  intro h
  have h' := (symplecticVec_eq_zero_iff.mp h)
  exact absurd h' (by decide)

/-- A nonempty subset of the independent generators `[X ⊗ I, I ⊗ Z]` has a nonzero symplectic
sum. -/
theorem XI_IZ_maskVecSum_ne_zero :
    maskVecSum [gXI, gIZ] ([true, false] : Mask) ≠ 0 := by
  refine maskVecSum_ne_zero_of_independent [gXI, gIZ] XI_IZ_independent (by decide) ⟨true, by simp, rfl⟩

/-- For `[X ⊗ I, I ⊗ Z]`, the symplectic sum over both generators equals the sum of their
symplectic vectors. -/
theorem XI_IZ_symplecticVec_mask :
    symplecticVec (maskWordProduct [gXI, gIZ] ([true, true] : Mask))
      = maskVecSum [gXI, gIZ] ([true, true] : Mask) :=
  symplecticVec_maskWordProduct [gXI, gIZ] ([true, true] : Mask)

/-! ## Commutation via the symplectic form, GF(2) linear independence and the rank of the
generated group (continued)

This section connects the symplectic representation built above to GF(2) linear algebra and
verifies:

* the actual operators commute **if and only if** the symplectic form is zero (both
  directions), on concrete words;
* the **bilinearity** and **alternativity** of the symplectic form hold on concrete vectors;
* the symplectic vectors of independent generators are **linearly independent over GF(2)**;
* the symplectic image of the generated subgroup has exactly `2^k` elements (the symplectic
  representation is faithful on the generated subgroup). -/

/-- The actual operators of `X ⊗ I` and `I ⊗ Z` commute, and their symplectic form is zero. -/
theorem XI_IZ_commute_symplecticForm :
    op gXI * op gIZ = op gIZ * op gXI
      ∧ symplecticForm (symplecticVec gXI.word) (symplecticVec gIZ.word) = 0 := by
  constructor
  · exact (op_commute_iff_symplecticVec_form_zero gXI gIZ).mpr (by decide)
  · decide

/-- The actual operators of the single-qubit `X` and `Z` do **not** commute, and their
symplectic form is nonzero.

In contrast with the previous statement, this shows that "zero symplectic form" and
"commuting actual operators" are equivalent **in both directions**, not one-way. -/
theorem X_Z_anticommute_symplecticForm :
    op gX * op gZ ≠ op gZ * op gX
      ∧ symplecticForm (symplecticVec gX.word) (symplecticVec gZ.word) ≠ 0 := by
  constructor
  · intro h
    exact absurd ((op_commute_iff_symplecticVec_form_zero gX gZ).mp h) (by decide)
  · decide

/-- The alternativity of the symplectic form `⟨v, v⟩ = 0` (concrete vectors). -/
theorem symplecticForm_self_XI_IZ :
    symplecticForm (symplecticVec gXI.word) (symplecticVec gXI.word) = 0 :=
  symplecticForm_self _

/-- The GF(2) bilinearity of the symplectic form (first variable, concrete vectors). -/
theorem symplecticForm_add_left_XI_IZ :
    symplecticForm (symplecticVec gXI.word + symplecticVec gIZ.word) (symplecticVec gXI.word)
      = symplecticForm (symplecticVec gXI.word) (symplecticVec gXI.word)
        + symplecticForm (symplecticVec gIZ.word) (symplecticVec gXI.word) :=
  symplecticForm_add_left _ _ _

/-- The GF(2) bilinearity of the symplectic form (second variable, concrete vectors). -/
theorem symplecticForm_add_right_XI_IZ :
    symplecticForm (symplecticVec gXI.word) (symplecticVec gXI.word + symplecticVec gIZ.word)
      = symplecticForm (symplecticVec gXI.word) (symplecticVec gXI.word)
        + symplecticForm (symplecticVec gXI.word) (symplecticVec gIZ.word) :=
  symplecticForm_add_right _ _ _

/-- The family of symplectic vectors of `[X ⊗ I, I ⊗ Z]` is linearly independent over
GF(2). -/
theorem XI_IZ_symplectic_linearIndependent :
    LinearIndependent (ZMod 2) (symplecticVecOfFn [gXI, gIZ]) :=
  symplecticVecOfFn_linearIndependent [gXI, gIZ] XI_IZ_independent

/-- Concretely, any GF(2) combination of the two symplectic vectors of `[X ⊗ I, I ⊗ Z]` that
vanishes has all coefficients zero. -/
theorem XI_IZ_symplectic_combination_ne_zero :
    ∀ c : Fin 2 → ZMod 2,
      Fintype.linearCombination (ZMod 2) (symplecticVecOfFn [gXI, gIZ]) c = 0 → c = 0 := by
  intro c hc
  have hinj : Function.Injective
      (Fintype.linearCombination (ZMod 2) (symplecticVecOfFn [gXI, gIZ])) :=
    linearIndependent_iff_injective_fintypeLinearCombination.mp
      (symplecticVecOfFn_linearIndependent [gXI, gIZ] XI_IZ_independent)
  have hzero : Fintype.linearCombination (ZMod 2) (symplecticVecOfFn [gXI, gIZ]) 0 = 0 := by
    simp [Fintype.linearCombination_apply]
  exact hinj (by rw [hzero]; exact hc)

/-- **Bridge**: the mask sum equals the corresponding GF(2) linear combination (the
`[X ⊗ I, I ⊗ Z]` instance). -/
theorem XI_IZ_maskVecSum_eq_sum :
    ∀ c : Fin 2 → ZMod 2,
      maskVecSum [gXI, gIZ] (List.ofFn (fun i => decide (c i = 1)))
        = ∑ i : Fin 2, c i • symplecticVecOfFn [gXI, gIZ] i := by
  intro c
  exact maskVecSum_eq_sum [gXI, gIZ] c

/-- The symplectic image of `[X ⊗ I, I ⊗ Z]` has exactly `2^2 = 4` elements. -/
theorem card_symplecticImage_XI_IZ :
    Finset.card (Finset.image
        (fun m => symplecticVec (maskProduct [gXI, gIZ] (List.ofFn m)).word)
        (Finset.univ : Finset (Fin 2 → Bool))) = 2 ^ 2 :=
  card_symplecticImage [gXI, gIZ] XI_IZ_independent

/-- The symplectic vectors of the four mask products of `[X ⊗ I, I ⊗ Z]` are pairwise
distinct (the `4` elements of the symplectic image). -/
theorem XI_IZ_symplectic_mask_products_distinct :
    symplecticVec (maskProduct [gXI, gIZ] ([false, false] : Mask)).word
        ≠ symplecticVec (maskProduct [gXI, gIZ] ([true, false] : Mask)).word
      ∧ symplecticVec (maskProduct [gXI, gIZ] ([false, false] : Mask)).word
        ≠ symplecticVec (maskProduct [gXI, gIZ] ([false, true] : Mask)).word
      ∧ symplecticVec (maskProduct [gXI, gIZ] ([false, false] : Mask)).word
        ≠ symplecticVec (maskProduct [gXI, gIZ] ([true, true] : Mask)).word
      ∧ symplecticVec (maskProduct [gXI, gIZ] ([true, false] : Mask)).word
        ≠ symplecticVec (maskProduct [gXI, gIZ] ([false, true] : Mask)).word
      ∧ symplecticVec (maskProduct [gXI, gIZ] ([true, false] : Mask)).word
        ≠ symplecticVec (maskProduct [gXI, gIZ] ([true, true] : Mask)).word
      ∧ symplecticVec (maskProduct [gXI, gIZ] ([false, true] : Mask)).word
        ≠ symplecticVec (maskProduct [gXI, gIZ] ([true, true] : Mask)).word := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    exact absurd (symplecticVec_injective h) (by decide)
  · intro h
    exact absurd (symplecticVec_injective h) (by decide)
  · intro h
    exact absurd (symplecticVec_injective h) (by decide)
  · intro h
    exact absurd (symplecticVec_injective h) (by decide)
  · intro h
    exact absurd (symplecticVec_injective h) (by decide)
  · intro h
    exact absurd (symplecticVec_injective h) (by decide)

/-- Under independent generators the word-level mask product is injective (the
`[X ⊗ I, I ⊗ Z]` instance). -/
theorem maskWordProduct_injective_XI_IZ :
    ∀ m m' : Mask, m.length = 2 → m'.length = 2 →
      maskWordProduct [gXI, gIZ] m = maskWordProduct [gXI, gIZ] m' → m = m' := by
  intro m m' hm hm' h
  exact maskWordProduct_injective [gXI, gIZ] XI_IZ_independent (by simpa using hm)
    (by simpa using hm') h

/-! ## Support, normalizing factor and normalized physical state of `IsStabilizerFun`

Using the **single-qubit** concrete stabilizer function
`φ x = i^{x} · 1_{x ∈ {0}}` (where `{0}` is an affine subspace of `BooleanVec 1`), the
consumers verify directly:

* the amplitude function **does** satisfy the fixed `IsStabilizerFun`;
* its **nonzero support is exactly the affine support** (zero outside it);
* its **normalizing factor is exactly the cardinality of the affine support**;
* after normalization the **physical state is indeed normalized**, and its zero set agrees
  with the amplitude function. -/

/-- The affine support `{0}` on one qubit (the affine subspace containing the zero vector of
`BooleanVec 1`). -/
def affZero1 : AffineSubspace (ZMod 2) (Qatlib.Concepts.PauliClifford.ExactRank.BooleanVec 1) :=
  affineSpan (ZMod 2) ({0} : Set (Qatlib.Concepts.PauliClifford.ExactRank.BooleanVec 1))

/-- The single-qubit stabilizer function `φ x = i^{x} · 1_{x ∈ {0}}`. -/
noncomputable def phiZero1 : Qatlib.Concepts.PauliClifford.ExactRank.BooleanVec 1 → ℂ := fun x =>
  Complex.I ^ (Qatlib.Concepts.PauliClifford.ExactRank.booleanDot (fun _ => 1) x).val * (-1 : ℂ) ^ (Qatlib.Concepts.PauliClifford.ExactRank.quadFun 0 (fun _ => 0) 0 x).val *
    (if x ∈ affZero1 then (1 : ℂ) else 0)

/-- The amplitude function satisfies the fixed `IsStabilizerFun`. -/
theorem phiZero1_isStabilizerFun : Qatlib.Concepts.PauliClifford.ExactRank.IsStabilizerFun phiZero1 := by
  exact ⟨fun _ => 1, 0, fun _ => 0, 0, affZero1, rfl⟩

/-- The amplitude function vanishes outside the affine support. -/
theorem phiZero1_zero_iff : ∀ x : Qatlib.Concepts.PauliClifford.ExactRank.BooleanVec 1, phiZero1 x = 0 ↔ x ∉ affZero1 := by
  intro x
  exact isStabilizerFun_zero_iff (fun _ => 1) 0 (fun _ => 0) 0 affZero1 x

/-- On its support the amplitude function is a unimodular phase. -/
theorem phiZero1_norm_sq : ∀ x : Qatlib.Concepts.PauliClifford.ExactRank.BooleanVec 1,
    ‖phiZero1 x‖ ^ 2 = if x ∈ affZero1 then (1 : ℝ) else 0 := by
  intro x
  exact isStabilizerFun_norm_sq (fun _ => 1) 0 (fun _ => 0) 0 affZero1 x

/-- The normalizing factor is exactly the cardinality of the affine support. -/
theorem phiZero1_mass : stabilizerFunMass phiZero1
    = ((↑affZero1 : Set (Qatlib.Concepts.PauliClifford.ExactRank.BooleanVec 1)).toFinset.card : ℝ) := by
  exact isStabilizerFun_mass_eq_card (fun _ => 1) 0 (fun _ => 0) 0 affZero1 phiZero1 rfl

/-- The affine support is exactly the singleton `{0}`. -/
theorem affZero1_eq_zero : ∀ x : Qatlib.Concepts.PauliClifford.ExactRank.BooleanVec 1, x ∈ affZero1 ↔ x = 0 := by
  intro x
  simp [affZero1]

/-- The finite set underlying the affine support is exactly the singleton `{0}`. -/
theorem affZero1_toFinset : (↑affZero1 : Set (Qatlib.Concepts.PauliClifford.ExactRank.BooleanVec 1)).toFinset = {0} := by
  ext x
  simp only [Finset.mem_singleton, Set.mem_toFinset]
  constructor
  · intro hx
    exact (affZero1_eq_zero x).mp hx
  · intro hx
    exact (affZero1_eq_zero x).mpr hx

/-- The affine support contains exactly one element. -/
theorem affZero1_card : (↑affZero1 : Set (Qatlib.Concepts.PauliClifford.ExactRank.BooleanVec 1)).toFinset.card = 1 := by
  rw [affZero1_toFinset]
  exact Finset.card_singleton _

/-- The affine support is nonempty, so its cardinality is strictly positive. -/
theorem affZero1_card_pos : 0 < (↑affZero1 : Set (Qatlib.Concepts.PauliClifford.ExactRank.BooleanVec 1)).toFinset.card := by
  rw [affZero1_card]
  norm_num

/-- The normalized physical state is indeed normalized. -/
theorem phiZero1_normalized : Normalized (normalizedStabilizerState phiZero1) := by
  refine normalizedStabilizerState_normalized phiZero1 ?_
  rw [phiZero1_mass]
  exact_mod_cast affZero1_card_pos

/-- The zero set of the normalized physical state agrees with that of the amplitude
function. -/
theorem phiZero1_state_zero_iff : ∀ r : Reg 1,
    normalizedStabilizerState phiZero1 r = 0 ↔ phiZero1 (regToVec r) = 0 := by
  intro r
  refine normalizedStabilizerState_zero_iff phiZero1 ?_ r
  rw [phiZero1_mass]
  exact_mod_cast (ne_of_gt affZero1_card_pos)

/-- A global phase only multiplies the normalized physical state by a phase factor (the
single-qubit instance). -/
theorem phiZero1_global_phase : ∀ r : Reg 1,
    normalizedStabilizerState (fun x => Complex.I * phiZero1 x) r
      = Complex.I * normalizedStabilizerState phiZero1 r := by
  intro r
  have h := normalizedStabilizerState_smul phiZero1 Complex.I (by simp)
    (by rw [phiZero1_mass, affZero1_card]; norm_num) r
  rw [norm_I] at h
  simpa using h



/-! ## Multiplicative structure and closure of the generated group

This section consumes the **phase-aware Pauli group algebra** and the **closure of the
generated group** on concrete generators:

* both `[X ⊗ I, I ⊗ Z]` and `[X, -X]` satisfy the fixed `CommutingHermitianPaulis`
  (each Hermitian, with pairwise commuting operators);
* the generated group contains the identity and is closed under multiplication — including
  the counterexample `[X, -X]`, which **generates `-I` as a product while the list does not
  contain `-I`**;
* the element-level mask-XOR homomorphism and "commuting operators ⇒ commuting elements";
* the same statements on the empty register (`n = 0`). -/

/-- Membership in a two-element list. -/
theorem mem_two {α : Type} (a b : α) (x : α) : x ∈ [a, b] ↔ x = a ∨ x = b := by
  constructor
  · intro h
    rcases List.mem_cons.mp h with h' | h'
    · exact Or.inl h'
    · rcases List.mem_cons.mp h' with h'' | h''
      · exact Or.inr h''
      · exact absurd h'' (by simp)
  · intro h
    rcases h with h | h
    · rw [h]
      exact List.mem_cons_self
    · rw [h]
      exact List.mem_cons_of_mem _ (List.mem_cons_self)

/-- `[X ⊗ I, I ⊗ Z]` satisfies the fixed `CommutingHermitianPaulis`. -/
theorem XI_IZ_commutingHermitian : CommutingHermitianPaulis [gXI, gIZ] := by
  refine ⟨?_, ?_⟩
  · intro g hg
    rcases (mem_two gXI gIZ g).mp hg with h | h
    · rw [h]
      exact Or.inl rfl
    · rw [h]
      exact Or.inl rfl
  · intro g hg k hk
    rcases (mem_two gXI gIZ g).mp hg with hg' | hg'
    · rcases (mem_two gXI gIZ k).mp hk with hk' | hk'
      · subst hg'; subst hk'
        exact (op_commute_iff gXI gXI).mpr (by
          show symplecticForm (symplecticX gXI.word, symplecticZ gXI.word)
            (symplecticX gXI.word, symplecticZ gXI.word) = 0
          decide)
      · subst hg'; subst hk'
        exact (op_commute_iff gXI gIZ).mpr (by
          show symplecticForm (symplecticX gXI.word, symplecticZ gXI.word)
            (symplecticX gIZ.word, symplecticZ gIZ.word) = 0
          decide)
    · rcases (mem_two gXI gIZ k).mp hk with hk' | hk'
      · subst hg'; subst hk'
        exact (op_commute_iff gIZ gXI).mpr (by
          show symplecticForm (symplecticX gIZ.word, symplecticZ gIZ.word)
            (symplecticX gXI.word, symplecticZ gXI.word) = 0
          decide)
      · subst hg'; subst hk'
        exact (op_commute_iff gIZ gIZ).mpr (by
          show symplecticForm (symplecticX gIZ.word, symplecticZ gIZ.word)
            (symplecticX gIZ.word, symplecticZ gIZ.word) = 0
          decide)

/-- **The group-level `-I` counterexample `[X, -X]` also satisfies `CommutingHermitianPaulis`**
(the operators of `X` and `-X` commute). -/
theorem X_negX_commutingHermitian : CommutingHermitianPaulis [gX, gNegX] := by
  refine ⟨?_, ?_⟩
  · intro g hg
    rcases (mem_two gX gNegX g).mp hg with h | h
    · rw [h]
      exact Or.inl rfl
    · rw [h]
      exact Or.inr rfl
  · intro g hg k hk
    rcases (mem_two gX gNegX g).mp hg with hg' | hg'
    · rcases (mem_two gX gNegX k).mp hk with hk' | hk'
      · subst hg'; subst hk'
        exact (op_commute_iff gX gX).mpr (by
          show symplecticForm (symplecticX gX.word, symplecticZ gX.word)
            (symplecticX gX.word, symplecticZ gX.word) = 0
          decide)
      · subst hg'; subst hk'
        exact (op_commute_iff gX gNegX).mpr (by
          show symplecticForm (symplecticX gX.word, symplecticZ gX.word)
            (symplecticX gNegX.word, symplecticZ gNegX.word) = 0
          decide)
    · rcases (mem_two gX gNegX k).mp hk with hk' | hk'
      · subst hg'; subst hk'
        exact (op_commute_iff gNegX gX).mpr (by
          show symplecticForm (symplecticX gNegX.word, symplecticZ gNegX.word)
            (symplecticX gX.word, symplecticZ gX.word) = 0
          decide)
      · subst hg'; subst hk'
        exact (op_commute_iff gNegX gNegX).mpr (by
          show symplecticForm (symplecticX gNegX.word, symplecticZ gNegX.word)
            (symplecticX gNegX.word, symplecticZ gNegX.word) = 0
          decide)

/-- The generated group contains the identity (the two-qubit instance). -/
theorem generatedSubgroup_one_mem_XI_IZ :
    (1 : PauliElem 2) ∈ generatedSubgroup [gXI, gIZ] :=
  generatedSubgroup_one_mem [gXI, gIZ]

/-- The generated group contains the identity (the empty-register instance). -/
theorem generatedSubgroup_one_mem_empty :
    (1 : PauliElem 0) ∈ generatedSubgroup ([] : List (PauliElem 0)) :=
  generatedSubgroup_one_mem []

/-- Each generator itself lies in the generated group (the `[X ⊗ I, I ⊗ Z]` instance). -/
theorem gXI_in_generatedSubgroup : gXI ∈ generatedSubgroup [gXI, gIZ] := by
  refine ⟨[true, false], ⟨by decide, ?_⟩⟩
  decide

/-- Each generator itself lies in the generated group (the `[X ⊗ I, I ⊗ Z]` instance, the
other generator). -/
theorem gIZ_in_generatedSubgroup : gIZ ∈ generatedSubgroup [gXI, gIZ] := by
  refine ⟨[false, true], ⟨by decide, ?_⟩⟩
  decide

/-- The generated group is closed under multiplication — the product of the two generators
is still in the group. -/
theorem generatedSubgroup_mul_mem_XI_IZ :
    PauliElem.mul gXI gIZ ∈ generatedSubgroup [gXI, gIZ] :=
  generatedSubgroup_mul_mem [gXI, gIZ] XI_IZ_commutingHermitian
    gXI_in_generatedSubgroup gIZ_in_generatedSubgroup

/-- Closure under multiplication also applies to the counterexample list `[X, -X]`, which
**generates `-I` as a product**: `(-I) * (-I)` is still in the generated group. -/
theorem generatedSubgroup_mul_mem_minusI_case :
    PauliElem.mul gMinusI gMinusI ∈ generatedSubgroup [gX, gNegX] :=
  generatedSubgroup_mul_mem [gX, gNegX] X_negX_commutingHermitian
    (minusI_in_generatedSubgroup) (minusI_in_generatedSubgroup)

/-- The element-level mask-XOR homomorphism (the concrete instance `[X ⊗ I, I ⊗ Z]`). -/
theorem maskProduct_xor_XI_IZ :
    maskProduct [gXI, gIZ] (maskXor ([true, false] : Mask) ([false, true] : Mask))
      = maskProduct [gXI, gIZ] ([true, false] : Mask)
        * maskProduct [gXI, gIZ] ([false, true] : Mask) :=
  maskProduct_xor [gXI, gIZ] XI_IZ_commutingHermitian ([true, false] : Mask)
    ([false, true] : Mask) (by decide) (by decide)

/-- Commuting operators imply commuting **Pauli elements** (the concrete instance `X ⊗ I`
and `I ⊗ Z`). -/
theorem pauliElem_mul_comm_XI_IZ :
    PauliElem.mul gXI gIZ = PauliElem.mul gIZ gXI := by
  refine pauliElem_mul_comm_of_op_commute ?_
  exact (op_commute_iff gXI gIZ).mpr (by
    show symplecticForm (symplecticX gXI.word, symplecticZ gXI.word)
      (symplecticX gIZ.word, symplecticZ gIZ.word) = 0
    decide)

/-- A zero symplectic form implies commuting elements (`X ⊗ I` and `I ⊗ Z`). -/
theorem pauliElem_mul_comm_of_form_zero_XI_IZ :
    PauliElem.mul gXI gIZ = PauliElem.mul gIZ gXI :=
  pauliElem_mul_comm_of_form_zero (by
    show symplecticForm (symplecticVec gXI.word) (symplecticVec gIZ.word) = 0
    decide)

/-- On the empty register the generated group contains only the identity. -/
theorem generatedSubgroup_empty_eq_singleton :
    generatedSubgroup ([] : List (PauliElem 0)) = {1} := by
  ext p
  constructor
  · intro hp
    obtain ⟨m, hm, hprod⟩ := hp
    have hm' : m = [] := by simpa using hm
    subst hm'
    simpa [maskProduct] using hprod.symm
  · intro hp
    simp only [Set.mem_singleton_iff] at hp
    subst hp
    exact generatedSubgroup_one_mem []

/-! ## Code-space dimension, existence and uniqueness of the stabilizer state (final part)

This section consumes the **code-space endpoint** results built here (not a repackaging of
the fixed projector idempotence):

* `tXI_IZ_consistent`: the two-qubit tableau (rows `X ⊗ I` and `I ⊗ Z`) is consistent;
* `tXI_IZ_generators`: its generator list is exactly `[X ⊗ I, I ⊗ Z]`;
* `tXI_IZ_codeSpace_finrank`: the **code-space dimension is `2^(n-k) = 1`**
  (trace = dimension of the image);
* `tXI_IZ_exists_normalized_codeState`: a **genuinely normalized stabilizer state exists in
  the code space**;
* `tXI_IZ_unique_stabilizerState`: the stabilizer state is **unique (up to a nonzero global
  phase)**;
* `XI_IZ_mul_herm_comm_herm`: the product of commuting Hermitian generators is still
  Hermitian;
* `XI_symplectic_phase_complete`: the pair (symplectic vector, phase) **completely
  determines** the Pauli group element. -/

/-- A two-qubit tableau: row `0` is `X ⊗ I`, row `1` is `I ⊗ Z`. -/
def tXI_IZ : Tableau 2 2 := fun a => if a = 0 then encode gXI else encode gIZ

/-- Row `0` of `tXI_IZ` decodes to `X ⊗ I`. -/
theorem tXI_IZ_decode_zero : (tXI_IZ (0 : Fin 2)).decode = gXI := by
  simp [tXI_IZ, decode_encode]

/-- Row `1` of `tXI_IZ` decodes to `I ⊗ Z`. -/
theorem tXI_IZ_decode_one : (tXI_IZ (1 : Fin 2)).decode = gIZ := by
  simp [tXI_IZ, decode_encode]

/-- The elements of `Fin 2` are only `0` and `1`. -/
theorem fin2_cases (a : Fin 2) : a = 0 ∨ a = 1 := by
  have h := a.isLt
  omega

/-- `tXI_IZ` is a consistent tableau (each row Hermitian, pairwise commuting). -/
theorem tXI_IZ_consistent : ConsistentTableau tXI_IZ := by
  constructor
  · intro a
    rcases fin2_cases a with rfl | rfl
    · rw [tXI_IZ_decode_zero]
      exact Or.inl rfl
    · rw [tXI_IZ_decode_one]
      exact Or.inl rfl
  · intro a b
    rcases fin2_cases a with rfl | rfl
    · rcases fin2_cases b with rfl | rfl
      · rw [tXI_IZ_decode_zero]
      · rw [tXI_IZ_decode_zero, tXI_IZ_decode_one]
        exact (op_commute_iff gXI gIZ).mpr (by
          show symplecticForm (symplecticX gXI.word, symplecticZ gXI.word)
            (symplecticX gIZ.word, symplecticZ gIZ.word) = 0
          decide)
    · rcases fin2_cases b with rfl | rfl
      · rw [tXI_IZ_decode_one, tXI_IZ_decode_zero]
        exact (op_commute_iff gIZ gXI).mpr (by
          show symplecticForm (symplecticX gIZ.word, symplecticZ gIZ.word)
            (symplecticX gXI.word, symplecticZ gXI.word) = 0
          decide)
      · rw [tXI_IZ_decode_one]

/-- The generator list of `tXI_IZ` is exactly `[X ⊗ I, I ⊗ Z]`. -/
theorem tXI_IZ_generators : tableauGenerators tXI_IZ = [gXI, gIZ] := by
  have hfr : List.finRange 2 = [⟨0, by decide⟩, ⟨1, by decide⟩] := by
    simp [List.finRange]
  rw [tableauGenerators, hfr]
  simp [tXI_IZ, decode_encode]

/-- The generator list of `tXI_IZ` is word-level independent. -/
theorem tXI_IZ_independent : IndependentGenerators (tableauGenerators tXI_IZ) := by
  rw [tXI_IZ_generators]
  exact XI_IZ_independent

/-- The **code-space dimension of `tXI_IZ` is `2^(n-k) = 1`**. -/
theorem tXI_IZ_codeSpace_finrank : Module.finrank ℂ (codeSpace tXI_IZ) = 1 := by
  rw [finrank_codeSpace (k := 2) tXI_IZ (by rw [tXI_IZ_generators]; decide) (by decide)
    tXI_IZ_consistent tXI_IZ_independent]
  simp

/-- A **genuinely normalized stabilizer state exists** in the code space of `tXI_IZ`. -/
theorem tXI_IZ_exists_normalized_codeState :
    ∃ ψ : QState (Reg 2), Normalized ψ ∧ ψ ∈ codeSpace tXI_IZ := by
  exact exists_normalized_codeState (k := 2) tXI_IZ (by rw [tXI_IZ_generators]; decide)
    (by decide) tXI_IZ_consistent tXI_IZ_independent

/-- The stabilizer states of `tXI_IZ` are **unique** (up to a nonzero global phase). -/
theorem tXI_IZ_unique_stabilizerState :
    ∀ ψ₁ ψ₂ : QState (Reg 2), ψ₁ ∈ codeSpace tXI_IZ → ψ₂ ∈ codeSpace tXI_IZ →
      Normalized ψ₁ → Normalized ψ₂ → ∃ lam : ℂ, lam ≠ 0 ∧ ψ₂ = lam • ψ₁ := by
  exact unique_stabilizerState tXI_IZ tXI_IZ_consistent (by rw [tXI_IZ_generators]; decide)
    tXI_IZ_independent

/-- The product of commuting Hermitian generators is still a Hermitian Pauli. -/
theorem XI_IZ_mul_herm_comm_herm : IsHermitianPauli (PauliElem.mul gXI gIZ) :=
  mul_herm_comm_herm (Or.inl rfl) (Or.inl rfl) (by
    exact (op_commute_iff gXI gIZ).mpr (by
      show symplecticForm (symplecticX gXI.word, symplecticZ gXI.word)
        (symplecticX gIZ.word, symplecticZ gIZ.word) = 0
      decide))

/-- The symplectic vector and the phase **completely determine** the Pauli group element. -/
theorem XI_symplectic_phase_complete :
    ∀ (p q : PauliElem 2),
      symplecticVec p.word = symplecticVec q.word → p.phase = q.phase → p = q := by
  intro p q h1 h2
  exact pauliElem_eq_of_symplecticVec_phase h1 h2

/-! ## Born branch laws of multi-row anticommuting measurements

This section consumes the **measurement branch laws** built here (stronger than the fixed
"designated row" version):

* `tXI_IZ_maskProduct_fixes_codeSpace`: every mask product of the tableau's generator list
  acts as `+1` on the code space;
* `tXI_IZ_group_product_branch_deterministic`: measuring a **generated-group element** (here
  `X ⊗ I · I ⊗ Z`) is a **deterministic branch**;
* `tXI_IZ_row0_anticommutes_gZI`: `Z ⊗ I` **anticommutes** with row `0` of `tXI_IZ`;
* `tXI_IZ_pauliBranch_equiprobable_of_anticommute_some`: when the measured Pauli
  anticommutes with **some row**, the two branches have **equal mass**;
* `tXI_IZ_pauliBranchMass_fairBit_of_anticommute_some`: those branch probabilities equal the
  abstract fair-bit distribution exactly. -/

/-- The two-qubit Pauli word `Z ⊗ I`. -/
def wordZI : PauliWord 2 := fun i => if i = 0 then .Z else .I

/-- The Pauli element of `Z ⊗ I` (phase `0`). -/
def gZI : PauliElem 2 := ⟨wordZI, 0⟩

/-- Every mask product of the generator list of `tXI_IZ` acts as `+1` on the code space. -/
theorem tXI_IZ_maskProduct_fixes_codeSpace (ψ : QState (Reg 2)) (hψ : ψ ∈ codeSpace tXI_IZ)
    (mask : Mask) (hmask : mask.length = 2) :
    op (maskProduct (tableauGenerators tXI_IZ) mask) *ᵥ ψ = ψ :=
  op_maskProduct_fixes_codeSpace tXI_IZ ψ hψ mask (by
    rw [tXI_IZ_generators]
    exact hmask)

/-- `X ⊗ I · I ⊗ Z` lies in the generated group of `tXI_IZ`. -/
theorem tXI_IZ_group_product_mem :
    (PauliElem.mul gXI gIZ) ∈ generatedSubgroup (tableauGenerators tXI_IZ) := by
  rw [tXI_IZ_generators]
  refine ⟨[true, true], by decide, ?_⟩
  simp [maskProduct, pauliElem_mul_one]

/-- Measuring a generated-group element is a **deterministic branch** (the `+1` branch keeps
all Born mass). -/
theorem tXI_IZ_group_product_branch_deterministic (ψ : QState (Reg 2)) (hψ : ψ ∈ codeSpace tXI_IZ) :
    Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement.ProjectiveBranchMass (pauliBranchProjector (PauliElem.mul gXI gIZ) true) true ψ
        = MeasureProb ψ Finset.univ ∧
      Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement.ProjectiveBranchMass (pauliBranchProjector (PauliElem.mul gXI gIZ) true) false ψ = 0 :=
  pauliBranch_deterministic_of_generatedSubgroup tXI_IZ ψ hψ (PauliElem.mul gXI gIZ)
    (Or.inl rfl) tXI_IZ_group_product_mem

/-- `Z ⊗ I` **anticommutes** with row `0` (`X ⊗ I`) of `tXI_IZ`. -/
theorem tXI_IZ_row0_anticommutes_gZI :
    op (tXI_IZ (0 : Fin 2)).decode * op gZI = - (op gZI * op (tXI_IZ (0 : Fin 2)).decode) := by
  rw [tXI_IZ_decode_zero]
  have hsym := op_mul_comm_symplectic gXI gZI
  have hform : symplecticForm (symplecticX gXI.word, symplecticZ gXI.word)
      (symplecticX gZI.word, symplecticZ gZI.word) = 1 := by decide
  rw [hform] at hsym
  have hval : (1 : ZMod 2).val = 1 := by decide
  have hpow : ((-1 : ℂ) ^ (1 : ZMod 2).val) = (-1 : ℂ) := by
    rw [hval, pow_one]
  rw [hpow, neg_smul_one] at hsym
  exact hsym

/-- When the measured Pauli anticommutes with some row, the two branches have equal mass. -/
theorem tXI_IZ_pauliBranch_equiprobable_of_anticommute_some (ψ : QState (Reg 2))
    (hψ : ψ ∈ codeSpace tXI_IZ) :
    Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement.ProjectiveBranchMass (pauliBranchProjector gZI true) true ψ = MeasureProb ψ Finset.univ / 2 ∧
      Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement.ProjectiveBranchMass (pauliBranchProjector gZI true) false ψ = MeasureProb ψ Finset.univ / 2 :=
  pauliBranch_equiprobable_of_anticommute_some tXI_IZ ψ hψ gZI (Or.inl rfl)
    ⟨0, tXI_IZ_row0_anticommutes_gZI⟩

/-- The branch probabilities above equal the abstract fair-bit distribution exactly. -/
theorem tXI_IZ_pauliBranchMass_fairBit_of_anticommute_some :
    ∃ ψ : QState (Reg 2), Normalized ψ ∧ ψ ∈ codeSpace tXI_IZ ∧
      Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement.ProjectiveBranchMass (pauliBranchProjector gZI true) true ψ = fairBitLaw.prob true ∧
      Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement.ProjectiveBranchMass (pauliBranchProjector gZI true) false ψ = fairBitLaw.prob false := by
  obtain ⟨ψ, hn, hψ⟩ := tXI_IZ_exists_normalized_codeState
  refine ⟨ψ, hn, hψ, ?_⟩
  exact pauliBranchMass_fairBit_of_anticommute_some tXI_IZ ψ hψ hn gZI (Or.inl rfl)
    ⟨0, tXI_IZ_row0_anticommutes_gZI⟩

/-! ## First nontrivial instances of the reverse extraction (necessary conditions and a
concrete counterexample)

* `phiZero1_full_support_value_zero`: **a full-support stabilizer function must take the
  value `±1` at `x = 0`** — the first instance of "quadratic consistency";
* `not_isStabilizerFun_one_imag_consumer`: on `n = 1`, `x ↦ (if x = 0 then i else 1)` is
  **not** a stabilizer function (so the quadratic phase parameters cannot be reverse-extracted
  from "affine support + fourth-root values" alone). -/

/-- A full-support stabilizer function must take the value `±1` at `x = 0`. -/
theorem phiZero1_full_support_value_zero :
    ∀ (φ : Qatlib.Concepts.PauliClifford.ExactRank.BooleanVec 1 → ℂ), Qatlib.Concepts.PauliClifford.ExactRank.IsStabilizerFun φ → φ 0 ≠ 0 → φ 0 ∈ ({1, -1} : Set ℂ) :=
  fun φ hφ hne => isStabilizerFun_value_zero φ hφ hne

/-- **A concrete counterexample**: on `n = 1`, `x ↦ (if x = 0 then i else 1)` is not a
stabilizer function. -/
theorem not_isStabilizerFun_one_imag_consumer :
    ¬ Qatlib.Concepts.PauliClifford.ExactRank.IsStabilizerFun (fun x : Qatlib.Concepts.PauliClifford.ExactRank.BooleanVec 1 => if x = 0 then Complex.I else 1) :=
  not_isStabilizerFun_one_imag

/-! ## The global Clifford ensemble — symplectic representation, commute patterns and
third-order tensor moments

This section consumes the corresponding results of
`Qatlib.Concepts.PauliClifford.PauliAlgebra.StabilizerDesign`:

* `XI_IZ_cliffordAction_preserves_commute`: Clifford conjugation **preserves commutativity of
  the actual operators in both directions** (on concrete two-qubit Paulis);
* `XI_IZ_symplecticVec_cliffordAction`: the fixed letter-level `cliffordAction` agrees with
  the explicit symplectic map `cliffordSymplecticMap` on concrete instances;
* `three_pauli_commute_pattern`: the **commute pattern** on which third-order tensor
  moments depend is invariant under Clifford circuits;
* `degenerate_cnot_not_symplectic`: the degenerate `CNOT` (control equal to target) does
  **not** preserve the symplectic form — the "legal gate" hypothesis is not a formality. -/

/-- The `H` gate on two qubits (acting on qubit `0`). -/
def gateH0 : CliffordGate 2 := .H 0

/-- The `CNOT` gate on two qubits (control `0`, target `1`). -/
def gateCNOT01 : CliffordGate 2 := .CNOT 0 1

/-- The `H` gate is a legal Clifford gate. -/
theorem gateH0_legal : legalGate gateH0 := by simp [gateH0, legalGate]

/-- The `CNOT` gate (control `0`, target `1`) is a legal Clifford gate. -/
theorem gateCNOT01_legal : legalGate gateCNOT01 := by
  simp [gateCNOT01, legalGate]

/-- Clifford conjugation **preserves commutativity of the actual operators in both
directions** (the `H` gate, concrete two-qubit Paulis). -/
theorem XI_IZ_cliffordAction_preserves_commute :
    (op (cliffordAction gateH0 gXI) * op (cliffordAction gateH0 gIZ)
        = op (cliffordAction gateH0 gIZ) * op (cliffordAction gateH0 gXI))
      ↔ op gXI * op gIZ = op gIZ * op gXI :=
  cliffordAction_preserves_commute gateH0 gateH0_legal gXI gIZ

/-- Clifford conjugation preserves the symplectic form (the `CNOT` gate, concrete two-qubit
Paulis). -/
theorem XI_IZ_symplecticForm_cliffordAction :
    symplecticForm (symplecticVec (cliffordAction gateCNOT01 gXI).word)
        (symplecticVec (cliffordAction gateCNOT01 gIZ).word)
      = symplecticForm (symplecticVec gXI.word) (symplecticVec gIZ.word) :=
  symplecticForm_cliffordAction gateCNOT01 gateCNOT01_legal gXI gIZ

/-- The letter-level `cliffordAction` agrees with the explicit symplectic map (the `H` gate,
concrete two-qubit Paulis). -/
theorem XI_IZ_symplecticVec_cliffordAction :
    symplecticVec (cliffordAction gateH0 gXI).word
      = cliffordSymplecticMap gateH0 (symplecticVec gXI.word) :=
  symplecticVec_cliffordAction gateH0 gateH0_legal gXI

/-- **The invariant behind third-order tensor moments**: Clifford circuits preserve the
pairwise commutation relations of three Paulis.

This is exactly the support constraint of third-order design moments in the Pauli basis: the
support of the third moment `Φ^⊗3(P₁ ⊗ P₂ ⊗ P₃)` can only lie on triples with the **same
commute pattern** as `(P₁, P₂, P₃)`. -/
theorem three_pauli_commute_pattern :
    ((op (cliffordActionCircuit [gateH0] gXI) * op (cliffordActionCircuit [gateH0] gIZ)
        = op (cliffordActionCircuit [gateH0] gIZ) * op (cliffordActionCircuit [gateH0] gXI))
      ↔ (op gXI * op gIZ = op gIZ * op gXI))
      ∧ ((op (cliffordActionCircuit [gateH0] gXI) * op (cliffordActionCircuit [gateH0] gXI)
        = op (cliffordActionCircuit [gateH0] gXI) * op (cliffordActionCircuit [gateH0] gXI))
      ↔ (op gXI * op gXI = op gXI * op gXI))
      ∧ ((op (cliffordActionCircuit [gateH0] gIZ) * op (cliffordActionCircuit [gateH0] gXI)
        = op (cliffordActionCircuit [gateH0] gXI) * op (cliffordActionCircuit [gateH0] gIZ))
      ↔ (op gIZ * op gXI = op gXI * op gIZ)) := by
  have hlegal : ∀ g ∈ ([gateH0] : CliffordCircuit 2), legalGate g := by
    intro g hg
    simp only [List.mem_singleton] at hg
    subst hg
    exact gateH0_legal
  exact cliffordActionCircuit_preserves_commute_pattern [gateH0] hlegal gXI gIZ gXI

/-- **A boundary case**: the degenerate `CNOT` (control equal to target) does **not** preserve
    the symplectic form, so the "legal Clifford gate" hypothesis is not a formality. -/
theorem degenerate_cnot_not_symplectic :
    siteForm (pauliMul1 .X (cnotTargetCross .X)) (pauliMul1 .Y (cnotTargetCross .Y))
      ≠ siteForm .X .Y :=
  siteForm_cnot_degenerate_not

/-- The two-qubit Pauli word `X ⊗ X` (a **nonlocal** observable acting on both qubits at
once). -/
def wordXX : PauliWord 2 := fun i => if i = 0 then .X else .X

/-- The two-qubit Pauli word `Z ⊗ Z`. -/
def wordZZ : PauliWord 2 := fun i => if i = 0 then .Z else .Z

/-- The Pauli element of `X ⊗ X` (phase `0`). -/
def gXX : PauliElem 2 := ⟨wordXX, 0⟩

/-- The Pauli element of `Z ⊗ Z` (phase `0`). -/
def gZZ : PauliElem 2 := ⟨wordZZ, 0⟩

/-- `X ⊗ X` **does not commute** with `I ⊗ Z`, while `X ⊗ X` commutes with `X ⊗ I` —
    the commute pattern of a nonlocal observable is genuinely nontrivial. -/
theorem nonlocal_pattern :
    (op gXX * op gIZ ≠ op gIZ * op gXX) ∧ (op gXX * op gXI = op gXI * op gXX) := by
  constructor
  · intro h
    exact absurd ((op_commute_iff_symplecticVec_form_zero gXX gIZ).mp h) (by decide)
  · exact (op_commute_iff_symplecticVec_form_zero gXX gXI).mpr (by decide)

/-- A global Clifford circuit (`CNOT` followed by `H`) preserves the pairwise commute pattern
    of **three** Paulis (including the nonlocal `X ⊗ X`).

This is the three-Pauli instance of the support constraint of the third-order tensor moment
`Φ^⊗3` in the Pauli basis: the support of the third moment can only lie on triples with the
same commute pattern. -/
theorem nonlocal_third_order_pattern :
    ((op (cliffordActionCircuit [gateCNOT01, gateH0] gXX)
          * op (cliffordActionCircuit [gateCNOT01, gateH0] gIZ)
        = op (cliffordActionCircuit [gateCNOT01, gateH0] gIZ)
          * op (cliffordActionCircuit [gateCNOT01, gateH0] gXX))
      ↔ (op gXX * op gIZ = op gIZ * op gXX))
      ∧ ((op (cliffordActionCircuit [gateCNOT01, gateH0] gXX)
          * op (cliffordActionCircuit [gateCNOT01, gateH0] gIZ)
        = op (cliffordActionCircuit [gateCNOT01, gateH0] gIZ)
          * op (cliffordActionCircuit [gateCNOT01, gateH0] gXX))
      ↔ (op gXX * op gIZ = op gIZ * op gXX))
      ∧ ((op (cliffordActionCircuit [gateCNOT01, gateH0] gIZ)
          * op (cliffordActionCircuit [gateCNOT01, gateH0] gIZ)
        = op (cliffordActionCircuit [gateCNOT01, gateH0] gIZ)
          * op (cliffordActionCircuit [gateCNOT01, gateH0] gIZ))
      ↔ (op gIZ * op gIZ = op gIZ * op gIZ)) := by
  have hlegal : ∀ g ∈ ([gateCNOT01, gateH0] : CliffordCircuit 2), legalGate g := by
    intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl
    · exact gateCNOT01_legal
    · exact gateH0_legal
  exact cliffordActionCircuit_preserves_commute_pattern [gateCNOT01, gateH0] hlegal gXX gIZ gIZ

/-! ## Clifford orbits of Pauli directions (strict consumers of transitivity)

This section consumes the **geometric part of Pauli mixing** (site-wise canonicalization,
`CNOT` reduction and transitivity):

* `siteCanonical_x_concrete`: the site's `x` component after site-wise canonicalization
  (normalized to `1` when the local Pauli is non-identity);
* `cnot_reduce_concrete`: `CNOT` reduction sends the `x` component to the zero position;
* `transitivity_XX_explicit`: the symplectic direction of the **nonlocal** Pauli `X ⊗ X`
  is sent to `e₀` by a **concrete** Clifford circuit;
* `transitivity_Z`: existence for the single-qubit `Z` direction via the transitivity
  theorem;
* `g4_transitivity_nonzero`: a circuit exists between any two nonzero Pauli directions (the
  existential form of transitivity). -/

/-- The site's `x` component after site-wise canonicalization (site `0` of `X ⊗ X`: the
    local `X` is non-identity, canonicalized to `1`). -/
theorem siteCanonical_x_concrete :
    (siteCanonicalVector (0 : Fin 2) (symplecticVec wordXX)).1 0 = 1 :=
  siteCanonicalVector_x (0 : Fin 2) (symplecticVec wordXX)

/-- `CNOT` reduction sends the two-qubit `x = (1, 1)` to `e₀`. -/
theorem cnot_reduce_concrete :
    cliffordSymplecticCircuit (cnotReduceCircuit (0 : Fin 2) (1 : Fin 2) (fun _ => 1))
      ((fun _ => 1), 0) = ((fun j => if j = (0 : Fin 2) then 1 else 0), 0) := by
  exact cnotReduceCircuit_effect (0 : Fin 2) (1 : Fin 2) (fun _ => 1) (by decide) (by decide)

/-- The symplectic direction of `X ⊗ X` is sent to `e₀` by the **concrete** Clifford circuit
    `[S 0, S 0, S 1, S 1, CNOT 0 1]`.

This chains together site-wise canonicalization (mapping both `X`s to `X` with `z` cleared)
and `CNOT` reduction (using qubit `0` as control to clear the `X` on qubit `1`) — a
**checkable instance** of the transitivity theorem. -/
theorem transitivity_XX_explicit :
    cliffordSymplecticCircuit
        [.S (0 : Fin 2), .S (0 : Fin 2), .S (1 : Fin 2), .S (1 : Fin 2), .CNOT (0 : Fin 2) (1 : Fin 2)]
        (symplecticVec wordXX) = ((fun j => if j = (0 : Fin 2) then 1 else 0), 0) := by
  decide

/-- The symplectic direction of the single-qubit `Z` can be sent to `e₀` by some Clifford
circuit. -/
theorem transitivity_Z :
    ∃ (gs : CliffordCircuit 1),
      cliffordSymplecticCircuit gs (symplecticVec gZ.word)
        = ((fun j => if j = (0 : Fin 1) then 1 else 0), 0) := by
  have hne : symplecticVec gZ.word ≠ 0 := by
    intro h
    have h2 := symplecticVec_eq_zero_iff.mp h
    have h3 : gZ.word 0 = trivialWord 0 := congrFun h2 0
    simp [gZ, wordZ1, trivialWord] at h3
  obtain ⟨gs, _, hgs⟩ := pauliDirection_to_unit (0 : Fin 1) (symplecticVec gZ.word) hne
  exact ⟨gs, hgs⟩

/-- The symplectic action of a concrete circuit is invertible — the **reversed circuit** is
its inverse.

The circuit `[S 0, S 0, S 1, S 1, CNOT 0 1]` is exactly the one sending `X ⊗ X` to `e₀`;
this theorem shows that its reverse sends `e₀` back to the direction of `X ⊗ X`. -/
theorem circuit_inverse_concrete :
    cliffordSymplecticCircuit
        ([.S (0 : Fin 2), .S (0 : Fin 2), .S (1 : Fin 2), .S (1 : Fin 2),
          .CNOT (0 : Fin 2) (1 : Fin 2)]).reverse
        (cliffordSymplecticCircuit
          [.S (0 : Fin 2), .S (0 : Fin 2), .S (1 : Fin 2), .S (1 : Fin 2),
            .CNOT (0 : Fin 2) (1 : Fin 2)]
          (symplecticVec wordXX)) = symplecticVec wordXX :=
  cliffordSymplecticCircuit_inv
    [.S (0 : Fin 2), .S (0 : Fin 2), .S (1 : Fin 2), .S (1 : Fin 2), .CNOT (0 : Fin 2) (1 : Fin 2)]
    (by simp [legalGate]) (symplecticVec wordXX)

/-- Two **nonlocal** Pauli directions (`X ⊗ X` and `Z ⊗ Z`) lie on the same Clifford orbit.

This is the **geometric premise** of "Pauli mixing": equal probabilities for distinct
non-identity Paulis under the uniform average require any two target Paulis to be on the same
orbit. -/
theorem orbit_transitive_XX_ZZ :
    ∃ (gs : CliffordCircuit 2),
      cliffordSymplecticCircuit gs (symplecticVec wordXX) = symplecticVec wordZZ := by
  have h1 : symplecticVec wordXX ≠ 0 := by
    intro h
    have h2 := symplecticVec_eq_zero_iff.mp h
    have h3 : wordXX 0 = trivialWord 0 := congrFun h2 0
    simp [wordXX, trivialWord] at h3
  have h2 : symplecticVec wordZZ ≠ 0 := by
    intro h
    have h2' := symplecticVec_eq_zero_iff.mp h
    have h3 : wordZZ 0 = trivialWord 0 := congrFun h2' 0
    simp [wordZZ, trivialWord] at h3
  exact pauliDirection_orbit_transitive (0 : Fin 2) (symplecticVec wordXX)
    (symplecticVec wordZZ) h1 h2

/-! ## The rank of a stabilizer state depends only on the physical state (strict consumers)

This section consumes the rank-only-depends-on-the-physical-state results:

* `rank_smul_concrete`: a stabilizer function multiplied by the **global scalar** `i` has
  the same stabilizer rank as the original;
* `rank_normalized_concrete`: the stabilizer rank of the **normalized physical state**
  equals the stabilizer rank of its phase representative;
* `rank_positive_concrete`: a nonzero stabilizer function has stabilizer rank at least
  `1`. -/

/-- A stabilizer function multiplied by the **global scalar** `i` has the same stabilizer
rank as the original. -/
theorem rank_smul_concrete :
    Qatlib.Concepts.PauliClifford.ExactRank.stabilizerRank (fun x => Complex.I * phiZero1 x) = Qatlib.Concepts.PauliClifford.ExactRank.stabilizerRank phiZero1 :=
  stabilizerRank_smul phiZero1 Complex.I (by simp)

/-- The stabilizer rank of the **normalized physical state** equals the stabilizer rank of
its phase representative. -/
theorem rank_normalized_concrete :
    Qatlib.Concepts.PauliClifford.ExactRank.stabilizerRank (amplitudeFn (normalizedStabilizerState phiZero1)) = Qatlib.Concepts.PauliClifford.ExactRank.stabilizerRank phiZero1 :=
  stabilizerRank_normalizedStabilizerState phiZero1

/-- A nonzero stabilizer function has stabilizer rank at least `1`. -/
theorem rank_positive_concrete : 1 ≤ Qatlib.Concepts.PauliClifford.ExactRank.stabilizerRank phiZero1 := by
  have hne : phiZero1 ≠ 0 := by
    intro hzero
    have h1 : phiZero1 0 = 0 := congrFun hzero 0
    have hm : (0 : Qatlib.Concepts.PauliClifford.ExactRank.BooleanVec 1) ∈ affZero1 := (affZero1_eq_zero 0).2 rfl
    have h2 : phiZero1 0 = 1 := by
      simp [phiZero1, hm, Qatlib.Concepts.PauliClifford.ExactRank.booleanDot, Qatlib.Concepts.PauliClifford.ExactRank.quadFun]
    rw [h2] at h1
    exact absurd h1 one_ne_zero
  by_contra h
  have hz : Qatlib.Concepts.PauliClifford.ExactRank.stabilizerRank phiZero1 = 0 := by omega
  exact hne ((Qatlib.Concepts.PauliClifford.ExactRank.StabilizerRank.stabilizerRank_eq_zero phiZero1).mp hz)

/-! ## Generator **elimination** and **generated-group preservation** (strict consumers)

This section consumes the elimination algorithm and its generated-group preservation:

* `eliminate_independent`: eliminating an independent generator list **discards no**
  generator;
* `eliminate_redundant`: eliminating a redundant generator list **discards** the redundant
  entries;
* `eliminate_preserves_group`: elimination **preserves the generated group** (independent
  and redundant cases). -/

/-- Eliminating the independent generator list `[X ⊗ I, I ⊗ Z]` **discards no** generator
    (neither is expressible by the other). -/
theorem eliminate_independent : eliminateGenerators [gXI, gIZ] = [gXI, gIZ] := by
  decide

/-- Eliminating the redundant generator list `[X ⊗ I, X ⊗ I]` gives exactly `[X ⊗ I]` —
    the redundant generator is discarded. -/
theorem eliminate_redundant : eliminateGenerators [gXI, gXI] = [gXI] := by
  decide

/-- Elimination **preserves the generated group** (the independent case). -/
theorem eliminate_preserves_group :
    generatedSubgroup (eliminateGenerators [gXI, gIZ]) = generatedSubgroup [gXI, gIZ] :=
  generatedSubgroup_eliminateGenerators [gXI, gIZ] XI_IZ_commutingHermitian

/-- Elimination **preserves the generated group** (the redundant case) — the redundant entry
    is discarded but the group is unchanged. -/
theorem eliminate_preserves_group_redundant :
    generatedSubgroup (eliminateGenerators [gXI, gXI]) = generatedSubgroup [gXI, gXI] := by
  have hcomm : CommutingHermitianPaulis [gXI, gXI] := by
    refine ⟨?_, ?_⟩
    · intro g hg
      rcases (mem_two gXI gXI g).mp hg with h | h
      · rw [h]
        exact Or.inl rfl
      · rw [h]
        exact Or.inl rfl
    · intro g hg k hk
      rcases (mem_two gXI gXI g).mp hg with hg' | hg'
      · rcases (mem_two gXI gXI k).mp hk with hk' | hk'
        · subst hg'; subst hk'
          exact (op_commute_iff gXI gXI).mpr (by
            show symplecticForm (symplecticX gXI.word, symplecticZ gXI.word)
              (symplecticX gXI.word, symplecticZ gXI.word) = 0
            decide)
        · subst hg'; subst hk'
          exact (op_commute_iff gXI gXI).mpr (by
            show symplecticForm (symplecticX gXI.word, symplecticZ gXI.word)
              (symplecticX gXI.word, symplecticZ gXI.word) = 0
            decide)
      · rcases (mem_two gXI gXI k).mp hk with hk' | hk'
        · subst hg'; subst hk'
          exact (op_commute_iff gXI gXI).mpr (by
            show symplecticForm (symplecticX gXI.word, symplecticZ gXI.word)
              (symplecticX gXI.word, symplecticZ gXI.word) = 0
            decide)
        · subst hg'; subst hk'
          exact (op_commute_iff gXI gXI).mpr (by
            show symplecticForm (symplecticX gXI.word, symplecticZ gXI.word)
              (symplecticX gXI.word, symplecticZ gXI.word) = 0
            decide)
  exact generatedSubgroup_eliminateGenerators [gXI, gXI] hcomm

/-! ## Elimination preserves the averaged projector, independence of the eliminated list and
the rank of the generated group (continued)

This section consumes the corresponding results together with the rank-based dimension
theorem:

* `XI_XI_commutingHermitian`: a commuting Hermitian list of two **identical** generators;
* `eliminate_preserves_projector`: elimination **preserves the averaged projector**
  (redundant case);
* `eliminate_redundant_independent`: after elimination the redundant generators are
  **independent** (under the group-level `-I` exclusion);
* `rank_redundant` / `rank_independent`: the **rank** of the generated group (`1` for
  the redundant list, `2` for the independent one);
* `tXI_XI_*`: a tableau with two **identical** rows (the redundant case);
* `eliminate_preserves_code_space`: elimination **preserves the code space**;
* `code_space_dim_redundant`: with redundant generators the code-space dimension is
  computed from the **rank** — rank `1` gives dimension `2^(2-1) = 2`, not the `2^(2-2) = 1`
  obtained by counting generators. -/

/-- Two **identical** generators `X ⊗ I` form a commuting Hermitian list. -/
theorem XI_XI_commutingHermitian : CommutingHermitianPaulis [gXI, gXI] := by
  refine ⟨?_, ?_⟩
  · intro g hg
    rcases (mem_two gXI gXI g).mp hg with h | h
    · rw [h]
      exact Or.inl rfl
    · rw [h]
      exact Or.inl rfl
  · intro g hg k hk
    rcases (mem_two gXI gXI g).mp hg with hg' | hg'
    · rcases (mem_two gXI gXI k).mp hk with hk' | hk'
      · subst hg'; subst hk'
        exact (op_commute_iff gXI gXI).mpr (by
          show symplecticForm (symplecticX gXI.word, symplecticZ gXI.word)
            (symplecticX gXI.word, symplecticZ gXI.word) = 0
          decide)
      · subst hg'; subst hk'
        exact (op_commute_iff gXI gXI).mpr (by
          show symplecticForm (symplecticX gXI.word, symplecticZ gXI.word)
            (symplecticX gXI.word, symplecticZ gXI.word) = 0
          decide)
    · rcases (mem_two gXI gXI k).mp hk with hk' | hk'
      · subst hg'; subst hk'
        exact (op_commute_iff gXI gXI).mpr (by
          show symplecticForm (symplecticX gXI.word, symplecticZ gXI.word)
            (symplecticX gXI.word, symplecticZ gXI.word) = 0
          decide)
      · subst hg'; subst hk'
        exact (op_commute_iff gXI gXI).mpr (by
          show symplecticForm (symplecticX gXI.word, symplecticZ gXI.word)
            (symplecticX gXI.word, symplecticZ gXI.word) = 0
          decide)

/-- Elimination **preserves the averaged projector** (the redundant case). -/
theorem eliminate_preserves_projector :
    projectorAux (eliminateGenerators [gXI, gXI]) = projectorAux [gXI, gXI] :=
  projectorAux_eliminateGenerators [gXI, gXI] XI_XI_commutingHermitian

/-- The group-level `-I` exclusion: the subgroup generated by `[X ⊗ I, X ⊗ I]` does not
contain `-I`. -/
theorem XI_XI_minusI_excluded : minusI 2 ∉ generatedSubgroup [gXI, gXI] := by
  have hgen : generatedSubgroup [gXI, gXI] = generatedSubgroup [gXI] :=
    generatedSubgroup_cons_of_mem XI_XI_commutingHermitian (self_mem_cons gXI [])
  intro hcon
  rw [hgen] at hcon
  exact (not_contains_minusI_of_independent [gXI] XI_independent) hcon

/-- After elimination the redundant generators `[X ⊗ I, X ⊗ I]` are **independent** (under
the group-level `-I` exclusion). -/
theorem eliminate_redundant_independent :
    IndependentGenerators (eliminateGenerators [gXI, gXI]) :=
  independent_eliminateGenerators [gXI, gXI] XI_XI_commutingHermitian XI_XI_minusI_excluded

/-- The **rank** of the generated group: the redundant list `[X ⊗ I, X ⊗ I]` has rank `1`. -/
theorem rank_redundant : generatedGroupRank [gXI, gXI] = 1 := by
  decide

/-- The **rank** of the generated group: the independent list `[X ⊗ I, I ⊗ Z]` has rank `2`. -/
theorem rank_independent : generatedGroupRank [gXI, gIZ] = 2 := by
  decide

/-- A two-qubit tableau with **both** rows `X ⊗ I` (the **redundant generators** case). -/
def tXI_XI : Tableau 2 2 := fun _ => encode gXI

/-- Row `0` of `tXI_XI` decodes to `X ⊗ I`. -/
theorem tXI_XI_decode_zero : (tXI_XI (0 : Fin 2)).decode = gXI := by
  simp [tXI_XI, decode_encode]

/-- Row `1` of `tXI_XI` decodes to `X ⊗ I`. -/
theorem tXI_XI_decode_one : (tXI_XI (1 : Fin 2)).decode = gXI := by
  simp [tXI_XI, decode_encode]

/-- `tXI_XI` is a consistent tableau (each row Hermitian, pairwise commuting). -/
theorem tXI_XI_consistent : ConsistentTableau tXI_XI := by
  constructor
  · intro a
    rcases fin2_cases a with rfl | rfl
    · rw [tXI_XI_decode_zero]
      exact Or.inl rfl
    · rw [tXI_XI_decode_one]
      exact Or.inl rfl
  · intro a b
    have ha : (tXI_XI a).decode = gXI := by
      rcases fin2_cases a with rfl | rfl
      · exact tXI_XI_decode_zero
      · exact tXI_XI_decode_one
    have hb : (tXI_XI b).decode = gXI := by
      rcases fin2_cases b with rfl | rfl
      · exact tXI_XI_decode_zero
      · exact tXI_XI_decode_one
    calc op (tXI_XI a).decode * op (tXI_XI b).decode
        = op gXI * op gXI := by rw [ha, hb]
      _ = op gXI * op gXI := rfl

/-- The generator list of `tXI_XI` is exactly `[X ⊗ I, X ⊗ I]` (**redundant**). -/
theorem tXI_XI_generators : tableauGenerators tXI_XI = [gXI, gXI] := by
  have hfr : List.finRange 2 = [⟨0, by decide⟩, ⟨1, by decide⟩] := by
    simp [List.finRange]
  rw [tableauGenerators, hfr]
  simp [tXI_XI, decode_encode]

/-- Elimination **preserves the code space** (the redundant-tableau case). -/
theorem eliminate_preserves_code_space :
    codeSpace tXI_XI
      = (projectorAux (eliminateGenerators (tableauGenerators tXI_XI))).toLin'.range :=
  codeSpace_eq_range_eliminateGenerators tXI_XI tXI_XI_consistent

/-- With redundant generators the code-space dimension is computed from the **rank** (not the
    number of generators) — rank `1` gives dimension `2^(2-1) = 2`, not the `2^(2-2) = 1`
    obtained by counting generators. -/
theorem code_space_dim_redundant : Module.finrank ℂ (codeSpace tXI_XI) = 2 := by
  have hminus : minusI 2 ∉ generatedSubgroup (tableauGenerators tXI_XI) := by
    intro hcon
    rw [tXI_XI_generators] at hcon
    have hgen : generatedSubgroup [gXI, gXI] = generatedSubgroup [gXI] :=
      generatedSubgroup_cons_of_mem XI_XI_commutingHermitian (self_mem_cons gXI [])
    rw [hgen] at hcon
    exact (not_contains_minusI_of_independent [gXI] XI_independent) hcon
  have h := finrank_codeSpace_eq_pow_sub_rank tXI_XI tXI_XI_consistent hminus
  rw [tXI_XI_generators, show generatedGroupRank [gXI, gXI] = 1 by decide] at h
  norm_num at h
  exact h

/-- The **rank** of the generated group is at most the number of qubits `n` (the
redundant-tableau case). -/
theorem rank_le_n : generatedGroupRank (tableauGenerators tXI_XI) ≤ 2 := by
  rw [tXI_XI_generators]
  exact generatedGroupRank_le_n [gXI, gXI] XI_XI_commutingHermitian XI_XI_minusI_excluded

-- The generated group has exactly `2^rank` elements (redundant case: the group generated by
-- two **identical** generators has only `2` elements, not the `4` obtained by counting
-- generators).
theorem group_card_redundant :
    Finset.card ((Finset.univ : Finset (Fin 2 → Bool)).image
      (fun m => maskProduct [gXI, gXI] (List.ofFn m)))
      = 2 ^ generatedGroupRank [gXI, gXI] :=
  card_generatedSubgroup_eq_pow_rank [gXI, gXI] XI_XI_commutingHermitian XI_XI_minusI_excluded

/-- With redundant generators the cardinality of the generated group is `2` (rank `1`), not
the `4` obtained by counting generators. -/
theorem group_card_redundant_eq_two :
    Finset.card ((Finset.univ : Finset (Fin 2 → Bool)).image
      (fun m => maskProduct [gXI, gXI] (List.ofFn m))) = 2 := by
  have h := card_generatedSubgroup_eq_pow_rank [gXI, gXI] XI_XI_commutingHermitian
    XI_XI_minusI_excluded
  rw [show generatedGroupRank [gXI, gXI] = 1 by decide] at h
  norm_num at h
  exact h

/-- For the independent generators `[X ⊗ I, I ⊗ Z]` the cardinality of the generated group
is `4` (rank `2`). -/
theorem group_card_independent_eq_four :
    Finset.card ((Finset.univ : Finset (Fin 2 → Bool)).image
      (fun m => maskProduct [gXI, gIZ] (List.ofFn m))) = 4 := by
  have hminus : minusI 2 ∉ generatedSubgroup [gXI, gIZ] :=
    not_contains_minusI_of_independent [gXI, gIZ] XI_IZ_independent
  have h := card_generatedSubgroup_eq_pow_rank [gXI, gIZ] XI_IZ_commutingHermitian hminus
  rw [show generatedGroupRank [gXI, gIZ] = 2 by decide] at h
  norm_num at h
  exact h

/-- The rank of the independent list `[X ⊗ I, I ⊗ Z]` also satisfies `≤ n`. -/
theorem rank_le_n_independent : generatedGroupRank [gXI, gIZ] ≤ 2 := by
  have hminus : minusI 2 ∉ generatedSubgroup [gXI, gIZ] :=
    not_contains_minusI_of_independent [gXI, gIZ] XI_IZ_independent
  exact generatedGroupRank_le_n [gXI, gIZ] XI_IZ_commutingHermitian hminus


/-! ## The tableau update rule for multi-row anticommuting measurements (strict consumers)

This section consumes the **measurement update rule** (`measuredRow` / `measuredTableau`)
with its correctness theorems and checks the **row-by-row** actual results:

* `tZI_IZ_consistent`: the two rows `Z ⊗ I`, `I ⊗ Z` form a consistent tableau;
* `update_rows_both_anticommute`: after measuring `X ⊗ X` (anticommuting with **both**
  rows) the measured row is replaced by `X ⊗ X`, and the other row is multiplied by the
  reference row `Z ⊗ I`, giving `Z ⊗ Z`;
* `update_rows_one_anticommute`: after measuring `X ⊗ I` (anticommuting with only **one**
  row) the measured row is replaced by `X ⊗ I`, and the other row **stays unchanged**;
* `update_commuting_case`: when the measured Pauli commutes with all rows, only the
  measured row is replaced;
* `update_consistent`: the updated tableau is still a consistent tableau;
* `update_branch_equiprobable`: the two branches each carry half the Born mass (a random
  branch);
* `update_branch_state_in_codeSpace`: the branch state lies in the updated code space;
* `update_codeSpace_subset_branch`: the updated code space is contained in the measured
  branch;
* `record_signs_differ`: the **classical record** (`b = true` / `b = false`) gives
  different measured rows (different phase corrections). -/

/-- A two-qubit tableau: row `0` is `Z ⊗ I`, row `1` is `I ⊗ Z`. -/
def tZI_IZ : Tableau 2 2 := fun a => if a = 0 then encode gZI else encode gIZ

/-- Row `0` of `tZI_IZ` decodes to `Z ⊗ I`. -/
theorem tZI_IZ_decode_zero : (tZI_IZ (0 : Fin 2)).decode = gZI := by
  simp [tZI_IZ, decode_encode]

/-- Row `1` of `tZI_IZ` decodes to `I ⊗ Z`. -/
theorem tZI_IZ_decode_one : (tZI_IZ (1 : Fin 2)).decode = gIZ := by
  simp [tZI_IZ, decode_encode]

/-- Any row of `tZI_IZ`: decodes to `Z ⊗ I` when `val = 0`, otherwise to `I ⊗ Z`. -/
theorem tZI_IZ_decode_val (a : Fin 2) :
    (tZI_IZ a).decode = if a.val = 0 then gZI else gIZ := by
  rcases a with ⟨i, hi⟩
  have hi0 : i = 0 ∨ i = 1 := by omega
  rcases hi0 with h | h
  · subst h
    simp [tZI_IZ, decode_encode]
  · subst h
    simp [tZI_IZ, decode_encode]

/-- `Z ⊗ I` commutes with itself (zero symplectic form). -/
theorem gZI_commutes_gZI : pauliCommute gZI gZI := by
  unfold pauliCommute
  decide

/-- `Z ⊗ I` commutes with `I ⊗ Z` (zero symplectic form). -/
theorem gZI_commutes_gIZ : pauliCommute gZI gIZ := by
  unfold pauliCommute
  decide

/-- `I ⊗ Z` commutes with `Z ⊗ I` (zero symplectic form). -/
theorem gIZ_commutes_gZI : pauliCommute gIZ gZI := by
  unfold pauliCommute
  decide

/-- `I ⊗ Z` commutes with itself (zero symplectic form). -/
theorem gIZ_commutes_gIZ : pauliCommute gIZ gIZ := by
  unfold pauliCommute
  decide

/-- `tZI_IZ` is a consistent tableau. -/
theorem tZI_IZ_consistent : ConsistentTableau tZI_IZ := by
  constructor
  · intro a
    rw [tZI_IZ_decode_val]
    split <;> exact Or.inl rfl
  · intro a b
    rw [tZI_IZ_decode_val, tZI_IZ_decode_val]
    split
    · split
      · exact (op_commute_iff gZI gZI).mpr gZI_commutes_gZI
      · exact (op_commute_iff gZI gIZ).mpr gZI_commutes_gIZ
    · split
      · exact (op_commute_iff gIZ gZI).mpr gIZ_commutes_gZI
      · exact (op_commute_iff gIZ gIZ).mpr gIZ_commutes_gIZ

/-- `Z ⊗ I` anticommutes with `X ⊗ X` (symplectic form `1`). -/
theorem tZI_IZ_row0_anticommutes_gXX : pauliAnticommutes gZI gXX := by
  unfold pauliAnticommutes symplecticVec
  decide

/-- `I ⊗ Z` anticommutes with `X ⊗ X` (symplectic form `1`). -/
theorem tZI_IZ_row1_anticommutes_gXX : pauliAnticommutes gIZ gXX := by
  unfold pauliAnticommutes symplecticVec
  decide

/-- `I ⊗ Z` does not commute with `X ⊗ X`. -/
theorem tZI_IZ_row1_not_commute_gXX : ¬ pauliCommute gIZ gXX :=
  (pauliAnticommutes_iff gIZ gXX).mp tZI_IZ_row1_anticommutes_gXX

/-- `I ⊗ Z` commutes with `X ⊗ I` (zero symplectic form). -/
theorem tZI_IZ_row1_commutes_gXI : pauliCommute gIZ gXI := by
  unfold pauliCommute
  decide

/-- `Z ⊗ Z` commutes with `Z ⊗ I`. -/
theorem gZZ_commutes_gZI : pauliCommute gZZ gZI := by
  unfold pauliCommute
  decide

/-- `Z ⊗ Z` commutes with `I ⊗ Z`. -/
theorem gZZ_commutes_gIZ : pauliCommute gZZ gIZ := by
  unfold pauliCommute
  decide

/-- `Z ⊗ Z` commutes with `X ⊗ X` (the two anticommutations cancel). -/
theorem gZZ_commutes_gXX : pauliCommute gZZ gXX := by
  unfold pauliCommute
  decide

/-- After measuring `X ⊗ X` (anticommuting with **both** rows), the update rule replaces the
    measured row with `X ⊗ X` and multiplies the other row by the reference row `Z ⊗ I`,
    giving exactly `Z ⊗ Z`. -/
theorem update_rows_both_anticommute :
    (measuredTableau tZI_IZ (0 : Fin 2) gXX true (0 : Fin 2)).decode = gXX ∧
      (measuredTableau tZI_IZ (0 : Fin 2) gXX true (1 : Fin 2)).decode = gZZ := by
  constructor
  · rw [decode_measuredTableau_of_eq (i := (0 : Fin 2)) tZI_IZ (0 : Fin 2) gXX true rfl]
    simp [signedMeasuredPauli]
  · rw [decode_measuredTableau_of_anticommute (i := (1 : Fin 2)) tZI_IZ (0 : Fin 2) gXX true
      (by decide) tZI_IZ_row1_not_commute_gXX]
    apply pauli_ext
    · funext i
      rcases i with ⟨k, hk⟩
      have hk0 : k = 0 ∨ k = 1 := by omega
      rcases hk0 with h | h
      · subst h
        rfl
      · subst h
        rfl
    · show (0 : ZMod 4) + 0 + (∑ i : Fin 2, pauliMulPhase (gIZ.word i) (gZI.word i)) = 0
      have hsum : (∑ i : Fin 2, pauliMulPhase (gIZ.word i) (gZI.word i)) = 0 := by
        rw [Fin.sum_univ_two]
        simp [gIZ, gZI, wordIZ, wordZI, pauliMulPhase]
      rw [hsum]
      decide

/-- After measuring `X ⊗ I` (anticommuting with only **one** row and commuting with the
    other), the measured row is replaced by `X ⊗ I` and the other row **stays unchanged**. -/
theorem update_rows_one_anticommute :
    (measuredTableau tZI_IZ (0 : Fin 2) gXI true (0 : Fin 2)).decode = gXI ∧
      (measuredTableau tZI_IZ (0 : Fin 2) gXI true (1 : Fin 2)).decode = gIZ := by
  constructor
  · rw [decode_measuredTableau_of_eq (i := (0 : Fin 2)) tZI_IZ (0 : Fin 2) gXI true rfl]
    simp [signedMeasuredPauli]
  · rw [decode_measuredTableau_of_commute (i := (1 : Fin 2)) tZI_IZ (0 : Fin 2) gXI true
      (by decide) tZI_IZ_row1_commutes_gXI]
    exact tZI_IZ_decode_one

/-- When the measured Pauli `Z ⊗ Z` commutes with **all** rows, the update rule replaces only
    the measured row and the other row stays unchanged. -/
theorem update_commuting_case :
    (measuredTableau tZI_IZ (0 : Fin 2) gZZ true (0 : Fin 2)).decode
        = signedMeasuredPauli gZZ true ∧
      (measuredTableau tZI_IZ (0 : Fin 2) gZZ true (1 : Fin 2)).decode = gIZ := by
  constructor
  · rw [decode_measuredTableau_of_eq (i := (0 : Fin 2)) tZI_IZ (0 : Fin 2) gZZ true rfl]
  · rw [decode_measuredTableau_of_commute (i := (1 : Fin 2)) tZI_IZ (0 : Fin 2) gZZ true
      (by decide) gZZ_commutes_gIZ]
    exact tZI_IZ_decode_one

/-- The updated tableau is still a consistent tableau. -/
theorem update_consistent :
    ConsistentTableau (measuredTableau tZI_IZ (0 : Fin 2) gXX true) :=
  consistent_measuredTableau tZI_IZ tZI_IZ_consistent (0 : Fin 2) gXX (Or.inl rfl)
    tZI_IZ_row0_anticommutes_gXX true

/-- A measurement anticommuting with **both** rows gives two branches of **equal mass** (a
random branch). -/
theorem update_branch_equiprobable (ψ : QState (Reg 2)) (hψ : ψ ∈ codeSpace tZI_IZ) :
    Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement.ProjectiveBranchMass (pauliBranchProjector gXX true) true ψ = MeasureProb ψ Finset.univ / 2 ∧
      Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement.ProjectiveBranchMass (pauliBranchProjector gXX true) false ψ = MeasureProb ψ Finset.univ / 2 :=
  pauliBranch_equiprobable_of_anticommute_some tZI_IZ ψ hψ gXX (Or.inl rfl) ⟨0, by
    rw [tZI_IZ_decode_zero]
    have hsym := op_mul_comm_symplectic gZI gXX
    have hform : symplecticForm (symplecticX gZI.word, symplecticZ gZI.word)
        (symplecticX gXX.word, symplecticZ gXX.word) = 1 := by decide
    rw [hform] at hsym
    have hval : (1 : ZMod 2).val = 1 := by decide
    have hpow : ((-1 : ℂ) ^ (1 : ZMod 2).val) = (-1 : ℂ) := by rw [hval, pow_one]
    rw [hpow, neg_smul_one] at hsym
    exact hsym⟩

/-- The branch state lies in the **updated** code space. -/
theorem update_branch_state_in_codeSpace (ψ : QState (Reg 2)) (hψ : ψ ∈ codeSpace tZI_IZ) :
    pauliBranchProjector gXX true *ᵥ ψ
      ∈ codeSpace (measuredTableau tZI_IZ (0 : Fin 2) gXX true) :=
  mem_codeSpace_measuredTableau tZI_IZ tZI_IZ_consistent (0 : Fin 2) gXX (Or.inl rfl)
    tZI_IZ_row0_anticommutes_gXX true ψ hψ

/-- The updated code space is **contained in** the measured branch (the `+1` eigenspace of
`X ⊗ X`). -/
theorem update_codeSpace_subset_branch (ψ : QState (Reg 2))
    (hψ : ψ ∈ codeSpace (measuredTableau tZI_IZ (0 : Fin 2) gXX true)) :
    op gXX *ᵥ ψ = ψ :=
  codeSpace_measuredTableau_subset_branch tZI_IZ (0 : Fin 2) gXX true ψ hψ

/-- The **classical record** determines the phase correction of the measured row: the two
records give different rows. -/
theorem record_signs_differ : signedMeasuredPauli gXX true ≠ signedMeasuredPauli gXX false := by
  intro h
  have hphase := congrArg PauliElem.phase h
  have hsum : (∑ i : Fin 2, pauliMulPhase (gXX.word i) Pauli1.I) = 0 := by
    rw [Fin.sum_univ_two]
    simp [gXX, wordXX, pauliMulPhase]
  have hL : (signedMeasuredPauli gXX true).phase = 0 := by
    show (0 : ZMod 4) = 0
    rfl
  have hR : (signedMeasuredPauli gXX false).phase = 2 := by
    show (0 : ZMod 4) + 2 + (∑ i : Fin 2, pauliMulPhase (gXX.word i) Pauli1.I) = 2
    rw [hsum]
    decide
  rw [hL, hR] at hphase
  exact absurd hphase (by decide)


/-! ## Pauli mixing (strict consumers)

This section consumes the **Pauli mixing** results (the element-level orbit
`cliffordOrbit_eq`, the equal probabilities `pauliMixing_equal`, and the sign-flip circuit
`signFlipCircuit`):

* `hermitianWeight_invariant`: a Clifford-**invariant** weight (`1` for Hermitian, `0` for
  anti-Hermitian);
* `pauliMixing_n2`: **equal probabilities** — the two nontrivial Hermitian observables on
  `n = 2` (`X ⊗ I` and the **nonlocal** `X ⊗ Z`) take the same value under the
  Clifford-invariant weight;
* `orbit_n1_covers`: on `n = 1` the Clifford orbit of `Z` covers **all** nontrivial
  Hermitian Paulis (the **single-qubit** boundary);
* `signflip_z` / `signflip_xz`: **concrete sign-flip circuits** (`Z` on `n = 1` and the
  nonlocal `X ⊗ Z` on `n = 2`). -/

/-- The two-qubit Pauli word `X ⊗ Z` (a **nonlocal** observable). -/
def wordXZ : PauliWord 2 := fun i => if i = 0 then .X else .Z

/-- The Pauli element of `X ⊗ Z` (phase `0`). -/
def gXZ : PauliElem 2 := ⟨wordXZ, 0⟩

/-- A Clifford-invariant weight: `1` for Hermitian Paulis, `0` for anti-Hermitian ones. -/
noncomputable def hermitianWeight {n : ℕ} (p : PauliElem n) : ℝ := if IsHermitianPauli p then 1 else 0

/-- This weight is Clifford-invariant. -/
theorem hermitianWeight_invariant {n : ℕ} (g : CliffordGate n) (p : PauliElem n) :
    hermitianWeight (cliffordAction g p) = hermitianWeight p := by
  unfold hermitianWeight
  by_cases h : IsHermitianPauli p
  · have h2 : IsHermitianPauli (cliffordAction g p) := (cliffordAction_hermitian_iff g p).mpr h
    rw [ite_eq_left h, ite_eq_left h2]
  · have h2 : ¬ IsHermitianPauli (cliffordAction g p) :=
      fun hh => h ((cliffordAction_hermitian_iff g p).mp hh)
    rw [ite_eq_right h, ite_eq_right h2]

/-- **Pauli mixing (equal probabilities)**: the two nontrivial Hermitian observables on
    `n = 2` (`X ⊗ I` and the **nonlocal** `X ⊗ Z`) take the same value under the
    Clifford-invariant weight. -/
theorem pauliMixing_n2 : hermitianWeight gXI = hermitianWeight gXZ := by
  apply pauliMixing_equal (w := hermitianWeight) hermitianWeight_invariant
  · exact Or.inl rfl
  · intro hEq
    exact absurd (congrArg (fun w => w 0) hEq) (by decide)
  · exact Or.inl rfl
  · intro hEq
    exact absurd (congrArg (fun w => w 0) hEq) (by decide)

/-- On `n = 1` the Clifford orbit of `Z` covers **all** nontrivial Hermitian Paulis. -/
theorem orbit_n1_covers : ∀ (p : PauliElem 1), IsHermitianPauli p → p.word ≠ trivialWord →
    ∃ (c : CliffordCircuit 1), cliffordActionCircuit c gZ = p := by
  intro p hp hwp
  apply cliffordOrbit_eq gZ (Or.inl rfl) ?_ p hp hwp
  intro hEq
  exact absurd (congrArg (fun w => w 0) hEq) (by decide)

/-- A **concrete sign-flip circuit** on `n = 1`: `H`, `S`, `S`, `H` turns `Z` into `-Z`. -/
theorem signflip_z :
    cliffordActionCircuit [.H 0, .S 0, .S 0, .H 0] gZ = negPauliElem gZ := by
  have hcirc : (signFlipCircuit 0 (gZ.word 0) : CliffordCircuit 1) = [.H 0, .S 0, .S 0, .H 0] := by
    simp [signFlipCircuit, gZ, wordZ1]
  rw [← hcirc]
  apply pauli_ext
  · exact signFlipCircuit_word 0 gZ
  · exact signFlipCircuit_phase_at 0 gZ (gZ.word 0) rfl (by decide)

/-- A concrete sign-flip circuit for the **nonlocal** observable `X ⊗ Z`: two `S` gates flip
its sign. -/
theorem signflip_xz : cliffordActionCircuit [.S 0, .S 0] gXZ = negPauliElem gXZ := by
  have hcirc : (signFlipCircuit 0 (gXZ.word 0) : CliffordCircuit 2) = [.S 0, .S 0] := by
    simp [signFlipCircuit, gXZ, wordXZ]
  rw [← hcirc]
  apply pauli_ext
  · exact signFlipCircuit_word 0 gXZ
  · exact signFlipCircuit_phase_at 0 gXZ (gXZ.word 0) rfl (by decide)

/-! ## The exact probability constants of Pauli mixing (continued)

* `sector_size_n1`: on **one qubit** there are exactly `6` nontrivial Hermitian Paulis
  (`2(4^1-1)`);
* `sector_size_n2`: on two qubits there are exactly `30` (`2(4^2-1)`), including
  **nonlocal** observables. -/

/-- On one qubit there are exactly `6` nontrivial Hermitian Paulis. -/
theorem sector_size_n1 :
    Fintype.card {p : PauliElem 1 // IsHermitianPauli p ∧ p.word ≠ trivialWord} = 6 := by
  rw [card_nontrivialHermitianPauli]
  norm_num [Nat.pow_succ]

/-- On two qubits there are exactly `30` nontrivial Hermitian Paulis. -/
theorem sector_size_n2 :
    Fintype.card {p : PauliElem 2 // IsHermitianPauli p ∧ p.word ≠ trivialWord} = 30 := by
  rw [card_nontrivialHermitianPauli]
  norm_num [Nat.pow_succ]


/-! ## Independence of the updated generators and the new code-space dimension (continued)

This section consumes the updated-generator independence and new-code-space dimension
theorems (`measuredTableau_gens_linearIndependent` /
`finrank_codeSpace_measuredTableau`) together with the two record-feedback facts
(`measuredTableau_flip_off` / `measuredTableau_flip_measured`), checked on the nontrivial
instance where **both rows need updating** (measuring `X ⊗ X`, which anticommutes with both
rows `Z ⊗ I` and `I ⊗ Z`):

* `tZI_IZ_generators_independent`: the generators of the original tableau `tZI_IZ` satisfy
  word-level independence;
* `measured_generators_symplectic_independent`: after the measurement, the generators of
  the new tableau are still linearly independent over the GF(2) symplectic space;
* `measured_generators_independent`: the new generators still satisfy word-level
  independence;
* `measured_codeSpace_dim`: the new code-space dimension is still `2^(2-2) = 1` (the
  measurement does not change the dimension);
* `record_feedback_other_row_unchanged`: **record feedback** changes only the measured
  row, leaving the other row unchanged;
* `record_feedback_measured_row_sign`: the difference between the two outcomes is exactly
  the overall sign of the measured row. -/

/-- The generator list of `tZI_IZ` is exactly `[Z ⊗ I, I ⊗ Z]`. -/
theorem tZI_IZ_generators_eq : tableauGenerators tZI_IZ = [gZI, gIZ] := by
  decide

/-- The generators of `tZI_IZ` satisfy **word-level independence**. -/
theorem tZI_IZ_generators_independent : IndependentGenerators (tableauGenerators tZI_IZ) := by
  rw [tZI_IZ_generators_eq]
  intro mk hmk hne
  have hlen : mk.length = 2 := by simpa using hmk
  cases mk with
  | nil => simp at hlen
  | cons a rest =>
    cases rest with
    | nil => simp at hlen
    | cons b rest2 =>
      cases rest2 with
      | cons c rest3 => simp at hlen
      | nil =>
        cases a with
        | false =>
          cases b with
          | false => simp at hne
          | true =>
            simpa using (show maskWordProduct [gZI, gIZ] ([false, true] : Mask) ≠ trivialWord by decide)
        | true =>
          cases b with
          | false =>
            simpa using (show maskWordProduct [gZI, gIZ] ([true, false] : Mask) ≠ trivialWord by decide)
          | true =>
            simpa using (show maskWordProduct [gZI, gIZ] ([true, true] : Mask) ≠ trivialWord by decide)

/-- After measuring `X ⊗ X` (anticommuting with **both** rows), the generators of the new
    tableau are still linearly independent over the GF(2) symplectic space. -/
theorem measured_generators_symplectic_independent :
    LinearIndependent (ZMod 2)
      (symplecticVecOfFn (tableauGenerators (measuredTableau tZI_IZ (0 : Fin 2) gXX true))) := by
  have hanti : pauliAnticommutes (tZI_IZ (0 : Fin 2)).decode gXX := by
    rw [tZI_IZ_decode_zero]
    exact tZI_IZ_row0_anticommutes_gXX
  exact measuredTableau_gens_linearIndependent tZI_IZ tZI_IZ_consistent (0 : Fin 2) gXX
    hanti true tZI_IZ_generators_independent

/-- After the measurement the generators of the new tableau still satisfy **word-level
independence**. -/
theorem measured_generators_independent :
    IndependentGenerators (tableauGenerators (measuredTableau tZI_IZ (0 : Fin 2) gXX true)) :=
  IndependentGenerators_of_linearIndependent _ measured_generators_symplectic_independent

/-- After measuring `X ⊗ X`, the **new code-space dimension is still `2^(2-2) = 1`**.

The measurement neither increases nor decreases the rank of the stabilizer generators, so the
code-space dimension is the same before and after. -/
theorem measured_codeSpace_dim :
    Module.finrank ℂ (codeSpace (measuredTableau tZI_IZ (0 : Fin 2) gXX true)) = 2 ^ (2 - 2) := by
  have hp : IsHermitianPauli gXX := by decide
  have hanti : pauliAnticommutes (tZI_IZ (0 : Fin 2)).decode gXX := by
    rw [tZI_IZ_decode_zero]
    exact tZI_IZ_row0_anticommutes_gXX
  have hdim := finrank_codeSpace_measuredTableau tZI_IZ tZI_IZ_consistent (0 : Fin 2) gXX hp
    hanti true tZI_IZ_generators_independent (by decide)
  simpa using hdim

/-- **Record feedback** changes only the measured row — the other row is independent of the
outcome. -/
theorem record_feedback_other_row_unchanged :
    (measuredTableau tZI_IZ (0 : Fin 2) gXX (otherOutcome true) (1 : Fin 2)).decode
      = (measuredTableau tZI_IZ (0 : Fin 2) gXX true (1 : Fin 2)).decode := by
  exact measuredTableau_flip_off tZI_IZ (0 : Fin 2) gXX true (by decide)

/-- The difference between the two mutually exclusive outcomes is exactly the **overall
sign** of the measured row. -/
theorem record_feedback_measured_row_sign :
    (measuredTableau tZI_IZ (0 : Fin 2) gXX (otherOutcome true) (0 : Fin 2)).decode
      = negPauliElem (measuredTableau tZI_IZ (0 : Fin 2) gXX true (0 : Fin 2)).decode := by
  exact measuredTableau_flip_measured tZI_IZ (0 : Fin 2) gXX true


/-! ## The probability measure of Pauli mixing and the second/third moments (continued)

This section is a strict consumer of the corresponding results, consuming them directly:

* `card_pauliSector_1` / `pauliMixingMeasure_sum_one_1` /
  `pauliMixingProb_sum_one_1`: the uniform measure is a **genuine probability measure**
  (nonnegative, total mass `1`);
* `pauliMixingMeasure_const_1`: **equal probabilities** on the sector;
* `cliffordActionCircuit_mem_sector_1` / `pauliMixingProb_clifford_invariant_1`:
  the **sector is stable under the global Clifford group** and the measure is
  **Clifford-invariant**;
* `sum_op_sector_eq_zero_1` / `pauliSectorUniformAverage_eq_zero_1`:
  the sum of operators over the sector and the uniform operator average **vanish** (the sign
  pairing `q ↦ -q`);
* `pauliThirdMoment_closed_1` / `pauliThirdMoment_open_1` /
  `pauliSecondMoment_closed_1` / `pauliSecondMoment_open_1`:
  the **explicit coefficients** of the second/third moments — the product's operator on
  trivial-word product configurations, and zero otherwise;
* `pauliThirdMoment_n2_closed` / `pauliThirdMoment_n2_open`:
  the same statements for **nonlocal** Pauli configurations on `n = 2`. -/

/-- The single-qubit identity Pauli element. -/
def gI1 : PauliElem 1 := ⟨fun _ => .I, 0⟩

/-- The two-qubit identity Pauli element. -/
def gI2 : PauliElem 2 := ⟨fun _ => .I, 0⟩

/-- The **cardinality of the sector** on one qubit is exactly `2(4^1 - 1) = 6` (namely `±X`,
`±Y`, `±Z`). -/
theorem card_pauliSector_1 : Fintype.card (PauliSector 1) = 6 := by
  rw [card_pauliSector]
  norm_num [show (4 : ℕ) ^ 1 = 4 by norm_num]

/-- On one qubit the **total mass of the uniform measure is exactly `1`** (a genuine
probability measure). -/
theorem pauliMixingMeasure_sum_one_1 :
    (∑ q : PauliSector 1, pauliMixingMeasure 1 q) = 1 := by
  exact pauliMixingMeasure_sum_one 1 (by decide)

/-- On one qubit the **total mass of the lifted measure is exactly `1`**. -/
theorem pauliMixingProb_sum_one_1 :
    (∑ p : PauliElem 1, pauliMixingProb 1 p) = 1 := by
  exact pauliMixingProb_sum_one 1 (by decide)

/-- On one qubit the uniform measure is **nonnegative**. -/
theorem pauliMixingMeasure_nonneg_1 :
    0 ≤ pauliMixingMeasure 1 ⟨gX, ⟨by decide, by decide⟩⟩ := by
  exact pauliMixingMeasure_nonneg 1 _

/-- On one qubit the uniform measure is **constant on the sector** (equal probabilities). -/
theorem pauliMixingMeasure_const_1 :
    pauliMixingMeasure 1 ⟨gX, ⟨by decide, by decide⟩⟩
      = pauliMixingMeasure 1 ⟨gZ, ⟨by decide, by decide⟩⟩ :=
  pauliMixingMeasure_const 1 _ _

/-- The sector is stable under the **single-qubit `H` gate** (a concrete instance). -/
theorem cliffordActionCircuit_mem_sector_1 :
    IsHermitianPauli (cliffordActionCircuit [.H (0 : Fin 1)] gX) ∧
      (cliffordActionCircuit [.H (0 : Fin 1)] gX).word ≠ trivialWord := by
  exact cliffordActionCircuit_mem_sector [.H (0 : Fin 1)] (by simp [legalGate])
    ⟨gX, ⟨by decide, by decide⟩⟩

/-- The probability measure is invariant under the **single-qubit `H` gate** (Clifford
invariance). -/
theorem pauliMixingProb_clifford_invariant_1 :
    pauliMixingProb 1 (cliffordActionCircuit [.H (0 : Fin 1)] gX) = pauliMixingProb 1 gX := by
  exact pauliMixingProb_clifford_invariant [.H (0 : Fin 1)] (by simp [legalGate]) gX

/-- The sum of Pauli operators over the sector is `0` (a concrete single-qubit instance). -/
theorem sum_op_sector_eq_zero_1 : (∑ q : PauliSector 1, op q.1) = 0 :=
  sum_op_sector_eq_zero 1

/-- The **uniform operator average** over the sector is `0` (a concrete single-qubit
instance). -/
theorem pauliSectorUniformAverage_eq_zero_1 : pauliSectorUniformAverage 1 = 0 :=
  pauliSectorUniformAverage_eq_zero 1

/-- The third moment returns the product's operator on the **trivial-word product
configuration** (`X · X · I = I`). -/
theorem pauliThirdMoment_closed_1 : pauliThirdMoment gX gX gI1 = op gI1 := by
  have hself : gX * gX = gI1 := by
    show gX.mul gX = gI1
    rw [pauliElem_mul_self]
    rfl
  have hI1 : gI1 * gI1 = gI1 := by
    show gI1.mul gI1 = gI1
    rw [pauliElem_mul_self]
    rfl
  have hprod : gX * gX * gI1 = gI1 := by
    rw [hself, hI1]
  have h : (gX * gX * gI1).word = trivialWord := by
    rw [hprod]
    rfl
  rw [pauliThirdMoment_of_closed h, hprod]

/-- The third moment vanishes on the **nontrivial configuration** (`X · I · I = X`). -/
theorem pauliThirdMoment_open_1 : pauliThirdMoment gX gI1 gI1 = 0 := by
  have h : (gX * gI1 * gI1).word ≠ trivialWord := by
    decide
  rw [pauliThirdMoment_of_open h]

/-- The third moment is **nonzero if and only if** the configuration is trivial (a concrete
single-qubit instance). -/
theorem pauliThirdMoment_ne_zero_iff_1 :
    pauliThirdMoment gX gI1 gI1 ≠ 0 ↔ (gX * gI1 * gI1).word = trivialWord := by
  exact pauliThirdMoment_ne_zero_iff gX gI1 gI1

/-- The second moment returns the product's operator on the **trivial-word product
configuration**. -/
theorem pauliSecondMoment_closed_1 : pauliSecondMoment gX gX = op gI1 := by
  have hself : gX * gX = gI1 := by
    show gX.mul gX = gI1
    rw [pauliElem_mul_self]
    rfl
  have h : (gX * gX).word = trivialWord := by
    rw [hself]
    rfl
  rw [pauliSecondMoment_of_closed h, hself]

/-- The second moment vanishes on the **nontrivial configuration**. -/
theorem pauliSecondMoment_open_1 : pauliSecondMoment gX gI1 = 0 := by
  have h : (gX * gI1).word ≠ trivialWord := by
    decide
  rw [pauliSecondMoment_of_open h]

/-- For **nonlocal** Pauli configurations on `n = 2`, the third moment returns the product's
    operator on the trivial-word product configuration (`X ⊗ X · X ⊗ X · I = I`). -/
theorem pauliThirdMoment_n2_closed : pauliThirdMoment gXI gXI gI2 = op gI2 := by
  have hself : gXI * gXI = gI2 := by
    show gXI.mul gXI = gI2
    rw [pauliElem_mul_self]
    rfl
  have hI2 : gI2 * gI2 = gI2 := by
    show gI2.mul gI2 = gI2
    rw [pauliElem_mul_self]
    rfl
  have hprod : gXI * gXI * gI2 = gI2 := by
    rw [hself, hI2]
  have h : (gXI * gXI * gI2).word = trivialWord := by
    rw [hprod]
    rfl
  rw [pauliThirdMoment_of_closed h, hprod]

/-- For **nonlocal** Pauli configurations on `n = 2`, the third moment vanishes on the
    nontrivial configuration (the word product `X ⊗ X · I ⊗ Z · I` is nontrivial). -/
theorem pauliThirdMoment_n2_open : pauliThirdMoment gXI gIZ gI2 = 0 := by
  have h : (gXI * gIZ * gI2).word ≠ trivialWord := by
    decide
  rw [pauliThirdMoment_of_open h]

/-! ## The paid fair-bit machine and the tape-driven tableau simulator (continued)

This section is the strict consumer of the corresponding simulator statements:

* `fairTape_card` / `fairTapeLaw_sum_one`: the **tape count** and **normalization** of
  the paid fair-bit tapes;
* `fairTapeLaw_prob_eq_product_regression`: the **product structure** of the tape distribution (what
  "paid" means);
* `tapeBit_is_fairBit_true` / `tapeBit_is_fairBit_false`:
  a one-bit tape's probabilities are exactly the **fair-bit probabilities**;
* `simulate_randomBits` / `simulate_randomBits_le`:
  the tape-driven simulation **pays only for random steps** (one random measurement plus one
  deterministic measurement together consume `1` paid bit);
* `simulate_rowUpdates`: each measurement touches `m` rows, so the total number of row
  updates is exactly `steps × m`;
* `simulate_outcomes_length` / `simulate_first_outcome_random`:
  the branch outcome of a random step **is the tape's fair bit**;
* `born_branch_equals_tape_bit`: the **Born branch probability equals the paid tape's bit
  probability**. -/

/-- A **random** measurement step (measuring `X ⊗ X`, consuming one paid fair bit). -/
def randomXXStep : Clause3Step 2 2 := ⟨gXX, 0, .random⟩

/-- A **deterministic** measurement step (consuming no paid random bit). -/
def deterministicZIStep : Clause3Step 2 2 := ⟨gZI, 1, .deterministic⟩

/-- Three paid fair-bit tapes have `2^3 = 8` possible values in total. -/
theorem fairTape_card : Fintype.card (FairTape 3) = 8 := by
  rw [card_fairTape]
  norm_num [show (2 : ℕ) ^ 3 = 8 by norm_num]

/-- The distribution over two paid fair-bit tapes has **total mass exactly `1`**. -/
theorem fairTapeLaw_sum_one : (∑ ω : FairTape 2, (fairTapeLaw 2).prob ω) = 1 :=
  (fairTapeLaw 2).sum_one

/-- The **product structure** of the tape distribution (the mass of a tape is the product of
the per-bit fair-bit probabilities). -/
theorem fairTapeLaw_prob_eq_product_regression :
    (fairTapeLaw 2).prob (fun (i : Fin 2) => decide (i.val = 0))
      = ∏ i, fairBitLaw.prob ((fun (i : Fin 2) => decide (i.val = 0)) i) :=
  fairTapeLaw_prob_eq_product 2 _

/-- The probability of `true` on a one-bit tape is exactly the **fair-bit probability**. -/
theorem tapeBit_is_fairBit_true :
    (fairTapeLaw 1).prob (fun _ => true) = fairBitLaw.prob true :=
  clause3TapeBit_is_fairBit true

/-- The probability of `false` on a one-bit tape is exactly the **fair-bit probability**. -/
theorem tapeBit_is_fairBit_false :
    (fairTapeLaw 1).prob (fun _ => false) = fairBitLaw.prob false :=
  clause3TapeBit_is_fairBit false

/-- The tape-driven simulation **pays only for random steps**: one random measurement plus
one deterministic measurement together consume `1` paid bit. -/
theorem simulate_randomBits :
    (clause3Simulate tZI_IZ [randomXXStep, deterministicZIStep] (fun _ => true)).randomBits = 1 := by
  rw [clause3Simulate_randomBits_eq]
  rfl

/-- The consumed paid random bits are **at most the number of measurement steps**. -/
theorem simulate_randomBits_le :
    (clause3Simulate tZI_IZ [randomXXStep, deterministicZIStep] (fun _ => true)).randomBits
      ≤ [randomXXStep, deterministicZIStep].length := by
  exact clause3Simulate_randomBits_le [randomXXStep, deterministicZIStep] tZI_IZ (fun _ => true)

/-- Each measurement touches `m` rows, so the total number of row updates is exactly
`steps × m = 4`. -/
theorem simulate_rowUpdates :
    (clause3Simulate tZI_IZ [randomXXStep, deterministicZIStep] (fun _ => true)).rowUpdates
      = [randomXXStep, deterministicZIStep].length * 2 := by
  rw [clause3Simulate_rowUpdates]

/-- The number of branch outcomes equals the number of measurement steps exactly. -/
theorem simulate_outcomes_length :
    (clause3Simulate tZI_IZ [randomXXStep, deterministicZIStep] (fun _ => true)).outcomes.length
      = [randomXXStep, deterministicZIStep].length := by
  rw [clause3Simulate_outcomes_length]

/-- The branch outcome of a random step **is the tape's fair bit**. -/
theorem simulate_first_outcome_random :
    (clause3Simulate tZI_IZ [randomXXStep, deterministicZIStep] (fun _ => true)).outcomes.head?
      = some true := by
  have hk : randomXXStep.kind = Clause3StepKind.random := rfl
  exact clause3Simulate_first_outcome_random randomXXStep [deterministicZIStep] tZI_IZ (fun _ => true) hk

/-- The **Born branch probability equals the paid tape's bit probability** —
    the Born law and the "actually paid fair bit" say the same thing. -/
theorem born_branch_equals_tape_bit :
    ∃ (ψ : QState (Reg 2)), Normalized ψ ∧ ψ ∈ codeSpace tXI_IZ ∧
      Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement.ProjectiveBranchMass (pauliBranchProjector gZI true) true ψ
        = (fairTapeLaw 1).prob (fun _ => true) := by
  obtain ⟨ψ, hn, hψ, hp1, hp2⟩ := tXI_IZ_pauliBranchMass_fairBit_of_anticommute_some
  refine ⟨ψ, hn, hψ, ?_⟩
  rw [hp1]
  exact (clause3TapeBit_is_fairBit true).symm

/-! ## Quadratic consistency at a general `x` (continued)

This section is the strict consumer of the corresponding general-`x` statements:

* `second_difference_phiZero1`: the **second difference of the concrete stabilizer
  function is the real `±1`** (the `x = y = 0` instance, consistent with the earlier instance
  `φ(0) ∈ {±1}`);
* `second_difference_zero`: the corollary of the general statement at `x = y = 0`. -/

/-- The second difference of the concrete stabilizer function `phiZero1` is the real `±1`. -/
theorem second_difference_phiZero1 :
    phiZero1 0 * phiZero1 0 * phiZero1 0 * phiZero1 0 ∈ ({1, -1} : Set ℂ) := by
  have h0 : phiZero1 0 ≠ 0 := by
    intro hz
    exact (phiZero1_zero_iff 0).mp hz ((affZero1_eq_zero 0).2 rfl)
  exact isStabilizerFun_second_difference phiZero1 phiZero1_isStabilizerFun h0 h0 h0 h0

/-- **A corollary at a general `x`**: zeroth-order consistency — the fourth power of `φ(0)`
is the real `±1`. -/
theorem second_difference_zero :
    phiZero1 0 * phiZero1 0 * phiZero1 0 * phiZero1 0 ∈ ({1, -1} : Set ℂ) := by
  have h0 : phiZero1 0 ≠ 0 := by
    intro hz
    exact (phiZero1_zero_iff 0).mp hz ((affZero1_eq_zero 0).2 rfl)
  exact isStabilizerFun_second_difference_zero phiZero1 phiZero1_isStabilizerFun h0

end CliffordTableauConstructionRegression

end QatlibTests.CliffordTableauCoreRegression
