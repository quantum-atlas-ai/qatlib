/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Algebraic.HiddenStructure.HspRecovery.Distinguisher.HiddenSubgroupSampling
public import Qatlib.Papers.AbelianDecomp01.MainResults.Theorem7CyclicDecomposition
public import Mathlib.Data.Matrix.ColumnRowPartitioned

@[expose] public section

/-!
# Recovering the presentation in Algorithm 10

In [CheungMosca2001], Algorithm 10 ([arXiv](https://arxiv.org/abs/cs/0101004v1)),
the generator word descends to the product of residue groups once the known
exponent kills each generator. Columns spanning the kernel in the residue group
give a complete integer presentation by adjoining the modulus columns. Smith
recovery in that presentation returns cyclic generators as evaluations of the
same residue word. The kernel generators are supplied by the hidden subgroup
stage.
-/

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false

open Matrix
open scoped Classical
open Qatlib.Concepts.HspRecovery.Distinguisher
open Qatlib.Concepts.HspRecovery.CyclicRecovery
open Qatlib.Concepts.WalkFind.UniformThree
open Qatlib.Concepts.QuditTeleport.TeleportCore
open Qatlib.Foundations.InstrumentCore.Measurement
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.IntWordFraming.WordFraming

namespace Qatlib.Papers.AbelianDecomp01.MainResults

/-- Reduce the integer coefficients of a word coordinatewise modulo the known exponent. -/
def wordResidues (q k : ℕ) : (Fin k → ℤ) →+ (Fin k → ZMod q) where
  toFun x i := (x i : ZMod q)
  map_zero' := by ext i; simp
  map_add' x y := by ext i; simp

/-- Every residue word has a coordinatewise integer lift. -/
theorem wordResidues_surjective (q k : ℕ) : Function.Surjective (wordResidues q k) := by
  intro x
  exact ⟨fun i => ZMod.cast (x i), funext fun i => ZMod.intCast_zmod_cast (x i)⟩

/-- The homomorphism used by the hidden subgroup algorithm is the sum of the generators
multiplied by their residue coefficients. -/
def residueWord {G : Type*} [AddCommGroup G] {q k : ℕ}
    (a : Vector G k) (hq : ∀ i : Fin k, (q : ℤ) • a[i.val] = 0) :
    (Fin k → ZMod q) →+ G :=
  ∑ i : Fin k, (ZMod.lift q ⟨
    { toFun := fun z : ℤ => z • a[i.val]
      map_zero' := zero_zsmul _
      map_add' := fun x y => add_zsmul _ x y }, hq i⟩).comp (Pi.evalAddMonoidHom _ i)

/-- Reducing the coefficients gives the same group element as evaluating the integer word. -/
theorem residueWord_wordResidues {G : Type*} [AddCommGroup G] {q k : ℕ}
    (a : Vector G k) (hq : ∀ i : Fin k, (q : ℤ) • a[i.val] = 0) (x : Fin k → ℤ) :
    residueWord a hq (wordResidues q k x) = generatorWordMap a x := by
  simp [residueWord, wordResidues, generatorWordMap]

/-- Equality of oracle outputs is precisely equality modulo the hidden subgroup. -/
theorem residueWord_hides_kernel {G : Type*} [AddCommGroup G] {q k : ℕ}
    (a : Vector G k) (hq : ∀ i : Fin k, (q : ℤ) • a[i.val] = 0) (x y : Fin k → ZMod q) :
    residueWord a hq x = residueWord a hq y ↔ x - y ∈ (residueWord a hq).ker := by
  rw [AddMonoidHom.mem_ker, map_sub, sub_eq_zero]

/-- The source word's actual additive-oracle sampler measures a uniform annihilator character.
The accounting uses one oracle query and one Fourier gate macro per sample. -/
theorem residueWord_sampling {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {q k : ℕ} [NeZero q] (a : Vector G k) (hq : ∀ i : Fin k, (q : ℤ) • a[i.val] = 0)
    (e : (Fin k → ZMod q) ≃ AddChar (Fin k → ZMod q) ℂ)
    (χ : AddChar (Fin k → ZMod q) ℂ) :
    let circuit := hiddenSubgroupSamplingCircuit (R := G) e
    let K := (residueWord a hq).ker
    MarginalProbLeft (Run (AddOracle (residueWord a hq)) circuit
      (TensorState (Uniform (Fin k → ZMod q)) (Ket 0))) {e.symm χ} =
        (if χ ∈ characterAnnihilator K then
          1 / (Fintype.card (characterAnnihilator K) : ℝ) else 0) ∧
      QueryCount circuit = 1 ∧ GateCount circuit = 1 := by
  classical
  have hides : HidesSubgroup (residueWord a hq) (residueWord a hq).ker :=
    residueWord_hides_kernel a hq
  exact ⟨marginalProbLeft_hiddenSubgroupSampling_singleton _ _ hides e χ,
    (hiddenSubgroupSamplingCircuit_resources (R := G) e).1,
    (hiddenSubgroupSamplingCircuit_resources (R := G) e).2.1⟩

/-- Append integer lifts of the hidden kernel generators to the modulus matrix. -/
def kernelPresentation {G : Type*} [AddCommGroup G] {k n : ℕ}
    (q : ℕ) (a : Vector G k) (A : Matrix (Fin k) (Fin n) ℤ) :
    CompactAbelianPresentation G k (k + n) where
  relations := matrixTable (fun i j =>
    Matrix.fromCols ((q : ℤ) • (1 : Matrix (Fin k) (Fin k) ℤ)) A i (finSumFinEquiv.symm j))
  generators := a

/-- A column combination of the concatenated presentation has the form `q • u + A *ᵥ v`. -/
private theorem kernelPresentation_mulVec {G : Type*} [AddCommGroup G] {k n : ℕ}
    (q : ℕ) (a : Vector G k) (A : Matrix (Fin k) (Fin n) ℤ) (x : Fin (k + n) → ℤ) :
    tableMatrix (kernelPresentation q a A).relations *ᵥ x =
      (q : ℤ) • (x ∘ finSumFinEquiv ∘ Sum.inl) + A *ᵥ (x ∘ finSumFinEquiv ∘ Sum.inr) := by
  let B := Matrix.fromCols ((q : ℤ) • (1 : Matrix (Fin k) (Fin k) ℤ)) A
  change tableMatrix (matrixTable (fun i j => B i (finSumFinEquiv.symm j))) *ᵥ x = _
  rw [tableMatrix_matrixTable]
  have h : (fun i j => B i (finSumFinEquiv.symm j)) *ᵥ x = B *ᵥ (x ∘ finSumFinEquiv) := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Function.comp_apply]
    exact (Fintype.sum_equiv finSumFinEquiv _ _ (fun j => by simp)).symm
  rw [h]
  dsimp only [B]
  rw [Matrix.fromCols_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
  rfl

/-- An integer word has zero residues precisely when it is a multiple of the modulus vector. -/
private theorem wordResidues_eq_zero_iff {q k : ℕ} (x : Fin k → ℤ) :
    wordResidues q k x = 0 ↔ ∃ u : Fin k → ℤ, (q : ℤ) • u = x := by
  constructor
  · intro hx
    have hd (i : Fin k) : (q : ℤ) ∣ x i :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (congrFun hx i)
    choose u hu using hd
    exact ⟨u, funext fun i => (hu i).symm⟩
  · rintro ⟨u, rfl⟩
    exact ((wordResidues q k).map_zsmul (q : ℤ) u).trans (by
      ext i
      simp [wordResidues])

/-- The residue kernel condition supplies the complete relation table required by Theorem 7. -/
theorem kernelPresentation_valid {G : Type*} [AddCommGroup G] {q k n : ℕ}
    (a : Vector G k) (hq : ∀ i : Fin k, (q : ℤ) • a[i.val] = 0)
    (ha : Function.Surjective (generatorWordMap a)) (A : Matrix (Fin k) (Fin n) ℤ)
    (hA : ∀ x, residueWord a hq x = 0 ↔ ∃ v, wordResidues q k (A *ᵥ v) = x) :
    (kernelPresentation q a A).Valid := by
  refine ⟨ha, ?_⟩
  change LinearMap.ker (generatorWordMap a) = _
  ext x
  rw [LinearMap.mem_ker, LinearMap.mem_range, ← residueWord_wordResidues a hq, hA]
  constructor
  · rintro ⟨v, hv⟩
    have hx : wordResidues q k (x - A *ᵥ v) = 0 := by rw [map_sub, hv, sub_self]
    obtain ⟨u, hu⟩ := (wordResidues_eq_zero_iff _).mp hx
    refine ⟨Sum.elim u v ∘ finSumFinEquiv.symm, ?_⟩
    change tableMatrix (kernelPresentation q a A).relations *ᵥ _ = x
    rw [kernelPresentation_mulVec]
    simp [Function.comp_def, hu]
  · rintro ⟨y, hy⟩
    change tableMatrix (kernelPresentation q a A).relations *ᵥ y = x at hy
    rw [kernelPresentation_mulVec] at hy
    refine ⟨y ∘ finSumFinEquiv ∘ Sum.inr, ?_⟩
    rw [← hy, map_add, (wordResidues_eq_zero_iff _).mpr ⟨_, rfl⟩, zero_add]

/-- Evaluate the residue class of the corresponding Smith generator word. -/
def recoveredGenerator {G : Type*} [AddCommGroup G] {q k n : ℕ}
    (a : Vector G k) (hq : ∀ i : Fin k, (q : ℤ) • a[i.val] = 0)
    (A : Matrix (Fin k) (Fin n) ℤ) (r : Fin k) : G :=
  residueWord a hq (wordResidues q k
    (fun i => (kernelPresentation q a A).run.reduction.leftInverse i r))

/-- The outputs of Algorithm 10 give the cyclic factors of the original group, with their exact
orders and at most one nontrivial output per input generator. -/
theorem kernel_generators_cyclic_decomposition {G : Type*} [AddCommGroup G] [Finite G]
    {q k n : ℕ} (a : Vector G k) (hq : ∀ i : Fin k, (q : ℤ) • a[i.val] = 0)
    (ha : Function.Surjective (generatorWordMap a)) (A : Matrix (Fin k) (Fin n) ℤ)
    (hA : ∀ x, residueWord a hq x = 0 ↔ ∃ v, wordResidues q k (A *ᵥ v) = x) :
    let p := kernelPresentation q a A
    ∃ φ : G ≃+ (∀ r : {r : Fin k // p.run.coeff r ≠ 1}, ZMod (p.run.coeff r)),
      (∀ r : {r : Fin k // p.run.coeff r ≠ 1},
        φ (recoveredGenerator a hq A r) = Pi.single r 1) ∧
      (∀ r : {r : Fin k // p.run.coeff r ≠ 1},
        addOrderOf (recoveredGenerator a hq A r) = p.run.coeff r) ∧
      Fintype.card {r : Fin k // p.run.coeff r ≠ 1} ≤ k := by
  classical
  let p := kernelPresentation q a A
  have hp := kernelPresentation_valid a hq ha A hA
  refine ⟨compactRecoveryEquiv p hp, ?_, ?_, ?_⟩
  · intro r
    rw [recoveredGenerator, residueWord_wordResidues]
    change compactRecoveryEquiv p hp
      (generatorWordMap p.generators (fun i => p.run.reduction.leftInverse i r)) = _
    rw [compactRecovery_generator]
    funext s
    by_cases hs : s = r
    · subst s
      simp
    · have hsr : (s : Fin k) ≠ (r : Fin k) := fun h => hs (Subtype.ext h)
      simp [Pi.single_eq_of_ne hs, hsr]
  · intro r
    rw [recoveredGenerator, residueWord_wordResidues]
    exact Qatlib.Papers.AbelianDecomp01.MainResults.source_theorem7_generator_words p hp r
  · exact (Fintype.card_subtype_le _).trans (Fintype.card_fin k).le

end Qatlib.Papers.AbelianDecomp01.MainResults
