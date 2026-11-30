/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
public import Mathlib.Data.Nat.Size
public import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.Normed.Group.Int
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Tactic.Abel

@[expose] public section

/-!
# Logarithmic unit lattices and compact power products

The full logarithmic embedding uses one real coordinate per infinite place, weighted by
its real or complex multiplicity. Its image lies in the sum-zero hyperplane, its kernel is
the torsion subgroup, and its integral rank is the Dirichlet unit rank. A compact unit is a
word of signed powers in a shared dictionary. The bit ledger measures the labels and signed
exponent payload, and the logarithmic evaluation error scales with the magnitudes of the
exponents.
-/

open NumberField NumberField.InfinitePlace
open scoped BigOperators

namespace Qatlib.Concepts.NumberField.LogUnitLattice

variable (K : Type*) [Field K] [NumberField K]

/-- The signature consists of the real embeddings and the pairs of conjugate complex embeddings. -/
noncomputable def embeddingSignature : ℕ × ℕ := (nrRealPlaces K, nrComplexPlaces K)

/-- The signature gives the rational degree by counting each complex pair twice. -/
theorem degree_eq_signature :
    (embeddingSignature K).1 + 2 * (embeddingSignature K).2 = Module.finrank ℚ K :=
  card_add_two_mul_card_eq_rank K

open scoped Classical in
/-- The first signature entry counts complex embeddings with real image. -/
theorem real_embedding_count :
    Fintype.card {φ : K →+* ℂ // ComplexEmbedding.IsReal φ} = (embeddingSignature K).1 :=
  card_real_embeddings K

open scoped Classical in
/-- The second signature entry counts conjugate pairs of nonreal embeddings. -/
theorem nonreal_embedding_count :
    Fintype.card {φ : K →+* ℂ // ¬ComplexEmbedding.IsReal φ} = 2 * (embeddingSignature K).2 :=
  card_complex_embeddings K

/-- The number of infinite places is the sum of the two signature counts. -/
theorem infinite_places_eq_signature :
    Fintype.card (InfinitePlace K) = (embeddingSignature K).1 + (embeddingSignature K).2 :=
  card_eq_nrRealPlaces_add_nrComplexPlaces K

/-- Full logarithmic coordinates retain all infinite places. Complex places have multiplicity two. -/
noncomputable def fullUnitLog : Additive ((𝓞 K)ˣ) →+ (InfinitePlace K → ℝ) where
  toFun x w := mult w * Real.log (w ↑x.toMul)
  map_zero' := by simp; rfl
  map_add' := fun _ _ => by simp [Real.log_mul, mul_add]; rfl

omit [NumberField K] in
/-- A coordinate is the weighted logarithm of the archimedean absolute value of a unit. -/
theorem full_unit_log_apply (u : (𝓞 K)ˣ) (w : InfinitePlace K) :
    fullUnitLog K (Additive.ofMul u) w = mult w * Real.log (w u) := rfl

/-- The product formula places every integral unit in the sum-zero logarithmic hyperplane. -/
theorem full_unit_log_sum_zero (u : (𝓞 K)ˣ) :
    ∑ w, fullUnitLog K (Additive.ofMul u) w = 0 :=
  NumberField.Units.sum_mult_mul_log u

/-- A unit has all-zero logarithmic coordinates exactly when it is torsion. -/
theorem full_unit_log_eq_zero_iff (u : (𝓞 K)ˣ) :
    fullUnitLog K (Additive.ofMul u) = 0 ↔ u ∈ NumberField.Units.torsion K := by
  rw [NumberField.Units.mem_torsion]
  constructor
  · intro h w
    exact NumberField.Units.dirichletUnitTheorem.mult_log_place_eq_zero.mp (congrFun h w)
  · intro h
    funext w
    exact NumberField.Units.dirichletUnitTheorem.mult_log_place_eq_zero.mpr (h w)

/-- The additive logarithm has exactly the additive copy of the torsion subgroup as its kernel. -/
theorem full_unit_log_ker :
    (fullUnitLog K).ker = (NumberField.Units.torsion K).toAddSubgroup := by
  ext u
  change fullUnitLog K (Additive.ofMul u.toMul) = 0 ↔ u.toMul ∈ NumberField.Units.torsion K
  exact full_unit_log_eq_zero_iff K u.toMul

/-- The integral lattice in the full logarithmic coordinate space. -/
noncomputable def fullLogLattice : Submodule ℤ (InfinitePlace K → ℝ) :=
  (fullUnitLog K).toIntLinearMap.range

/-- The full and shortened embeddings have the same kernel and hence equivalent
integral image lattices. -/
noncomputable def fullLogLatticeEquiv : fullLogLattice K ≃ₗ[ℤ] NumberField.Units.unitLattice K := by
  let F := (fullUnitLog K).toIntLinearMap
  let G := (NumberField.Units.logEmbedding K).toIntLinearMap
  have hker : F.ker = G.ker := by
    ext u
    change fullUnitLog K (Additive.ofMul u.toMul) = 0 ↔
      NumberField.Units.logEmbedding K (Additive.ofMul u.toMul) = 0
    rw [full_unit_log_eq_zero_iff,
      NumberField.Units.dirichletUnitTheorem.logEmbedding_eq_zero_iff]
  have hG : G.range = NumberField.Units.unitLattice K := LinearMap.range_eq_map G
  change F.range ≃ₗ[ℤ] NumberField.Units.unitLattice K
  rw [← hG]
  exact F.quotKerEquivRange.symm.trans
    ((Submodule.quotEquivOfEq F.ker G.ker hker).trans G.quotKerEquivRange)

/-- The rank of the integral image is the number of infinite places minus one. -/
theorem full_log_lattice_rank :
    Module.finrank ℤ (fullLogLattice K) =
      (embeddingSignature K).1 + (embeddingSignature K).2 - 1 := by
  rw [(fullLogLatticeEquiv K).finrank_eq, NumberField.Units.unitLattice_rank,
    NumberField.Units.rank, infinite_places_eq_signature]

/-- A compact word lists signed powers of entries in a shared dictionary. -/
abbrev CompactWord (k : ℕ) := List (Fin k × ℤ)

namespace CompactWord

variable {k : ℕ}

/-- Interpret the word as a product of powers of the dictionary entries. -/
def evaluate {U : Type*} [CommGroup U] (base : Fin k → U) (word : CompactWord k) : U :=
  (word.map fun p => base p.1 ^ p.2).prod

/-- Concatenation represents multiplication of compact units. -/
theorem evaluate_append {U : Type*} [CommGroup U] (base : Fin k → U) (a b : CompactWord k) :
    evaluate base (a ++ b) = evaluate base a * evaluate base b := by
  simp [evaluate]

/-- The fixed binary width needed for labels in the shared dictionary. -/
def indexWidth (k : ℕ) : ℕ := Nat.size (k - 1)

/-- Each dictionary index fits the stated binary width. -/
theorem index_lt_capacity (i : Fin k) : i.val < 2 ^ indexWidth k :=
  (Nat.le_pred_of_lt i.isLt).trans_lt (Nat.size_le.mp le_rfl)

/-- A sign bit followed by the binary magnitude of a signed exponent. -/
def exponentBits (z : ℤ) : ℕ := 1 + Nat.size z.natAbs

/-- The exponent magnitude fits the available bits after the sign bit. -/
theorem exponent_lt_capacity (z : ℤ) : z.natAbs < 2 ^ (exponentBits z - 1) := by
  simpa [exponentBits, Nat.add_comm] using (Nat.size_le.mp (show _ ≤ Nat.size z.natAbs from le_rfl))

/-- The bit count for the labels and signed exponent payload of a framed word. -/
def payloadBits (word : CompactWord k) : ℕ :=
  (word.map fun p => indexWidth k + exponentBits p.2).sum

/-- With fixed dictionary and supplied frame boundaries, payload bits add under concatenation. -/
theorem payload_bits_append (a b : CompactWord k) :
    payloadBits (a ++ b) = payloadBits a + payloadBits b := by
  simp [payloadBits]

/-- Count the shared dictionary's recorded encodings once and add the word payload. -/
def storageBits (dictionaryEncoding : Fin k → List Bool) (word : CompactWord k) : ℕ :=
  (∑ i, (dictionaryEncoding i).length) + payloadBits word

/-- Extending the stored word by another product reuses the same dictionary. -/
theorem storage_bits_append (dictionaryEncoding : Fin k → List Bool) (a b : CompactWord k) :
    storageBits dictionaryEncoding (a ++ b) =
      storageBits dictionaryEncoding a + payloadBits b := by
  simp only [storageBits, payload_bits_append, Nat.add_assoc]

/-- Evaluate a power word in additive logarithmic coordinates. -/
def evaluateLogs {V : Type*} [AddCommGroup V] (ℓ : Fin k → V) (word : CompactWord k) : V :=
  (word.map fun p => p.2 • ℓ p.1).sum

omit [NumberField K] in
/-- The logarithm of an evaluated power product is its exponent-weighted sum of logarithms. -/
theorem full_unit_log_evaluate (base : Fin k → (𝓞 K)ˣ) (word : CompactWord k) :
    fullUnitLog K (Additive.ofMul (evaluate base word)) =
      evaluateLogs (fun i => fullUnitLog K (Additive.ofMul (base i))) word := by
  induction word with
  | nil => simp [evaluate, evaluateLogs]
  | cons p word ih =>
    change fullUnitLog K (p.2 • Additive.ofMul (base p.1) +
      Additive.ofMul (evaluate base word)) =
        p.2 • fullUnitLog K (Additive.ofMul (base p.1)) +
          evaluateLogs (fun i => fullUnitLog K (Additive.ofMul (base i))) word
    rw [map_add, map_zsmul, ih]

/-- Exponent-weighted error budget for approximate dictionary logarithms. -/
noncomputable def logError (δ : Fin k → ℝ) (word : CompactWord k) : ℝ :=
  (word.map fun p => |(p.2 : ℝ)| * δ p.1).sum

/-- Approximate logarithmic coordinates compose with an exponent-weighted additive error. -/
theorem evaluate_logs_error {V : Type*} [NormedAddCommGroup V] (ℓ a : Fin k → V)
    (δ : Fin k → ℝ) (hδ : ∀ i, ‖ℓ i - a i‖ ≤ δ i) (word : CompactWord k) :
    ‖evaluateLogs ℓ word - evaluateLogs a word‖ ≤ logError δ word := by
  induction word with
  | nil => simp [evaluateLogs, logError]
  | cons p word ih =>
    have hstep : ‖p.2 • (ℓ p.1 - a p.1)‖ ≤ |(p.2 : ℝ)| * δ p.1 := by
      have he : ‖p.2 • (ℓ p.1 - a p.1)‖ ≤ |(p.2 : ℝ)| * ‖ℓ p.1 - a p.1‖ := by
        simpa only [Int.norm_eq_abs] using norm_zsmul_le p.2 (ℓ p.1 - a p.1)
      exact he.trans (mul_le_mul_of_nonneg_left (hδ p.1) (abs_nonneg _))
    change ‖p.2 • ℓ p.1 + evaluateLogs ℓ word -
      (p.2 • a p.1 + evaluateLogs a word)‖ ≤ |(p.2 : ℝ)| * δ p.1 + logError δ word
    rw [show p.2 • ℓ p.1 + evaluateLogs ℓ word - (p.2 • a p.1 + evaluateLogs a word) =
      p.2 • (ℓ p.1 - a p.1) + (evaluateLogs ℓ word - evaluateLogs a word) by
        rw [zsmul_sub]
        abel]
    exact (norm_add_le _ _).trans (add_le_add hstep ih)

/-- Approximating dictionary logarithms bounds the error for the represented integral unit
without expanding any large power. -/
theorem full_unit_log_approximation (base : Fin k → (𝓞 K)ˣ)
    (a : Fin k → InfinitePlace K → ℝ) (δ : Fin k → ℝ)
    (hδ : ∀ i, ‖fullUnitLog K (Additive.ofMul (base i)) - a i‖ ≤ δ i)
    (word : CompactWord k) :
    ‖fullUnitLog K (Additive.ofMul (evaluate base word)) - evaluateLogs a word‖ ≤
      logError δ word := by
  rw [full_unit_log_evaluate]
  exact evaluate_logs_error _ _ _ hδ word

end CompactWord

end Qatlib.Concepts.NumberField.LogUnitLattice
