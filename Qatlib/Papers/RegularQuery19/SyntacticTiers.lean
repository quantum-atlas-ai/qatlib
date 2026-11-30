/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Algebra.FreeMonoid.Basic
public import Mathlib.GroupTheory.Congruence.Defs
public import Mathlib.Data.Set.Subsingleton
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt

/-!
# The syntactic monoid and query tiers of flat languages

[AaronsonGrierSchaeffer2019], §2 and Theorems 1 and 14, classify flattened
regular languages by context equivalence and the image of nonempty words.
We construct the actual quotient, prove a two-read reversible endpoint transcript for
rectangular bands, and combine explicitly supplied rate bounds for flat
languages. The zero-query case is kept explicit.

[Paper](https://arxiv.org/pdf/1812.04219v3)
-/

@[expose] public section

namespace Qatlib.Papers.RegularQuery19

/-- Query a word through a reversible translation of an encoded symbol register. -/
def wordOracle {A Register : Type*} [AddGroup Register] {n : ℕ} (word : Fin n → A)
    (encode : A → Register) : Fin n × Register ≃ Fin n × Register where
  toFun input := (input.1, input.2 + encode (word input.1))
  invFun input := (input.1, input.2 - encode (word input.1))
  left_inv := by rintro ⟨i, a⟩; simp
  right_inv := by rintro ⟨i, a⟩; simp

/-- Words are congruent precisely when every left and right context agrees in membership. -/
def syntacticCongruence {A : Type*} (L : FreeMonoid A → Prop) : Con (FreeMonoid A) where
  r x y := ∀ u v, L (u * x * v) ↔ L (u * y * v)
  iseqv := {
    refl := fun _ _ _ => Iff.rfl
    symm := fun h u v => (h u v).symm
    trans := fun h₁ h₂ u v => (h₁ u v).trans (h₂ u v)
  }
  mul' := by
    intro a b c d hab hcd u v
    have h₁ := hab u (c * v)
    have h₂ := hcd (u * b) v
    simp only [mul_assoc] at h₁ h₂ ⊢
    exact h₁.trans h₂

/-- The language's syntactic monoid as the quotient of the free monoid. -/
abbrev SyntacticMonoid {A : Type*} (L : FreeMonoid A → Prop) :=
  (syntacticCongruence L).Quotient

/-- Equality in the syntactic monoid tests every context. -/
theorem syntactic_eq_iff {A : Type*} (L : FreeMonoid A → Prop) (x y : FreeMonoid A) :
    (x : SyntacticMonoid L) = (y : SyntacticMonoid L) ↔
      ∀ u v, L (u * x * v) ↔ L (u * y * v) :=
  (syntacticCongruence L).eq

/-- A language recognized by a monoid morphism cannot distinguish words with the same image. -/
theorem syntactic_eq_of_recognizer {A M : Type*} [Monoid M] (L : FreeMonoid A → Prop)
    (φ : FreeMonoid A →* M) (accept : Set M) (hL : ∀ w, L w ↔ φ w ∈ accept)
    {x y : FreeMonoid A} (hxy : φ x = φ y) :
    (x : SyntacticMonoid L) = (y : SyntacticMonoid L) := by
  apply (syntactic_eq_iff L x y).mpr
  intro u v
  simp only [hL, map_mul, hxy]

/-- The image of the nonempty words in the syntactic monoid. -/
def positiveImage {A : Type*} (L : FreeMonoid A → Prop) : Set (SyntacticMonoid L) :=
  {x | ∃ w : FreeMonoid A, FreeMonoid.toList w ≠ [] ∧ (w : SyntacticMonoid L) = x}

/-- Property 13 requires a representative of every positive length for every nonempty word. -/
def Flat {A : Type*} (L : FreeMonoid A → Prop) : Prop :=
  ∀ w : FreeMonoid A, FreeMonoid.toList w ≠ [] → ∀ k : ℕ, 0 < k →
    ∃ y : FreeMonoid A, (FreeMonoid.toList y).length = k ∧
      (y : SyntacticMonoid L) = (w : SyntacticMonoid L)

/-- The positive image of a degenerate language has at most one element. -/
def Degenerate {A : Type*} (L : FreeMonoid A → Prop) : Prop :=
  (positiveImage L).Subsingleton

/-- The positive image is a rectangular band, using the identity `xyz = xz`. -/
def Rectangular {A : Type*} (L : FreeMonoid A → Prop) : Prop :=
  (∀ x ∈ positiveImage L, x * x = x) ∧
    (∀ x ∈ positiveImage L, ∀ y ∈ positiveImage L, ∀ z ∈ positiveImage L, x * y * z = x * z)

/-- On the syntactic monoid, every power sequence eventually has two equal adjacent powers. -/
def Aperiodic {A : Type*} (L : FreeMonoid A → Prop) : Prop :=
  ∀ x : SyntacticMonoid L, ∃ k : ℕ, x ^ k = x ^ (k + 1)

/-- Membership in the degenerate case is constant over all nonempty inputs. -/
theorem degenerate_agrees {A : Type*} (L : FreeMonoid A → Prop)
    (h : Degenerate L) (x y : FreeMonoid A)
    (hx : FreeMonoid.toList x ≠ []) (hy : FreeMonoid.toList y ≠ []) : L x ↔ L y := by
  have hxy : (x : SyntacticMonoid L) = (y : SyntacticMonoid L) :=
    h ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
  simpa only [one_mul, mul_one] using (syntactic_eq_iff L x y).mp hxy 1 1

/-- For a rectangular band the first and last symbol suffice for words of length at least two. -/
theorem rectangular_endpoints {A : Type*} (L : FreeMonoid A → Prop)
    (h : Rectangular L) (a b : A) (middle : FreeMonoid A) :
    L (FreeMonoid.of a * middle * FreeMonoid.of b) ↔ L (FreeMonoid.of a * FreeMonoid.of b) := by
  by_cases hm : FreeMonoid.toList middle = []
  · have he : middle = 1 := by
      rw [← FreeMonoid.ofList_toList middle, hm, FreeMonoid.ofList_nil]
    simp [he]
  · have hclass :
        (↑(FreeMonoid.of a * middle * FreeMonoid.of b) : SyntacticMonoid L) =
          ↑(FreeMonoid.of a * FreeMonoid.of b) := by
      simp only [Con.coe_mul]
      exact h.2 _ ⟨FreeMonoid.of a, by simp, rfl⟩ _ ⟨middle, hm, rfl⟩
        _ ⟨FreeMonoid.of b, by simp, rfl⟩
    simpa only [one_mul, mul_one] using
      (syntactic_eq_iff L _ _).mp hclass 1 1

/-- The four outcomes of the source trichotomy, including the degenerate zero case. -/
inductive Tier
  | zero | constant | squareRoot | linear
  deriving DecidableEq

/-- Select the smallest applicable algebraic class. -/
noncomputable def tier {A : Type*} (L : FreeMonoid A → Prop) : Tier := by
  classical
  exact if Degenerate L then .zero else if Rectangular L then .constant
    else if Aperiodic L then .squareRoot else .linear

/-- The explicit rate envelopes for the four algebraic classes. -/
def HasRate (queries : ℕ → ℝ) : Tier → Prop
  | .zero => ∀ n, queries n = 0
  | .constant => ∃ N : ℕ, ∃ a b : ℝ, 0 < a ∧ ∀ n ≥ N, a ≤ queries n ∧ queries n ≤ b
  | .squareRoot => ∃ N d : ℕ, ∃ a b : ℝ, 0 < a ∧ ∀ n ≥ N,
      a * Real.sqrt n ≤ queries n ∧
        queries n ≤ b * Real.sqrt n * (1 + Real.log n) ^ d
  | .linear => ∃ N : ℕ, ∃ a b : ℝ, 0 < a ∧ ∀ n ≥ N,
      a * n ≤ queries n ∧ queries n ≤ b * n

/-- Assemble the flat-language classification from the four explicit case bounds.
The hard quantum query bounds remain inputs, with exact-length flatness kept in scope. -/
theorem flat_query_rate {A : Type*} (L : FreeMonoid A → Prop) (queries : ℕ → ℝ)
    (hflat : Flat L)
    (hzero : Flat L → Degenerate L → HasRate queries .zero)
    (hconstant : Flat L → ¬ Degenerate L → Rectangular L → HasRate queries .constant)
    (hsqrt : Flat L → ¬ Rectangular L → Aperiodic L → HasRate queries .squareRoot)
    (hlinear : Flat L → ¬ Aperiodic L → HasRate queries .linear) :
    HasRate queries (tier L) := by
  classical
  by_cases hD : Degenerate L
  · simpa [tier, hD] using hzero hflat hD
  by_cases hR : Rectangular L
  · simpa [tier, hD, hR] using hconstant hflat hD hR
  by_cases hA : Aperiodic L
  · simpa [tier, hD, hR, hA] using hsqrt hflat hR hA
  · simpa [tier, hD, hR, hA] using hlinear hflat hA

/-- Physical query addresses for the two endpoints of a word of length at
least two. The middle is stored at the remaining addresses. -/
def endpointAddress (k : ℕ) (i : Fin 2) : Fin (2 + k) := i.castAdd k

/-- The endpoint-first layout is obtained by relabelling the word's input
positions. The two endpoints occupy the initial two addresses. -/
def endpointLayout {A : Type*} {k : ℕ} (first last : A) (middle : Fin k → A) :
    Fin (2 + k) → A :=
  Fin.addCases (fun i : Fin 2 => if i = 0 then first else last) middle

/-- The exact transcript queries the two endpoint addresses with a fresh
zero target for each reversible symbol read. -/
def endpointTranscript {A Register : Type*} [AddGroup Register] {k : ℕ}
    (word : Fin (2 + k) → A) (encode : A → Register) : List Register :=
  ([0, 1] : List (Fin 2)).map fun i =>
    (wordOracle word encode (endpointAddress k i, 0)).2

/-- For a rectangular language, zero-initialized reversible reads of this
transcript recover the membership decision exactly and use two queries.
A left inverse of the alphabet encoding suffices for the classical decoder. -/
theorem rectangular_endpoint_execution {A Register : Type*} [AddGroup Register] {k : ℕ}
    (L : FreeMonoid A → Prop) (h : Rectangular L) (first last : A) (middle : Fin k → A)
    (encode : A → Register) (decode : Register → A) (hdecode : Function.LeftInverse decode encode) :
    let transcript := endpointTranscript (endpointLayout first last middle) encode
    (L (FreeMonoid.ofList (transcript.map decode)) ↔
      L (FreeMonoid.of first * FreeMonoid.ofList (List.ofFn middle) * FreeMonoid.of last)) ∧
    transcript.length = 2 := by
  simp only [endpointTranscript, endpointAddress, wordOracle, Equiv.coe_fn_mk, zero_add,
    endpointLayout, Fin.addCases_left, List.map_cons, List.map_nil,
    show (1 : Fin 2) ≠ 0 by decide, ite_true, ite_false, hdecode first, hdecode last, List.length_cons, List.length_nil,
    and_true]
  simpa [FreeMonoid.ofList_cons] using
    (rectangular_endpoints L h first last (FreeMonoid.ofList (List.ofFn middle))).symm

end Qatlib.Papers.RegularQuery19
