/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Foundations.Math.Boolean.BooleanFourier.CubeExpansion.WalshExpansion
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Data.Fintype.Option
import Mathlib.Tactic.NormNum

/-!
# Limited independence on the sign cube

A finite uniform seed induces a law on sign assignments. Independence on every set of at most
`k` coordinates is equivalent to vanishing of the corresponding nonempty Walsh moments.
Multiplication adds Fourier degree bounds, even when factors repeat. In particular, matching
the fourth moment of a quadratic uses an independence budget of eight.
-/

@[expose] public section

set_option autoImplicit false

namespace Qatlib.Foundations.BooleanFourier.KwiseMoments

open CubeExpansion Finset
open scoped BigOperators symmDiff

variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι]

/-- A real function on the cube has no Fourier coefficients above the indicated degree. -/
def DegreeAtMost (f : SignCube ι → ℝ) (d : ℕ) : Prop :=
  ∀ s, d < s.card → coefficient f s = 0

/-- Every marginal of size at most `k` has the uniform law, expressed by its expectations
against arbitrary real test functions on that marginal. -/
def KWiseIndependent [Fintype Ω] (X : Ω → SignCube ι) (k : ℕ) : Prop :=
  ∀ (s : Finset ι), s.card ≤ k → ∀ g : SignCube s → ℝ,
    uniformMean (fun ω => g (fun i => X ω i.val)) = uniformMean g

/-- A character has uniform mean one at the empty set and zero elsewhere. -/
theorem uniformMean_character (s : Finset ι) :
    uniformMean (character s) = if s = ∅ then 1 else 0 := by
  have h : uniformMean (fun x => character (∅ : Finset ι) x * character s x) =
      uniformMean (character s) := by
    congr 1
    funext x
    simp [character]
  rw [← h, character_orthogonality]
  by_cases hs : s = ∅
  · simp [hs]
  · simp [hs, Ne.symm hs]

/-- Uniform averaging of the constant one gives one on a nonempty finite sample space. -/
private theorem uniformMean_one {α : Type*} [Fintype α] [Nonempty α] :
    uniformMean (fun _ : α => 1) = 1 := by
  simp [uniformMean, (Fintype.card_pos (α := α)).ne']

omit [Fintype ι] [DecidableEq ι] in
/-- A marginal character is the full-cube character indexed by its embedded support. -/
private theorem character_restrict (s : Finset ι) (t : Finset s) (x : SignCube ι) :
    character t (fun i => x i.val) = character (t.map ⟨Subtype.val, Subtype.val_injective⟩) x := by
  simp [character]

omit [Fintype ι] [DecidableEq ι] in
/-- The full character on a marginal is the character of the original coordinate set. -/
private theorem map_univ_subtype (s : Finset ι) :
    (univ : Finset s).map ⟨Subtype.val, Subtype.val_injective⟩ = s := by
  ext i
  simp

omit [Fintype ι] in
/-- A nonempty uniform seed is `k`-wise independent exactly when each nonempty character
of degree at most `k` has zero expectation. -/
theorem kWiseIndependent_iff_character [Fintype Ω] [Nonempty Ω]
    (X : Ω → SignCube ι) (k : ℕ) :
    KWiseIndependent X k ↔
      ∀ s : Finset ι, s.card ≤ k → s ≠ ∅ →
        uniformMean (fun ω => character s (X ω)) = 0 := by
  constructor
  · intro h s hcard hs
    have hm := h s hcard (character (univ : Finset s))
    have hu : (univ : Finset s) ≠ ∅ := by
      intro he
      apply hs
      rw [← map_univ_subtype s, he, map_empty]
    simpa only [character_restrict, map_univ_subtype, uniformMean_character, ite_eq_right hu]
      using hm
  · intro h s hcard g
    conv_lhs => enter [1, ω]; rw [← evaluate_coefficient g]
    conv_rhs => enter [1, x]; rw [← evaluate_coefficient g x]
    simp only [evaluate, uniformMean_sum_mul]
    change _ = uniformMean (fun x => ∑ j, coefficient g j * character j x)
    rw [uniformMean_sum_mul]
    apply sum_congr rfl
    intro t _
    congr 1
    by_cases ht : t = ∅
    · subst t
      simp [character, uniformMean_one, uniformMean_character]
    · let e : s ↪ ι := ⟨Subtype.val, Subtype.val_injective⟩
      have hsub : t.map e ⊆ s := by
        intro i hi
        obtain ⟨j, _, rfl⟩ := mem_map.mp hi
        exact j.property
      rw [uniformMean_character, ite_eq_right ht]
      simpa only [character_restrict] using
        h (t.map e) ((card_le_card hsub).trans hcard) (by simpa using ht)

/-- The product of two sign characters is indexed by symmetric difference. -/
theorem character_mul (s t : Finset ι) (x : SignCube ι) :
    character s x * character t x = character (s ∆ t) x := by
  have he (u : Finset ι) :
      character u x = ∏ i, if i ∈ u then boolSign (x i) else 1 :=
    (Fintype.prod_extend_by_one u (fun i => boolSign (x i))).symm
  simp only [he, ← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  by_cases hs : i ∈ s <;> by_cases ht : i ∈ t <;>
    cases hb : x i <;> norm_num [mem_symmDiff, hs, ht, hb, boolSign]

/-- The Fourier coefficient of a product sums the pairs whose symmetric difference is its index. -/
theorem coefficient_mul (f g : SignCube ι → ℝ) (u : Finset ι) :
    coefficient (fun x => f x * g x) u =
      ∑ s, ∑ t, if s ∆ t = u then coefficient f s * coefficient g t else 0 := by
  have he (x : SignCube ι) : f x * g x * character u x =
      ∑ s, coefficient f s *
        ∑ t, coefficient g t * (character (s ∆ t) x * character u x) := by
    conv_lhs => rw [← evaluate_coefficient f x, ← evaluate_coefficient g x]
    simp only [evaluate, sum_mul, mul_sum]
    conv_lhs => rw [sum_comm]
    apply sum_congr rfl
    intro s _
    apply sum_congr rfl
    intro t _
    rw [← character_mul]
    ac_rfl
  change uniformMean (fun x => f x * g x * character u x) = _
  simp_rw [he, uniformMean_sum_mul, character_orthogonality, mul_ite, mul_one, mul_zero]
  simp only [mul_sum, mul_ite, mul_zero]

/-- The Fourier degree of a product is bounded by the sum of the two degree bounds. -/
theorem DegreeAtMost.mul {f g : SignCube ι → ℝ} {a b : ℕ}
    (hf : DegreeAtMost f a) (hg : DegreeAtMost g b) :
    DegreeAtMost (fun x => f x * g x) (a + b) := by
  intro u hu
  rw [coefficient_mul]
  apply sum_eq_zero
  intro s _
  apply sum_eq_zero
  intro t _
  split
  next h =>
    have hc : u.card ≤ s.card + t.card := by
      rw [← h]
      exact (card_le_card symmDiff_subset_union).trans (card_union_le _ _)
    by_cases hs : a < s.card
    · rw [hf s hs, zero_mul]
    · have ht : b < t.card := by omega
      rw [hg t ht, mul_zero]
  next => rfl

/-- The constant one has degree zero. -/
theorem degreeAtMost_one : DegreeAtMost (fun _ : SignCube ι => 1) 0 := by
  intro s hs
  have hn : s ≠ ∅ := fun h => by simp [h] at hs
  simp [coefficient, uniformMean_character, hn]

/-- Raising a cube function to a natural power multiplies the degree bound by the exponent. -/
theorem DegreeAtMost.pow {f : SignCube ι → ℝ} {d : ℕ} (hf : DegreeAtMost f d) (m : ℕ) :
    DegreeAtMost (fun x => f x ^ m) (d * m) := by
  induction m with
  | zero => simpa using (degreeAtMost_one (ι := ι))
  | succ m ih => simpa only [pow_succ, Nat.mul_succ] using ih.mul hf

/-- Every polynomial within the independence budget has the same mean as on the uniform cube. -/
theorem KWiseIndependent.uniformMean_eq [Fintype Ω] [Nonempty Ω]
    {X : Ω → SignCube ι} {k : ℕ} (hX : KWiseIndependent X k)
    {f : SignCube ι → ℝ} (hf : DegreeAtMost f k) :
    uniformMean (fun ω => f (X ω)) = uniformMean f := by
  conv_lhs => enter [1, ω]; rw [← evaluate_coefficient f (X ω)]
  conv_rhs => enter [1, x]; rw [← evaluate_coefficient f x]
  simp only [evaluate, uniformMean_sum_mul]
  change _ = uniformMean (fun x => ∑ j, coefficient f j * character j x)
  rw [uniformMean_sum_mul]
  apply sum_congr rfl
  intro s _
  by_cases hcard : s.card ≤ k
  · congr 1
    by_cases hs : s = ∅
    · subst s
      simp [character, uniformMean_one, uniformMean_character]
    · rw [uniformMean_character, ite_eq_right hs]
      exact (kWiseIndependent_iff_character X k).mp hX s hcard hs
  · rw [hf s (by omega), zero_mul, zero_mul]

/-- Agreement on the mean of every degree-at-most-`k` polynomial characterizes
`k`-wise independence. -/
theorem kWiseIndependent_iff_uniformMean_eq [Fintype Ω] [Nonempty Ω]
    (X : Ω → SignCube ι) (k : ℕ) :
    KWiseIndependent X k ↔ ∀ f : SignCube ι → ℝ, DegreeAtMost f k →
      uniformMean (fun ω => f (X ω)) = uniformMean f := by
  refine ⟨fun h _ hf => h.uniformMean_eq hf, ?_⟩
  intro h
  apply (kWiseIndependent_iff_character X k).mpr
  intro s hs hne
  have hd : DegreeAtMost (character s) k := by
    intro t ht
    have hst : s ≠ t := by
      intro he
      subst t
      omega
    simp [coefficient, character_orthogonality, hst]
  simpa only [uniformMean_character, ite_eq_right hne] using h (character s) hd

/-- An `m`th moment matches the uniform cube when the independence order is at least `d * m`. -/
theorem KWiseIndependent.uniformMean_pow_eq [Fintype Ω] [Nonempty Ω]
    {X : Ω → SignCube ι} {k d m : ℕ} (hX : KWiseIndependent X k)
    {f : SignCube ι → ℝ} (hf : DegreeAtMost f d) (hkm : d * m ≤ k) :
    uniformMean (fun ω => f (X ω) ^ m) = uniformMean (fun x => f x ^ m) :=
  hX.uniformMean_eq (fun s hs => hf.pow m s (hkm.trans_lt hs))

/-- Every finite uniform seed is covered by exhaustive search, including repeated assignments. -/
theorem exists_seed_ge_uniformMean [Fintype Ω] [Nonempty Ω]
    {X : Ω → SignCube ι} {k : ℕ} (hX : KWiseIndependent X k)
    {f : SignCube ι → ℝ} (hf : DegreeAtMost f k) :
    ∃ ω, uniformMean f ≤ f (X ω) := by
  rw [← hX.uniformMean_eq hf]
  by_contra! h
  have hc : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  have hsum := sum_lt_sum_of_nonempty (univ_nonempty : (univ : Finset Ω).Nonempty)
    (fun ω _ => h ω)
  simp only [sum_const, card_univ, nsmul_eq_mul, uniformMean] at hsum
  have he : (Fintype.card Ω : ℝ) * ((∑ ω, f (X ω)) / (Fintype.card Ω : ℝ)) =
      ∑ ω, f (X ω) := by rw [mul_comm, div_mul_cancel₀ _ hc.ne']
  rw [he] at hsum
  exact lt_irrefl _ hsum

/-- Extend a uniform seed by the sign that makes the product of all output signs positive. -/
def parityExtension (x : SignCube ι) : SignCube (Option ι)
  | none => (univ.filter (fun i => x i = false)).card % 2 == 0
  | some i => x i

omit [DecidableEq ι] in
/-- The extra sign equals the product of the original signs. -/
private theorem parityExtension_sign (x : SignCube ι) :
    boolSign (parityExtension x none) = character univ x := by
  let n := (univ.filter (fun i => x i = false)).card
  have hprod : character univ x = (-1 : ℝ) ^ n := by
    rw [← prod_const, prod_filter]
    apply prod_congr rfl
    intro i _
    cases x i <;> simp [boolSign]
  change boolSign (n % 2 == 0) = _
  rw [hprod]
  rcases Nat.even_or_odd n with he | ho
  · simp [boolSign, Nat.even_iff.mp he, he.neg_one_pow]
  · have hn : n % 2 ≠ 0 := by rw [Nat.odd_iff.mp ho]; decide
    simp [boolSign, hn, ho.neg_one_pow]

omit [DecidableEq ι] in
/-- A character of the original coordinates is unchanged by adding a parity coordinate. -/
private theorem character_parityExtension_some (t : Finset ι) (x : SignCube ι) :
    character (t.map Function.Embedding.some) (parityExtension x) = character t x := by
  simp [character, parityExtension]

omit [DecidableEq ι] in
/-- A character that includes the parity coordinate acquires the product of all original signs. -/
private theorem character_parityExtension_none (t : Finset ι) (x : SignCube ι) :
    character (insertNone t) (parityExtension x) = character univ x * character t x := by
  rw [character, prod_insertNone, parityExtension_sign]
  rfl

/-- A uniform seed on `n` coordinates with one added parity coordinate is `n`-wise independent. -/
theorem parityExtension_kWiseIndependent :
    KWiseIndependent (parityExtension (ι := ι)) (Fintype.card ι) := by
  apply (kWiseIndependent_iff_character _ _).mpr
  intro s hcard hs
  by_cases hn : none ∈ s
  · have he : insertNone s.eraseNone = s := by rw [insertNone_eraseNone, insert_eq_of_mem hn]
    have hne : (univ : Finset ι) ≠ s.eraseNone := by
      intro ht
      rw [← he, card_insertNone, ← ht, card_univ] at hcard
      omega
    rw [← he]
    simp_rw [character_parityExtension_none]
    rw [character_orthogonality, ite_eq_right hne]
  · have he : s.eraseNone.map Function.Embedding.some = s := by
      rw [map_some_eraseNone, erase_eq_of_notMem hn]
    have hne : s.eraseNone ≠ ∅ := fun ht => hs (by rw [← he, ht, map_empty])
    rw [← he]
    simp_rw [character_parityExtension_some]
    rw [uniformMean_character, ite_eq_right hne]

/-- The parity constraint prevents full independence even though every proper marginal is uniform. -/
theorem parityExtension_not_full :
    ¬ KWiseIndependent (parityExtension (ι := ι)) (Fintype.card (Option ι)) := by
  intro h
  have hm := (kWiseIndependent_iff_character _ _).mp h univ (by simp)
    (univ_nonempty.ne_empty : (univ : Finset (Option ι)) ≠ ∅)
  rw [univ_option] at hm
  simp_rw [character_parityExtension_none] at hm
  rw [character_orthogonality, ite_eq_left rfl] at hm
  exact one_ne_zero hm

end Qatlib.Foundations.BooleanFourier.KwiseMoments
