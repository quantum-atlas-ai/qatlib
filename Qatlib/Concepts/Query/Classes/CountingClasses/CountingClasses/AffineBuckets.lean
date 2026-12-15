/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Affine hashing and finite bucket concentration

The seed consists of independent binary matrix entries and independent offset bits. On each
fixed input the hash output is uniform, and on two distinct inputs the joint output is uniform.
The zero-bucket count therefore has variance at most its mean under the uniform measure on
seeds. These are finite counting identities, including the case of a zero-width hash.
-/

@[expose] public section

namespace Qatlib.Concepts.CountingClasses

open scoped BigOperators

/-- A binary word viewed as a vector over the two-element field. -/
abbrev BinaryVector (n : ℕ) := Fin n → ZMod 2

/-- The offset and row-major linear coefficients of an affine binary hash. -/
abbrev AffineSeed (n m : ℕ) := BinaryVector m × (Fin m → BinaryVector n)

/-- Evaluate a binary affine hash with `m` output bits on an `n`-bit word. -/
def affineHash {n m : ℕ} (s : AffineSeed n m) (x : BinaryVector n) : BinaryVector m :=
  fun i => s.1 i + ∑ j, s.2 i j * x j

/-- For a fixed word, hash evaluation is additive in the seed. -/
def evalSeed {n m : ℕ} (x : BinaryVector n) : AffineSeed n m →+ BinaryVector m where
  toFun s := affineHash s x
  map_zero' := by
    funext i
    change (0 : ZMod 2) + (∑ j, 0 * x j) = 0
    simp
  map_add' s t := by
    funext i
    change s.1 i + t.1 i + (∑ j, (s.2 i j + t.2 i j) * x j) =
      (s.1 i + ∑ j, s.2 i j * x j) + (t.1 i + ∑ j, t.2 i j * x j)
    simp only [add_mul, Finset.sum_add_distrib]
    abel

/-- Varying the offset makes the hash at one word attain every output. -/
theorem eval_seed_surjective {n m : ℕ} (x : BinaryVector n) :
    Function.Surjective (evalSeed (m := m) x) := by
  intro y
  exact ⟨(y, 0), by funext i; simp [evalSeed, affineHash]⟩

/-- Joint evaluation at two fixed words is additive in the seed. -/
def evalSeedPair {n m : ℕ} (x y : BinaryVector n) :
    AffineSeed n m →+ (BinaryVector m × BinaryVector m) :=
  (evalSeed x).prod (evalSeed y)

/-- A coordinate at which the words differ allows independent prescription of their hashes. -/
theorem eval_seed_pair_surjective {n m : ℕ} {x y : BinaryVector n} (h : x ≠ y) :
    Function.Surjective (evalSeedPair (m := m) x y) := by
  classical
  have ⟨j, hj⟩ : ∃ j, x j ≠ y j := by
    by_contra! he
    exact h (funext he)
  intro target
  let coeff : BinaryVector m := fun i => (target.2 i - target.1 i) / (y j - x j)
  refine ⟨(fun i => target.1 i - coeff i * x j,
    fun i k => if k = j then coeff i else 0), Prod.ext ?_ ?_⟩
  · funext i
    change target.1 i - coeff i * x j +
      (∑ k, (if k = j then coeff i else 0) * x k) = target.1 i
    simp [ite_mul]
  · funext i
    change target.1 i - coeff i * x j +
      (∑ k, (if k = j then coeff i else 0) * y k) = target.2 i
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have hc : coeff i * (y j - x j) = target.2 i - target.1 i := by
      exact div_mul_cancel₀ _ (sub_ne_zero.mpr hj.symm)
    rw [mul_sub] at hc
    calc
      _ = target.1 i + (coeff i * y j - coeff i * x j) := by ring
      _ = target.2 i := by rw [hc]; abel

/-- Average a real-valued statistic over the uniform law on a finite type. -/
noncomputable def uniformAverage {Ω : Type*} [Fintype Ω] (f : Ω → ℝ) : ℝ :=
  (∑ ω, f ω) / Fintype.card Ω

/-- The fraction of seeds for which a finite event holds. -/
noncomputable def uniformFraction {Ω : Type*} [Fintype Ω] (event : Ω → Prop) : ℝ :=
  open Classical in uniformAverage (fun ω => if event ω then 1 else 0)

/-- The average of a finite sum is the sum of its averages. -/
theorem uniform_average_sum {Ω ι : Type*} [Fintype Ω] (s : Finset ι) (f : ι → Ω → ℝ) :
    uniformAverage (fun ω => ∑ i ∈ s, f i ω) = ∑ i ∈ s, uniformAverage (f i) := by
  simp only [uniformAverage, ← Finset.sum_div]
  rw [Finset.sum_comm]

/-- An average preserves pointwise comparisons. -/
theorem uniform_average_mono {Ω : Type*} [Fintype Ω] {f g : Ω → ℝ}
    (h : ∀ ω, f ω ≤ g ω) : uniformAverage f ≤ uniformAverage g := by
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun ω _ => h ω) (Nat.cast_nonneg _)

/-- A constant factor may be taken outside the uniform average. -/
theorem uniform_average_mul {Ω : Type*} [Fintype Ω] (c : ℝ) (f : Ω → ℝ) :
    uniformAverage (fun ω => c * f ω) = c * uniformAverage f := by
  unfold uniformAverage
  rw [← Finset.mul_sum, mul_div_assoc]

/-- Uniform pushforward along a surjective additive map gives each target the same mass. -/
theorem uniform_fraction_add_hom {A B : Type*} [Fintype A] [Fintype B]
    [AddCommGroup A] [AddCommGroup B] (f : A →+ B) (hf : Function.Surjective f) (b : B) :
    uniformFraction (fun a => f a = b) = 1 / (Fintype.card B : ℝ) := by
  classical
  let fiber (y : B) := Finset.univ.filter (fun a : A => f a = y)
  have same (y : B) : (fiber y).card = (fiber b).card := by
    obtain ⟨c, hc⟩ := hf (b - y)
    apply Finset.card_bij' (fun a _ => c + a) (fun a _ => -c + a)
    · intro a ha
      have ha' : f a = y := (Finset.mem_filter.mp ha).2
      simp [fiber, map_add, hc, ha']
    · intro a ha
      have ha' : f a = b := (Finset.mem_filter.mp ha).2
      simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and, map_add, map_neg, hc, ha']
      abel
    · intro a _
      simp
    · intro a _
      simp
  have total : Fintype.card A = Fintype.card B * (fiber b).card := by
    calc
      Fintype.card A = ∑ y : B, (fiber y).card :=
        Finset.card_eq_sum_card_fiberwise (f := f) (fun _ _ => Finset.mem_univ _)
      _ = Fintype.card B * (fiber b).card := by simp [same]
  have hA : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos (α := A)
  have hB : (0 : ℝ) < Fintype.card B := by exact_mod_cast Fintype.card_pos (α := B)
  unfold uniformFraction uniformAverage
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  apply (div_eq_div_iff hA.ne' hB.ne').mpr
  simpa [fiber, mul_comm] using (congrArg (fun n : ℕ => (n : ℝ)) total).symm

/-- The mass of any prescribed hash output is the reciprocal of the number of hash buckets. -/
theorem affine_hash_fraction {n m : ℕ} (x : BinaryVector n) (b : BinaryVector m) :
    uniformFraction (fun s => affineHash s x = b) = ((2 : ℝ) ^ m)⁻¹ := by
  simpa [evalSeed, Fintype.card_fun, ZMod.card] using
    (uniform_fraction_add_hom (evalSeed x) (eval_seed_surjective x) b)

/-- The joint mass at two distinct words is the product of the two individual masses. -/
theorem affine_hash_pair_fraction {n m : ℕ} {x y : BinaryVector n} (h : x ≠ y)
    (a b : BinaryVector m) :
    uniformFraction (fun s => affineHash s x = a ∧ affineHash s y = b) =
      ((2 : ℝ) ^ m)⁻¹ * ((2 : ℝ) ^ m)⁻¹ := by
  have h₂ := uniform_fraction_add_hom (evalSeedPair x y) (eval_seed_pair_surjective h) (a, b)
  rw [Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_fin, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_ofNat, one_div, mul_inv] at h₂
  simpa only [evalSeedPair, evalSeed, AddMonoidHom.prod_apply, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
    Prod.mk.injEq] using h₂

/-- The zero bucket of a finite witness set under a given affine seed. -/
def zeroBucket {n m : ℕ} (S : Finset (BinaryVector n)) (s : AffineSeed n m) :
    Finset (BinaryVector n) := S.filter (fun x => affineHash s x = 0)

/-- The average of a sum of two real statistics is the sum of their averages. -/
private theorem average_add {Ω : Type*} [Fintype Ω] (f g : Ω → ℝ) :
    uniformAverage (fun ω => f ω + g ω) = uniformAverage f + uniformAverage g := by
  simp only [uniformAverage, Finset.sum_add_distrib, add_div]

/-- The average of a difference of two statistics is the difference of their averages. -/
private theorem average_sub {Ω : Type*} [Fintype Ω] (f g : Ω → ℝ) :
    uniformAverage (fun ω => f ω - g ω) = uniformAverage f - uniformAverage g := by
  simp only [uniformAverage, Finset.sum_sub_distrib, sub_div]

/-- A constant statistic on a nonempty finite space has that same average. -/
private theorem average_const {Ω : Type*} [Fintype Ω] [Nonempty Ω] (c : ℝ) :
    uniformAverage (fun _ : Ω => c) = c := by
  have h : (Fintype.card Ω : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [uniformAverage, nsmul_eq_mul, h]

/-- The average squared deviation of the zero-bucket size is at most its expected size. -/
theorem zero_bucket_variance_le {n m : ℕ} (S : Finset (BinaryVector n)) :
    uniformAverage (fun s : AffineSeed n m =>
      ((zeroBucket S s).card - (S.card : ℝ) / 2 ^ m) ^ 2) ≤ (S.card : ℝ) / 2 ^ m := by
  classical
  let p : ℝ := ((2 : ℝ) ^ m)⁻¹
  let hit (x : BinaryVector n) (s : AffineSeed n m) : ℝ :=
    @ite ℝ (affineHash s x = 0) (Classical.propDecidable _) 1 0
  have avg (x : BinaryVector n) : uniformAverage (hit x) = p := by
    simpa only [uniformFraction, hit, p] using affine_hash_fraction (m := m) x 0
  have pair (x y : BinaryVector n) (h : x ≠ y) :
      uniformAverage (fun s => hit x s * hit y s) = p * p := by
    convert affine_hash_pair_fraction h (m := m) 0 0 using 1
    unfold uniformFraction
    congr 1
    funext s
    by_cases hx : affineHash s x = 0 <;> by_cases hy : affineHash s y = 0 <;>
      simp [hit, hx, hy]
  have centered (x y : BinaryVector n) :
      uniformAverage (fun s => (hit x s - p) * (hit y s - p)) =
        (if x = y then p - p * p else 0) := by
    have expand (s : AffineSeed n m) :
        (hit x s - p) * (hit y s - p) =
          hit x s * hit y s - p * hit x s - p * hit y s + p * p := by ring
    simp only [expand, average_add, average_sub, uniform_average_mul, average_const, avg]
    split_ifs with h
    · subst y
      have idem (s : AffineSeed n m) : hit x s * hit x s = hit x s := by
        by_cases hh : affineHash s x = 0 <;> simp [hit, hh]
      simp only [idem, avg]
      ring
    · rw [pair x y h]
      ring
  have repr (s : AffineSeed n m) :
      ((zeroBucket S s).card : ℝ) - (S.card : ℝ) / 2 ^ m =
        ∑ x ∈ S, (hit x s - p) := by
    simp [zeroBucket, hit, p, Finset.sum_sub_distrib, nsmul_eq_mul,
      div_eq_mul_inv]
    calc
      _ = ∑ x ∈ S, if affineHash s x = 0 then (1 : ℝ) else 0 := by simp
      _ = _ := by
        apply Finset.sum_congr rfl
        intro x _
        by_cases h : affineHash s x = 0 <;> simp [h]
  simp only [repr]
  calc
    uniformAverage (fun s : AffineSeed n m => (∑ x ∈ S, (hit x s - p)) ^ 2) =
        ∑ x ∈ S, ∑ y ∈ S, uniformAverage (fun s => (hit x s - p) * (hit y s - p)) := by
      simp only [pow_two, Finset.sum_mul, Finset.mul_sum, uniform_average_sum, mul_comm]
    _ ≤ (S.card : ℝ) / 2 ^ m := by
      simp only [centered]
      calc
        (∑ x ∈ S, ∑ y ∈ S, if x = y then p - p * p else 0) =
            (S.card : ℝ) * (p - p * p) := by
          calc
            _ = ∑ _x ∈ S, (p - p * p) := by
              apply Finset.sum_congr rfl
              intro x hx
              simp [hx]
            _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (S.card : ℝ) / 2 ^ m := by
          rw [div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_left (sub_le_self _ (mul_self_nonneg p)) (by positivity)

/-- Chebyshev's bound for the zero-bucket count, valid at every positive error radius. -/
theorem zero_bucket_failure_le {n m : ℕ} (S : Finset (BinaryVector n)) (t : ℝ) (ht : 0 < t) :
    uniformFraction (fun s : AffineSeed n m =>
      t ≤ |(zeroBucket S s).card - (S.card : ℝ) / 2 ^ m|) ≤
      ((S.card : ℝ) / 2 ^ m) / t ^ 2 := by
  classical
  apply (le_div_iff₀ (sq_pos_of_pos ht)).mpr
  unfold uniformFraction
  rw [mul_comm, ← uniform_average_mul]
  refine (uniform_average_mono ?_).trans (zero_bucket_variance_le S)
  intro s
  split_ifs with h
  · rw [mul_one, ← sq_abs ((zeroBucket S s).card - (S.card : ℝ) / 2 ^ m)]
    nlinarith [abs_nonneg ((zeroBucket S s).card - (S.card : ℝ) / 2 ^ m)]
  · simpa using sq_nonneg ((zeroBucket S s).card - (S.card : ℝ) / 2 ^ m)

/-- A surjective additive map sends the uniform seed measure to the uniform target measure. -/
theorem uniform_fraction_preimage {A B : Type*} [Fintype A] [Fintype B]
    [AddCommGroup A] [AddCommGroup B] (f : A →+ B) (hf : Function.Surjective f)
    (event : B → Prop) : uniformFraction (fun a => event (f a)) = uniformFraction event := by
  classical
  have point {a : A} : (if event (f a) then (1 : ℝ) else 0) =
      ∑ b : B, if event b then (if f a = b then 1 else 0) else 0 := by
    calc
      _ = ∑ b : B, if b = f a then (if event b then (1 : ℝ) else 0) else 0 := by simp
      _ = _ := by
        apply Finset.sum_congr rfl
        intro b _
        by_cases h : b = f a <;> simp [h, eq_comm]
  unfold uniformFraction
  simp only [point, uniform_average_sum]
  trans ∑ b : B, (if event b then 1 else 0) / (Fintype.card B : ℝ)
  · apply Finset.sum_congr rfl
    intro b _
    by_cases h : event b
    · simpa only [ite_eq_left h, uniformFraction] using uniform_fraction_add_hom f hf b
    · simp [h, uniformAverage]
  · simp only [← Finset.sum_div, uniformAverage]

/-- The uniform probability of a finite union is bounded by the sum of its event probabilities. -/
theorem uniform_fraction_exists_le {Ω ι : Type*} [Fintype Ω] [Fintype ι]
    (event : ι → Ω → Prop) :
    uniformFraction (fun ω => ∃ i, event i ω) ≤ ∑ i, uniformFraction (event i) := by
  classical
  unfold uniformFraction
  rw [← uniform_average_sum]
  apply uniform_average_mono
  intro ω
  by_cases hh : ∃ i, event i ω
  · obtain ⟨i, hi⟩ := hh
    calc
      _ = (1 : ℝ) := ite_eq_left ⟨i, hi⟩
      _ = (if event i ω then 1 else 0) := (ite_eq_left hi).symm
      _ ≤ _ := Finset.single_le_sum (f := fun j => if event j ω then (1 : ℝ) else 0)
        (fun j _ => by split_ifs <;> norm_num) (Finset.mem_univ i)
  · rw [ite_eq_right hh]
    exact Finset.sum_nonneg (fun j _ => by split_ifs <;> norm_num)

end Qatlib.Concepts.CountingClasses
