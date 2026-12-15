/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Query.Classes.CountingClasses.CountingClasses.AffineBuckets
public import Qatlib.Concepts.Query.Classes.CountingClasses.CountingClasses.ClockedVerifiers
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.List.OfFn

/-!
# Approximate counting with affine buckets and threshold queries

For a set of accepted binary words, query whether each affine zero bucket contains at least
`k` distinct witnesses, for each `k` up to twice the cutoff. Return the rescaled bucket size
at the first unsaturated level. Each query has a witness consisting of `k` distinct accepted
words whose hashes vanish. One random affine matrix and offset supply all hash widths.

This gives a finite oracle reduction for randomized approximate counting, as studied in
[Stockmeyer1985]. The interface counts each threshold query and its size separately. The
algorithm here is expressed over typed queries and its failure bound uses inverse failure
probability. Compilation to a finite-control bit program and logarithmic-confidence
amplification are separate from the finite reduction.

[On Approximation Algorithms for #P](https://doi.org/10.1137/0214060)
-/

@[expose] public section

namespace Qatlib.Concepts.CountingClasses

open scoped BigOperators

/-- Retain the leading rows of a square seed to obtain the hash at a shorter width. -/
def restrictSeed {n : ℕ} (m : Fin (n + 1)) : AffineSeed n n →+ AffineSeed n m where
  toFun s := (fun i => s.1 ⟨i, by omega⟩, fun i => s.2 ⟨i, by omega⟩)
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Every short seed extends to a square seed by using zero rows after the prefix. -/
theorem restrict_seed_surjective {n : ℕ} (m : Fin (n + 1)) :
    Function.Surjective (restrictSeed m) := by
  intro s
  refine ⟨(fun i => if h : i.val < m.val then s.1 ⟨i, h⟩ else 0,
    fun i => if h : i.val < m.val then s.2 ⟨i, h⟩ else 0), Prod.ext ?_ ?_⟩
  · funext i
    simp [restrictSeed]
  · funext i j
    simp [restrictSeed]

/-- A threshold query contains the affine seed, its output width, and a witness threshold. -/
structure BucketQuery (n : ℕ) where
  width : Fin (n + 1)
  seed : AffineSeed n width
  threshold : ℕ

/-- A yes certificate consists of distinct accepted witnesses in the requested bucket. -/
def BucketQuery.HasCertificate {n : ℕ} (q : BucketQuery n) (S : Finset (BinaryVector n)) : Prop :=
  ∃ w : Fin q.threshold ↪ BinaryVector n, ∀ i, w i ∈ S ∧ affineHash q.seed (w i) = 0

/-- Check a candidate certificate by testing every witness and comparing every pair for equality. -/
def BucketQuery.check {n : ℕ} (q : BucketQuery n) (accepts : BinaryVector n → Bool)
    (w : Fin q.threshold → BinaryVector n) : Bool :=
  decide (∀ i, accepts (w i) = true ∧ affineHash q.seed (w i) = 0) &&
    decide (∀ i j, w i = w j → i = j)

/-- Threshold certificates express precisely that the zero bucket has enough witnesses. -/
theorem bucket_certificate_iff {n : ℕ} (q : BucketQuery n) (S : Finset (BinaryVector n)) :
    q.HasCertificate S ↔ q.threshold ≤ (zeroBucket S q.seed).card := by
  classical
  constructor
  · rintro ⟨w, hw⟩
    let lift : Fin q.threshold ↪ ↥(zeroBucket S q.seed) :=
      ⟨fun i => ⟨w i, Finset.mem_filter.mpr (hw i)⟩,
        fun i j h => w.injective (congrArg Subtype.val h)⟩
    simpa using Fintype.card_le_of_injective lift lift.injective
  · intro h
    let e := Fintype.equivFin ↥(zeroBucket S q.seed)
    have h' : q.threshold ≤ Fintype.card ↥(zeroBucket S q.seed) := by simpa using h
    let w (i : Fin q.threshold) := e.symm (Fin.castLE h' i)
    exact ⟨⟨fun i => (w i).val, fun _ _ hij =>
      Fin.castLE_injective h' (e.symm.injective (Subtype.ext hij))⟩,
      fun i => Finset.mem_filter.mp (w i).property⟩

/-- The number of positive answers to thresholds `1` through `cap` at one hash width. -/
def cappedBucket {n : ℕ} (ask : BucketQuery n → Bool) (cap : ℕ) (s : AffineSeed n n)
    (m : Fin (n + 1)) : ℕ :=
  ((Finset.range cap).filter fun k => ask ⟨m, restrictSeed m s, k + 1⟩ = true).card

/-- Correct threshold answers return the bucket size truncated to the cap. -/
theorem capped_bucket_eq_min {n : ℕ} (S : Finset (BinaryVector n)) (ask : BucketQuery n → Bool)
    (hask : ∀ q, ask q = true ↔ q.HasCertificate S) (cap : ℕ) (s : AffineSeed n n)
    (m : Fin (n + 1)) :
    cappedBucket ask cap s m = min cap (zeroBucket S (restrictSeed m s)).card := by
  unfold cappedBucket
  rw [← Finset.card_range (min cap (zeroBucket S (restrictSeed m s)).card)]
  congr 1
  ext k
  simp only [Finset.mem_filter, Finset.mem_range, hask, bucket_certificate_iff, lt_min_iff]
  omega

/-- The capped counts are stored once so the output calculation reuses the query answers. -/
def measuredBuckets {n : ℕ} (ask : BucketQuery n → Bool) (cap : ℕ) (s : AffineSeed n n) :
    Vector ℕ (n + 1) := Vector.ofFn (cappedBucket ask cap s)

/-- The levels at which the cap is strictly greater than the stored count. -/
def sparseLevels {n : ℕ} (cap : ℕ) (counts : Vector ℕ (n + 1)) : Finset (Fin (n + 1)) :=
  Finset.univ.filter (fun m => counts[m.val] < cap)

/-- Rescale the first unsaturated bucket; return zero if every bucket is saturated. -/
def estimateCount {n : ℕ} (ask : BucketQuery n → Bool) (cap : ℕ) (s : AffineSeed n n) : ℕ :=
  let counts := measuredBuckets ask cap s
  let levels := sparseLevels cap counts
  if h : levels.Nonempty then
    let m := levels.min' h
    2 ^ m.val * counts[m.val]
  else 0

/-- The complete nonadaptive query schedule, with one request per level and threshold. -/
def querySchedule {n : ℕ} (cap : ℕ) (s : AffineSeed n n) : List (BucketQuery n) :=
  (List.ofFn fun m : Fin (n + 1) =>
    (List.range cap).map fun k => (⟨m, restrictSeed m s, k + 1⟩ : BucketQuery n)).flatten

/-- There are exactly `(n + 1) * cap` requests in the nonadaptive schedule. -/
theorem query_schedule_length {n : ℕ} (cap : ℕ) (s : AffineSeed n n) :
    (querySchedule cap s).length = (n + 1) * cap := by
  simp [querySchedule, List.map_ofFn, Function.comp_def, List.ofFn_const, Nat.add_mul, Nat.add_comm]

/-- The encoding has unary headers followed by offset bits and a row-major matrix. -/
def BucketQuery.encode {n : ℕ} (q : BucketQuery n) : List Bool :=
  List.replicate q.width.val true ++ [false] ++
    List.replicate q.threshold true ++ [false] ++
    List.ofFn (fun i => decide (q.seed.1 i = 1)) ++
    (List.ofFn (fun i : Fin q.width.val =>
      List.ofFn (fun j : Fin n => decide (q.seed.2 i j = 1)))).flatten

/-- Length of a query using unary width and threshold headers and raw offset and matrix bits. -/
def BucketQuery.bitLength {n : ℕ} (q : BucketQuery n) : ℕ :=
  (q.width.val + 1) + (q.threshold + 1) + q.width.val * (n + 1)

/-- The query's bit bill equals the length of its concrete serialization. -/
theorem bucket_query_encode_length {n : ℕ} (q : BucketQuery n) :
    q.encode.length = q.bitLength := by
  simp [BucketQuery.encode, BucketQuery.bitLength, List.map_ofFn, Function.comp_def,
    List.ofFn_const, Nat.mul_add, Nat.add_assoc, Nat.add_left_comm,
    Nat.add_comm]

/-- The query bill includes its full bit length as well as the call itself. -/
theorem scheduled_query_bit_length_le {n : ℕ} (cap : ℕ) (s : AffineSeed n n)
    {q : BucketQuery n} (h : q ∈ querySchedule cap s) :
    q.bitLength + 1 ≤ (n + 1) * (n + 1) + cap + 2 := by
  unfold querySchedule at h
  obtain ⟨l, hl, hq⟩ := List.mem_flatten.mp h
  obtain ⟨m, rfl⟩ := List.mem_ofFn.mp hl
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hq
  have hk' := List.mem_range.mp hk
  have hm : m.val ≤ n := by omega
  have hp := Nat.mul_le_mul_right (n + 1) hm
  simp only [BucketQuery.bitLength]
  rw [Nat.add_mul]
  omega

/-- The zero-width bucket contains every witness. -/
theorem zero_bucket_zero_width {n : ℕ} (S : Finset (BinaryVector n)) (s : AffineSeed n 0) :
    zeroBucket S s = S := by
  have h (x : BinaryVector n) : affineHash s x = 0 := Subsingleton.elim _ _
  simp [zeroBucket, h]

/-- The estimator has relative error `ε` whenever every scale has the prescribed bucket accuracy. -/
theorem estimate_count_accurate {n : ℕ} (S : Finset (BinaryVector n)) (ask : BucketQuery n → Bool)
    (hask : ∀ q, ask q = true ↔ q.HasCertificate S) (K : ℕ) (hK : 0 < K)
    (ε : ℝ) (hε : 0 < ε) (hε' : ε ≤ 1) (s : AffineSeed n n)
    (good : ∀ m : Fin (n + 1),
      |(zeroBucket S (restrictSeed m s)).card - (S.card : ℝ) / 2 ^ m.val| <
        (ε / 2) * max ((S.card : ℝ) / 2 ^ m.val) K) :
    |(estimateCount ask (2 * K) s : ℝ) - S.card| ≤ ε * S.card := by
  let μ (m : Fin (n + 1)) : ℝ := (S.card : ℝ) / 2 ^ m.val
  let C (m : Fin (n + 1)) := (zeroBucket S (restrictSeed m s)).card
  let counts := measuredBuckets ask (2 * K) s
  let levels := sparseLevels (2 * K) counts
  have mem (m : Fin (n + 1)) : m ∈ levels ↔ C m < 2 * K := by
    simp [levels, sparseLevels, counts, measuredBuckets, capped_bucket_eq_min S ask hask, C,
      min_lt_iff]
  have hKR : (0 : ℝ) < K := by exact_mod_cast hK
  have sparse (m : Fin (n + 1)) (hm : μ m ≤ K) : m ∈ levels := by
    have h := (abs_lt.mp (good m)).2
    change (C m : ℝ) - μ m < (ε / 2) * max (μ m) K at h
    rw [max_eq_right hm] at h
    have hb : (C m : ℝ) < 2 * (K : ℝ) := by nlinarith
    exact (mem m).mpr (by exact_mod_cast hb)
  have last_small : μ (Fin.last n) ≤ K := by
    change (S.card : ℝ) / 2 ^ n ≤ K
    have hn : S.card ≤ 2 ^ n := by
      simpa [Fintype.card_fun, ZMod.card] using Finset.card_le_univ S
    have hn' : (S.card : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast hn
    have hk1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
    exact (div_le_one (by positivity : (0 : ℝ) < 2 ^ n)).mpr hn' |>.trans hk1
  have hne : levels.Nonempty := ⟨Fin.last n, sparse _ last_small⟩
  let m := levels.min' hne
  have hm : C m < 2 * K := (mem m).mp (Finset.min'_mem levels hne)
  have value : estimateCount ask (2 * K) s = 2 ^ m.val * C m := by
    unfold estimateCount
    rw [dite_eq_left hne]
    change 2 ^ m.val * counts[m.val] = 2 ^ m.val * C m
    simp [counts, measuredBuckets, capped_bucket_eq_min S ask hask, C, min_eq_right hm.le]
  by_cases h0 : m.val = 0
  · have hz : m = 0 := Fin.ext h0
    have hc : C m = S.card := by
      rw [hz]
      exact congrArg Finset.card (zero_bucket_zero_width S _)
    rw [value, h0, pow_zero, one_mul, hc]
    simp [mul_nonneg hε.le (Nat.cast_nonneg S.card)]
  · let prev : Fin (n + 1) := ⟨m.val - 1, by omega⟩
    have hnmem : prev ∉ levels := by
      intro hp
      have hmin := Finset.min'_le levels prev hp
      change m.val ≤ m.val - 1 at hmin
      omega
    have hprev : (K : ℝ) < μ prev := lt_of_not_ge (fun h => hnmem (sparse prev h))
    have hs : m.val = prev.val + 1 := by change m.val = m.val - 1 + 1; omega
    have htwo : (0 : ℝ) < 2 := by norm_num
    have hpow : (0 : ℝ) < (2 : ℝ) ^ prev.val := pow_pos htwo _
    have hp : μ prev = 2 * μ m := by
      change (S.card : ℝ) / 2 ^ prev.val = 2 * ((S.card : ℝ) / 2 ^ m.val)
      rw [hs, pow_succ, ← mul_div_assoc]
      apply (eq_div_iff (mul_ne_zero hpow.ne' htwo.ne')).mpr
      rw [← mul_assoc, div_mul_cancel₀ _ hpow.ne', mul_comm]
    have hpos : (0 : ℝ) < 2 ^ m.val := pow_pos htwo _
    have hmμ : 0 ≤ μ m := div_nonneg (Nat.cast_nonneg _) hpos.le
    rw [hp] at hprev
    have hmax : max (μ m) K ≤ 2 * μ m :=
      max_le (by linarith) hprev.le
    have hgood := good m
    change |(C m : ℝ) - μ m| < (ε / 2) * max (μ m) K at hgood
    have hrel : |(C m : ℝ) - μ m| ≤ ε * μ m := by
      refine hgood.le.trans ?_
      linarith [mul_le_mul_of_nonneg_left hmax (show 0 ≤ ε / 2 by positivity)]
    have hx : (2 : ℝ) ^ m.val * μ m = S.card := by
      change (2 : ℝ) ^ m.val * ((S.card : ℝ) / 2 ^ m.val) = S.card
      rw [mul_comm, div_mul_cancel₀ _ hpos.ne']
    rw [value, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ← hx, ← mul_sub, abs_mul,
      abs_of_pos hpos]
    calc
      (2 : ℝ) ^ m.val * |(C m : ℝ) - μ m| ≤ 2 ^ m.val * (ε * μ m) :=
        mul_le_mul_of_nonneg_left hrel hpos.le
      _ = ε * (2 ^ m.val * μ m) := by ring

/-- The affine-bucket estimator has multiplicative error at most `ε` except on a fraction
of seeds at most `(n + 1) / ((ε / 2)^2 * K)`, using `2*K*(n+1)` threshold queries. -/
theorem stockmeyer_threshold_estimate {n : ℕ} (S : Finset (BinaryVector n))
    (ask : BucketQuery n → Bool) (hask : ∀ q, ask q = true ↔ q.HasCertificate S)
    (K : ℕ) (hK : 0 < K) (ε : ℝ) (hε : 0 < ε) (hε' : ε ≤ 1) :
    uniformFraction (fun s : AffineSeed n n =>
      ε * S.card < |(estimateCount ask (2 * K) s : ℝ) - S.card|) ≤
      (n + 1 : ℝ) / ((ε / 2) ^ 2 * K) := by
  classical
  let bad (m : Fin (n + 1)) (s : AffineSeed n m) : Prop :=
    let μ : ℝ := (S.card : ℝ) / 2 ^ m.val
    (ε / 2) * max μ K ≤ |(zeroBucket S s).card - μ|
  have subset : ∀ s : AffineSeed n n,
      ε * S.card < |(estimateCount ask (2 * K) s : ℝ) - S.card| →
        ∃ m : Fin (n + 1), bad m (restrictSeed m s) := by
    intro s hs
    by_contra! h
    exact hs.not_ge (estimate_count_accurate S ask hask K hK ε hε hε' s
      (fun m => lt_of_not_ge (h m)))
  have hKR : (0 : ℝ) < K := by exact_mod_cast hK
  have hα : 0 < ε / 2 := by positivity
  have bound (m : Fin (n + 1)) :
      uniformFraction (fun s => bad m (restrictSeed m s)) ≤ 1 / ((ε / 2) ^ 2 * K) := by
    rw [uniform_fraction_preimage (restrictSeed m) (restrict_seed_surjective m)]
    let μ : ℝ := (S.card : ℝ) / 2 ^ m.val
    let a := max μ (K : ℝ)
    have ha : 0 < a := lt_of_lt_of_le hKR (le_max_right _ _)
    have hc : 0 ≤ μ := by dsimp [μ]; positivity
    refine (zero_bucket_failure_le S ((ε / 2) * a) (mul_pos hα ha)).trans ?_
    change μ / ((ε / 2) * a) ^ 2 ≤ 1 / ((ε / 2) ^ 2 * K)
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    have hprod : (K : ℝ) * μ ≤ a ^ 2 := by
        rw [pow_two]
        exact mul_le_mul (le_max_right _ _) (le_max_left _ _) hc ha.le
    calc
      _ = ((K : ℝ) * μ) * (ε / 2) ^ 2 := by ring
      _ ≤ a ^ 2 * (ε / 2) ^ 2 := mul_le_mul_of_nonneg_right hprod (sq_nonneg _)
      _ = _ := by ring
  calc
    _ ≤ uniformFraction (fun s : AffineSeed n n => ∃ m, bad m (restrictSeed m s)) := by
      apply uniform_average_mono
      intro s
      by_cases hs : ε * S.card < |(estimateCount ask (2 * K) s : ℝ) - S.card|
      · simp [hs, subset s hs]
      · simp [hs]; split_ifs <;> norm_num
    _ ≤ ∑ m : Fin (n + 1), uniformFraction (fun s => bad m (restrictSeed m s)) :=
      uniform_fraction_exists_le _
    _ ≤ (n + 1 : ℝ) / ((ε / 2) ^ 2 * K) := by
      calc
        _ ≤ ∑ _m : Fin (n + 1), (1 : ℝ) / ((ε / 2) ^ 2 * K) :=
          Finset.sum_le_sum (fun m _ => bound m)
        _ = _ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            Nat.cast_add, Nat.cast_one, ← mul_div_assoc, mul_one]

/-- A cap chosen from the input width, relative precision and failure allowance suffices. -/
theorem stockmeyer_failure_at_most {n : ℕ} (S : Finset (BinaryVector n))
    (ask : BucketQuery n → Bool) (hask : ∀ q, ask q = true ↔ q.HasCertificate S)
    (K : ℕ) (hK : 0 < K) (ε δ : ℝ) (hε : 0 < ε) (hε' : ε ≤ 1)
    (budget : (n + 1 : ℝ) ≤ δ * ((ε / 2) ^ 2 * K)) :
    uniformFraction (fun s : AffineSeed n n =>
      ε * S.card < |(estimateCount ask (2 * K) s : ℝ) - S.card|) ≤ δ := by
  have hKR : (0 : ℝ) < K := by exact_mod_cast hK
  exact (stockmeyer_threshold_estimate S ask hask K hK ε hε hε').trans
    ((div_le_iff₀ (by positivity)).mpr budget)

/-- A cutoff polynomial in the width and the two inverse accuracy parameters. -/
def countingCutoff (n precision confidence : ℕ) : ℕ :=
  4 * (n + 1) * precision ^ 2 * confidence

/-- A single square bit seed gives error `1/precision` and failure at most `1/confidence`,
with an explicit query schedule polynomial in these inverse parameters and the witness width. -/
theorem stockmeyer_inverse_parameters {n : ℕ} (S : Finset (BinaryVector n))
    (ask : BucketQuery n → Bool) (hask : ∀ q, ask q = true ↔ q.HasCertificate S)
    (p d : ℕ) (hp : 0 < p) (hd : 0 < d) :
    uniformFraction (fun s : AffineSeed n n =>
      (1 / (p : ℝ)) * S.card <
        |(estimateCount ask (2 * countingCutoff n p d) s : ℝ) - S.card|) ≤ 1 / (d : ℝ) := by
  have hpR : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  apply stockmeyer_failure_at_most S ask hask _ (by unfold countingCutoff; positivity)
  · positivity
  · exact (div_le_one (by positivity : (0 : ℝ) < p)).mpr hpR
  · suffices (n + 1 : ℝ) = (1 / (d : ℝ)) * ((1 / (p : ℝ) / 2) ^ 2 *
        (countingCutoff n p d : ℝ)) from this.le
    push_cast [countingCutoff]
    field_simp
    ring

/-- Read a Boolean as the corresponding element of the two-element field. -/
def bitFieldEquiv : Bool ≃ ZMod 2 where
  toFun b := if b then 1 else 0
  invFun a := decide (a = 1)
  left_inv := by decide
  right_inv := by decide

/-- Transport the accepted bit tapes to the domain of the affine hash without changing counts. -/
def Verifier.binaryWitnesses (v : Verifier) (oracle : List Bool → Bool) (x : List Bool) :
    Finset (BinaryVector (v.width.atLength x.length)) :=
  (v.witnesses oracle x).map (Equiv.piCongrRight fun _ => bitFieldEquiv).toEmbedding

/-- The hash representation preserves the number of distinct accepted witnesses. -/
theorem binary_witnesses_card (v : Verifier) (oracle : List Bool → Bool) (x : List Bool) :
    (v.binaryWitnesses oracle x).card = v.count oracle x := by
  simp [Verifier.binaryWitnesses, Verifier.count]

/-- Checking a field word requires only the verifier run on the corresponding bit tape. -/
theorem mem_binary_witnesses_iff (v : Verifier) (oracle : List Bool → Bool) (x : List Bool)
    (w : BinaryVector (v.width.atLength x.length)) :
    w ∈ v.binaryWitnesses oracle x ↔
      v.accepts oracle x (List.ofFn fun i => bitFieldEquiv.symm (w i)) = true := by
  simp [Verifier.binaryWitnesses, Verifier.witnesses, Finset.mem_map_equiv, Equiv.piCongrRight]
  apply congrArg (fun bits => v.accepts oracle x (List.ofFn bits))
  exact funext (fun i => Pi.map_apply _ w i)

/-- One threshold language for a fixed verifier, taking the original input as query data. -/
def Verifier.ThresholdLanguage (v : Verifier) (oracle : List Bool → Bool) (x : List Bool)
    (q : BucketQuery (v.width.atLength x.length)) : Prop :=
  q.HasCertificate (v.binaryWitnesses oracle x)

/-- The threshold language has certificates checked by finitely many verifier runs, affine
hash evaluations and equality comparisons on the supplied words. -/
theorem threshold_language_iff_check (v : Verifier) (oracle : List Bool → Bool) (x : List Bool)
    (q : BucketQuery (v.width.atLength x.length)) :
    v.ThresholdLanguage oracle x q ↔
      ∃ w : Fin q.threshold → BinaryVector (v.width.atLength x.length),
        q.check (fun z => v.accepts oracle x (List.ofFn fun i => bitFieldEquiv.symm (z i))) w = true := by
  simp only [Verifier.ThresholdLanguage, BucketQuery.HasCertificate, BucketQuery.check,
    Bool.and_eq_true, decide_eq_true_eq, mem_binary_witnesses_iff]
  constructor
  · rintro ⟨w, hw⟩
    exact ⟨w, hw, fun _ _ h => w.injective h⟩
  · rintro ⟨w, hw, hi⟩
    exact ⟨⟨w, fun i j h => hi i j h⟩, hw⟩

/-- The characteristic oracle of the threshold language, with the verifier fixed across inputs. -/
noncomputable def Verifier.thresholdOracle (v : Verifier) (oracle : List Bool → Bool)
    (x : List Bool) (q : BucketQuery (v.width.atLength x.length)) : Bool :=
  open Classical in decide (v.ThresholdLanguage oracle x q)

/-- The threshold oracle returns true exactly on queries having distinct accepted witnesses. -/
theorem threshold_oracle_spec (v : Verifier) (oracle : List Bool → Bool) (x : List Bool)
    (q : BucketQuery (v.width.atLength x.length)) :
    v.thresholdOracle oracle x q = true ↔ q.HasCertificate (v.binaryWitnesses oracle x) := by
  unfold Verifier.thresholdOracle Verifier.ThresholdLanguage
  exact Iff.of_eq (@decide_eq_true_eq _ (Classical.propDecidable _))

/-- The threshold-query estimator approximates the exact count of the clocked verifier. -/
theorem stockmeyer_verifier_count (v : Verifier) (oracle : List Bool → Bool) (x : List Bool)
    (ask : BucketQuery (v.width.atLength x.length) → Bool)
    (hask : ∀ q, ask q = true ↔ q.HasCertificate (v.binaryWitnesses oracle x))
    (K : ℕ) (hK : 0 < K) (ε δ : ℝ) (hε : 0 < ε) (hε' : ε ≤ 1)
    (budget : (v.width.atLength x.length + 1 : ℝ) ≤ δ * ((ε / 2) ^ 2 * K)) :
    uniformFraction (fun s =>
      ε * v.count oracle x < |(estimateCount ask (2 * K) s : ℝ) - v.count oracle x|) ≤ δ := by
  simpa only [binary_witnesses_card] using
    stockmeyer_failure_at_most (v.binaryWitnesses oracle x) ask hask K hK ε δ hε hε' budget

/-- A fixed verifier's threshold language suffices for all inputs and inverse precision parameters. -/
theorem stockmeyer_uniform_verifier (v : Verifier) (oracle : List Bool → Bool) (p d : ℕ)
    (hp : 0 < p) (hd : 0 < d) (x : List Bool) :
    uniformFraction (fun s =>
      (1 / (p : ℝ)) * v.count oracle x <
        |(estimateCount (v.thresholdOracle oracle x)
          (2 * countingCutoff (v.width.atLength x.length) p d) s : ℝ) - v.count oracle x|) ≤
      1 / (d : ℝ) := by
  simpa only [binary_witnesses_card] using
    stockmeyer_inverse_parameters (v.binaryWitnesses oracle x) (v.thresholdOracle oracle x)
      (threshold_oracle_spec v oracle x) p d hp hd

end Qatlib.Concepts.CountingClasses
