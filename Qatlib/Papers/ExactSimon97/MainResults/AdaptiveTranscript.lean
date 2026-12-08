/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ExactSimon97.MainResults.TranscriptCount
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Logic.Equiv.Sum

/-!
# Adaptive Simon oracle transcripts and their fibers

[BrassardHoyer1997], Theorem 9, [arXiv](https://arxiv.org/abs/quant-ph/9704027v1).
A fixed coin tape selects a query tree whose next address depends on the actual
prefix of multi-bit replies. Replaying any candidate prefix is equivalent to
the corresponding pointwise constraints on the oracle. For distinct queries
and replies, every compatible nonzero period has the same positive number of
oracle completions. A fiber decomposition counts clean executions of the
randomized tree, retaining any predicate of the tape, replies and hidden period.
-/

@[expose] public section

set_option autoImplicit false

namespace Qatlib.Papers.ExactSimon97.MainResults.Adaptive

open Qatlib.Papers.ExactSimon97.MainResults
open Qatlib.Papers.ExactSimon97.MainResults.TranscriptCount
open scoped BigOperators

/-- Answer words in the promise with exactly one label per two-element coset. -/
abbrev Answer (n : ℕ) := BoolVec (n - 1)

/-- At depth `j`, the next address is a function of the `j) earlier replies. -/
abbrev QueryTree (n : ℕ) := (j : ℕ) → (Fin j → Answer n) → BoolVec n

/-- A finite-query decision program with a coin tape and a data-dependent tree. -/
structure Machine (Coin : Type*) (n k : ℕ) where
  tree : Coin → QueryTree n
  output : Coin → (Fin k → Answer n) → Bool

/-- The actual sequence of replies produced by an oracle in the first `j` calls. -/
def runPrefix {n : ℕ} (tree : QueryTree n) (oracle : BoolVec n → Answer n) :
    (j : ℕ) → Fin j → Answer n
  | 0 => Fin.elim0
  | j + 1 =>
      let prior := runPrefix tree oracle j
      Fin.snoc prior (oracle (tree j prior))

/-- The address reached at an index of a prescribed reply sequence. -/
def addressFromReplies {n k : ℕ} (tree : QueryTree n) (replies : Fin k → Answer n)
    (i : Fin k) : BoolVec n :=
  tree i (fun j => replies ⟨j, j.isLt.trans i.isLt⟩)

/-- The sequence of addresses depends only on the earlier replies of its own prefix. -/
theorem run_prefix_eq_iff {n k : ℕ} (tree : QueryTree n) (oracle : BoolVec n → Answer n)
    (y : Fin k → Answer n) :
    runPrefix tree oracle k = y ↔ ∀ i, oracle (addressFromReplies tree y i) = y i := by
  induction k with
  | zero =>
    constructor
    · exact fun _ i => Fin.elim0 i
    · intro _
      funext i
      exact Fin.elim0 i
  | succ k ih =>
    let pre := Fin.init y
    have hcast (i : Fin k) : addressFromReplies tree y i.castSucc = addressFromReplies tree pre i :=
      rfl
    have hlast : addressFromReplies tree y (Fin.last k) = tree k pre := rfl
    constructor
    · intro h i
      have hp : runPrefix tree oracle k = pre := by
        simpa only [runPrefix, Fin.init_snoc] using congrArg Fin.init h
      refine Fin.lastCases ?_ (fun j => ?_) i
      · have hb := congrFun h (Fin.last k)
        rw [runPrefix, Fin.snoc_last, hp] at hb
        rwa [hlast]
      · rw [hcast]
        exact (ih pre).1 hp j
    · intro h
      have hp : runPrefix tree oracle k = pre :=
        (ih pre).2 (fun i => by simpa only [hcast, pre, Fin.init_def] using h i.castSucc)
      have hb := h (Fin.last k)
      rw [hlast] at hb
      rw [runPrefix, hp, hb, Fin.snoc_init_self]

/-- Nonzero candidate masks. -/
abbrev Period (n : ℕ) := {s : BoolVec n // s ≠ 0}

/-- Multi-bit oracle functions hiding the span of a mask exactly. -/
abbrev Labeling {n : ℕ} (s : BoolVec n) :=
  {f : BoolVec n → Answer n // FulfillsPromise f (spanFinset ({s} : Finset (BoolVec n)))}

/-- Each oracle is paired with its unique nonzero mask. The finite uniform
experiment samples the coin tape independently of this tagged oracle. -/
abbrev HiddenOracle (n : ℕ) := Σ s : Period n, Labeling s.val

/-- Uniform sample space for a finite coin tape and a Simon oracle. -/
abbrev Experiment (Coin : Type*) (n : ℕ) := Coin × HiddenOracle n

/-- An exact multi-bit oracle determines its nonzero mask from its collision relation. -/
theorem nonzero_period_unique {n : ℕ} {s t : Period n} (f : BoolVec n → Answer n)
    (hs : FulfillsPromise f (spanFinset ({s.val} : Finset (BoolVec n))))
    (ht : FulfillsPromise f (spanFinset ({t.val} : Finset (BoolVec n)))) : s = t := by
  have h := (collision_iff_secret f s.val hs s.val 0).2 (Or.inr (sub_zero _))
  rcases (collision_iff_secret f t.val ht s.val 0).1 h with hn | he
  · exact (s.property ((sub_zero _).symm.trans hn)).elim
  · exact Subtype.ext ((sub_zero _).symm.trans he)

/-- Forgetting the mask tag is a bijection to the set of source promise oracles. -/
noncomputable def untaggedOracleEquiv (n : ℕ) :
    HiddenOracle n ≃ {f : BoolVec n → Answer n //
      ∃ s : Period n, FulfillsPromise f (spanFinset ({s.val} : Finset (BoolVec n)))} := by
  refine Equiv.ofBijective (fun o => ⟨o.2.val, o.1, o.2.property⟩) ⟨?_, ?_⟩
  · rintro ⟨s, f⟩ ⟨t, g⟩ h
    have hfg : f.val = g.val := congrArg Subtype.val h
    have hsame : s = t := nonzero_period_unique f.val f.property (hfg.symm ▸ g.property)
    subst t
    have he : f = g := Subtype.ext hfg
    subst g
    rfl
  · rintro ⟨f, ⟨s, hf⟩⟩
    exact ⟨⟨s, ⟨f, hf⟩⟩, rfl⟩

/-- All pairwise address differences along a prescribed prefix, including its diagonal. -/
noncomputable def forbidden {n k : ℕ} (x : Fin k → BoolVec n) : Finset (BoolVec n) := by
  classical
  exact xorDiff (Finset.univ.image x)

/-- Membership in the excluded set is witnessed by two query indices. -/
theorem mem_forbidden_iff {n k : ℕ} (x : Fin k → BoolVec n) (s : BoolVec n) :
    s ∈ forbidden x ↔ ∃ i j, x i - x j = s := by
  classical
  unfold forbidden xorDiff
  constructor
  · intro h
    obtain ⟨p, hp, hdiff⟩ := Finset.mem_image.mp h
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (Finset.mem_product.mp hp).1
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (Finset.mem_product.mp hp).2
    exact ⟨i, j, (congrArg₂ (· - ·) hi hj).trans hdiff⟩
  · rintro ⟨i, j, h⟩
    exact Finset.mem_image.mpr ⟨(x i, x j), Finset.mem_product.mpr
      ⟨Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩,
        Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩⟩, h⟩

/-- A nonempty prefix excludes the zero mask through a diagonal difference. -/
theorem zero_mem_forbidden {n k : ℕ} (hk : 0 < k) (x : Fin k → BoolVec n) :
    0 ∈ forbidden x :=
  (mem_forbidden_iff x 0).2 ⟨⟨0, hk⟩, ⟨0, hk⟩, sub_self _⟩

/-- A path of length `k` excludes at most `k²` masks including zero. -/
theorem forbidden_card_le {n k : ℕ} (x : Fin k → BoolVec n) : (forbidden x).card ≤ k * k := by
  classical
  have hx : (Finset.univ.image x).card ≤ k := by
    simpa using (Finset.card_image_le (s := (Finset.univ : Finset (Fin k))) (f := x))
  exact (xorDiff_card_le _).trans (Nat.mul_le_mul hx hx)

/-- The number of binary words of the indicated length. -/
theorem word_card (n : ℕ) : Nat.card (BoolVec n) = 2 ^ n := by
  rw [Nat.card_eq_fintype_card, Fintype.card_pi_const, ZMod.card]

/-- A fixed prefix under a fixed coin tape imposes precisely the transcript constraints. -/
def prefixFiberEquiv {n k : ℕ} (tree : QueryTree n) (s : BoolVec n)
    (y : Fin k → Answer n) :
    {f : Labeling s // runPrefix tree f.val k = y} ≃
      CompatibleOracle s (addressFromReplies tree y) y where
  toFun z := ⟨z.val.val, z.val.property, (run_prefix_eq_iff tree z.val.val y).1 z.property⟩
  invFun z := ⟨⟨z.val, z.property.1⟩, (run_prefix_eq_iff tree z.val y).2 z.property.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Under the uniform oracle law, all compatible periods have the same
positive completion count for an arbitrary collision-free adaptive prefix. -/
theorem card_prefix_fiber {n k : ℕ} (tree : QueryTree n) (s : Period n)
    (y : Fin k ↪ Answer n) (hx : Function.Injective (addressFromReplies tree y))
    (hs : s.val ∉ forbidden (addressFromReplies tree y)) :
    Nat.card {f : Labeling s.val // runPrefix tree f.val k = (y : Fin k → Answer n)} =
      (2 ^ (n - 1) - k).factorial := by
  rw [Nat.card_congr (prefixFiberEquiv tree s.val y)]
  refine card_compatibleOracle s.property ⟨addressFromReplies tree y, hx⟩ y fun i j _ h => ?_
  exact hs ((mem_forbidden_iff _ _).2 ⟨i, j, h⟩)

/-- A repeated answer on distinct prescribed addresses rules out a clean prefix.
Conversely, a clean prefix excludes any nonzero difference of its queried addresses. -/
theorem prefix_period_not_forbidden {n k : ℕ} (tree : QueryTree n) (s : Period n)
    (f : Labeling s.val) (y : Fin k ↪ Answer n)
    (h : runPrefix tree f.val k = (y : Fin k → Answer n)) :
    s.val ∉ forbidden (addressFromReplies tree y) := by
  intro hs
  obtain ⟨i, j, hij⟩ := (mem_forbidden_iff _ _).1 hs
  have hf := (run_prefix_eq_iff tree f.val y).1 h
  have he := (collision_iff_secret f.val s.val f.property _ _).2 (Or.inr hij)
  rw [hf i, hf j] at he
  have hi := y.injective he
  subst j
  exact s.property (hij.symm.trans (sub_self _))

/-- Probability in a finite uniform sample space, expressed as a cardinal ratio. -/
noncomputable def probability {Ω : Type*} (P : Ω → Prop) : ℝ :=
  (Nat.card {ω : Ω // P ω} : ℝ) / Nat.card Ω

/-- All oracle replies in the executed path. -/
def Machine.replies {Coin : Type*} {n k : ℕ} (M : Machine Coin n k)
    (outcome : Experiment Coin n) : Fin k → Answer n :=
  runPrefix (M.tree outcome.1) outcome.2.2.val k

/-- The machine has a fresh query at each depth on every reply path.
This is the distinct-query convention used in the proof of Theorem 9. -/
def Machine.DistinctQueries {Coin : Type*} {n k : ℕ} (M : Machine Coin n k) : Prop :=
  ∀ c (y : Fin k → Answer n), Function.Injective (addressFromReplies (M.tree c) y)

instance {n : ℕ} (s : BoolVec n) : Finite (Labeling s) := inferInstanceAs (Finite (Subtype _))

instance {n : ℕ} : Finite (HiddenOracle n) := inferInstanceAs (Finite (Sigma _))

instance {n k : ℕ} (s : BoolVec n) (x : Fin k → BoolVec n) (y : Fin k → Answer n) :
    Finite (CompatibleOracle s x y) := inferInstanceAs (Finite (Subtype _))

private def cleanTag {Coin : Type*} {n k : ℕ} (M : Machine Coin n k)
    (keep : Coin → (Fin k → Answer n) → BoolVec n → Prop)
    (z : {o : Experiment Coin n // Function.Injective (M.replies o) ∧
      keep o.1 (M.replies o) o.2.1.val}) : Coin × (Fin k ↪ Answer n) :=
  (z.val.1, ⟨M.replies z.val, z.property.1⟩)

private def cleanTagFiberEquiv {Coin : Type*} {n k : ℕ} (M : Machine Coin n k)
    (hk : 0 < k) (keep : Coin → (Fin k → Answer n) → BoolVec n → Prop)
    (c : Coin) (y : Fin k ↪ Answer n) :
    {z : {o : Experiment Coin n // Function.Injective (M.replies o) ∧
        keep o.1 (M.replies o) o.2.1.val} // cleanTag M keep z = (c, y)} ≃
      Σ s : {s : BoolVec n // s ∉ forbidden (addressFromReplies (M.tree c) y) ∧ keep c y s},
        CompatibleOracle s.val (addressFromReplies (M.tree c) y) y := by
  let x := addressFromReplies (M.tree c) y
  refine {
    toFun := ?_
    invFun := ?_
    left_inv := ?_
    right_inv := ?_
  }
  · rintro ⟨⟨⟨t, s, f⟩, hz⟩, htag⟩
    have hc : t = c := congrArg Prod.fst htag
    subst t
    have hy : runPrefix (M.tree c) f.val k = (y : Fin k → Answer n) :=
      congrArg (fun p : Coin × (Fin k ↪ Answer n) => (p.2 : Fin k → Answer n)) htag
    have hkeep : keep c y s.val := by
      have h := hz.2
      change keep c (runPrefix (M.tree c) f.val k) s.val at h
      rwa [hy] at h
    exact ⟨⟨s.val, prefix_period_not_forbidden (M.tree c) s f y hy, hkeep⟩,
      (prefixFiberEquiv (M.tree c) s.val y) ⟨f, hy⟩⟩
  · rintro ⟨⟨s, hs, hkeep⟩, f⟩
    have hp : s ≠ 0 := fun h => hs (h.symm ▸ zero_mem_forbidden hk x)
    let z : Experiment Coin n := ⟨c, ⟨⟨s, hp⟩, ⟨f.val, f.property.1⟩⟩⟩
    have hy : M.replies z = (y : Fin k → Answer n) :=
      (run_prefix_eq_iff (M.tree c) f.val y).2 f.property.2
    refine ⟨⟨z, by rw [hy]; exact ⟨y.injective, hkeep⟩⟩, ?_⟩
    exact Prod.ext rfl (Function.Embedding.ext (congrFun hy))
  · rintro ⟨⟨⟨t, s, f⟩, hz⟩, htag⟩
    have hc : t = c := congrArg Prod.fst htag
    subst t
    rfl
  · rintro ⟨⟨s, hs, hkeep⟩, f⟩
    rfl

/-- Sum the constant completion count over all admissible periods on each
clean leaf and over all tapes. The query addresses may vary with the replies. -/
theorem clean_experiment_card {Coin : Type*} [Fintype Coin] {n k : ℕ}
    (M : Machine Coin n k) (hk : 0 < k) (hM : M.DistinctQueries)
    (keep : Coin → (Fin k → Answer n) → BoolVec n → Prop) :
    Nat.card {o : Experiment Coin n // Function.Injective (M.replies o) ∧
      keep o.1 (M.replies o) o.2.1.val} =
    ∑ p : Coin × (Fin k ↪ Answer n),
      Nat.card {s : BoolVec n // s ∉ forbidden (addressFromReplies (M.tree p.1) p.2) ∧
        keep p.1 p.2 s} * (2 ^ (n - 1) - k).factorial := by
  classical
  rw [Nat.card_congr (Equiv.sigmaFiberEquiv (cleanTag M keep)).symm, Nat.card_sigma]
  refine Finset.sum_congr rfl fun p _ => ?_
  obtain ⟨c, y⟩ := p
  rw [Nat.card_congr (cleanTagFiberEquiv M hk keep c y), Nat.card_sigma]
  have hcount (s : {s : BoolVec n // s ∉ forbidden (addressFromReplies (M.tree c) y) ∧ keep c y s}) :
      Nat.card (CompatibleOracle s.val (addressFromReplies (M.tree c) y) y) =
        (2 ^ (n - 1) - k).factorial := by
    have hs : s.val ≠ 0 := fun h => s.property.1 (h.symm ▸ zero_mem_forbidden hk _)
    refine card_compatibleOracle hs ⟨_, hM c y⟩ y fun i j _ h => ?_
    exact s.property.1 ((mem_forbidden_iff _ _).2 ⟨i, j, h⟩)
  simp only [hcount, Finset.sum_const, Finset.card_univ, Nat.nsmul_eq_mul, Nat.card_eq_fintype_card]

/-- Each nonzero period has exactly as many oracles as permutations of the answer alphabet. -/
theorem labeling_card {n : ℕ} (s : Period n) :
    Nat.card (Labeling s.val) = (2 ^ (n - 1)).factorial := by
  let x : Fin 0 ↪ BoolVec n := ⟨Fin.elim0, fun {i} => Fin.elim0 i⟩
  let y : Fin 0 ↪ Answer n := ⟨Fin.elim0, fun {i} => Fin.elim0 i⟩
  let e : Labeling s.val ≃ CompatibleOracle s.val x y :=
    ⟨fun f => ⟨f.val, f.property, fun i => Fin.elim0 i⟩,
      fun f => ⟨f.val, f.property.1⟩, fun _ => rfl, fun _ => rfl⟩
  rw [Nat.card_congr e, card_compatibleOracle s.property x y (fun i => Fin.elim0 i), Nat.sub_zero]

/-- Under uniform sampling of tagged oracles, the nonzero mask is uniformly distributed. -/
theorem experiment_card (Coin : Type*) [Fintype Coin] (n : ℕ) :
    Nat.card (Experiment Coin n) = Nat.card Coin * (2 ^ n - 1) * (2 ^ (n - 1)).factorial := by
  classical
  have hperiod : Fintype.card (Period n) = 2 ^ n - 1 := by
    rw [show Fintype.card (Period n) = Fintype.card {s : BoolVec n // ¬ s = 0} from rfl,
      Fintype.card_subtype_compl, Fintype.card_subtype_eq, ← Nat.card_eq_fintype_card, word_card]
  rw [Nat.card_prod, Nat.card_sigma]
  simp only [labeling_card, Finset.sum_const, Finset.card_univ, Nat.nsmul_eq_mul, hperiod, mul_assoc]

end Qatlib.Papers.ExactSimon97.MainResults.Adaptive
