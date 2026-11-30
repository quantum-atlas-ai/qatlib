/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.NonlinBool08.MainResults.MaioranaMcFarland.ClassicalQueries
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Randomized adaptive queries for Maiorana–McFarland shifts

The information bound in [Roetteler2008], Theorem 8, applies to adaptive trees
with a uniform worst-case depth cap and a finite distribution of input-independent
random seeds. The oracle supplies the unshifted, shifted, and dual values of the
zero-offset Maiorana–McFarland family. The bound even allows the tree to know the
fixed permutation. It concerns shift recovery at a single oracle instance.

* [Fixed source](https://arxiv.org/pdf/0811.3208v2#page=11)
-/

@[expose] public section

set_option autoImplicit false

namespace Qatlib.Papers.NonlinBool08.MainResults

open Qatlib.Papers.NonlinBool08.MainResults.BentCore
open Qatlib.Papers.NonlinBool08.MainResults.MaioranaMcFarland

/-- A binary-answer adaptive oracle tree of depth at most `q`. -/
inductive AdaptiveTree (Query Output : Type*) : ℕ → Type _
  | stop {q : ℕ} (output : Output) : AdaptiveTree Query Output q
  | ask {q : ℕ} (query : Query) (next : ZMod 2 → AdaptiveTree Query Output q) :
      AdaptiveTree Query Output (q + 1)

namespace AdaptiveTree

variable {Query Output : Type*}

/-- Run an adaptive tree by selecting the next subtree with the oracle answer. -/
def run (oracle : Query → ZMod 2) {q : ℕ} : AdaptiveTree Query Output q → Output
  | .stop output => output
  | .ask query next => run oracle (next (oracle query))

/-- Record the actual answers along the selected path, padding early leaves with zeros. -/
def transcript (oracle : Query → ZMod 2) {q : ℕ} :
    AdaptiveTree Query Output q → (Fin q → ZMod 2)
  | .stop _ => fun _ => 0
  | .ask query next => Fin.cons (oracle query) (transcript oracle (next (oracle query)))

/-- Replay the answer string in the same tree to recover its output. -/
def replay {q : ℕ} : AdaptiveTree Query Output q → (Fin q → ZMod 2) → Output
  | .stop output, _ => output
  | .ask _ next, answers => replay (next (answers 0)) (Fin.tail answers)

/-- A recorded answer string is sufficient to replay the run. -/
theorem replay_transcript (oracle : Query → ZMod 2) {q : ℕ}
    (tree : AdaptiveTree Query Output q) :
    tree.replay (tree.transcript oracle) = tree.run oracle := by
  induction tree with
  | stop => rfl
  | ask query next ih => simpa [replay, transcript, run] using ih (oracle query)

/-- On any finite family of secrets a depth-`q` tree can recover at most `2^q` of them. -/
theorem card_correct_le [Fintype Output] [DecidableEq Output] {q : ℕ}
    (tree : AdaptiveTree Query Output q) (oracle : Output → Query → ZMod 2) :
    (Finset.univ.filter fun s => tree.run (oracle s) = s).card ≤ 2 ^ q := by
  let good := Finset.univ.filter fun s => tree.run (oracle s) = s
  let encode : good → (Fin q → ZMod 2) := fun s => tree.transcript (oracle s)
  have hinj : Function.Injective encode := by
    intro s t h
    apply Subtype.ext
    have hs := (Finset.mem_filter.mp s.property).2
    have ht := (Finset.mem_filter.mp t.property).2
    have h' := congrArg tree.replay h
    change tree.replay (tree.transcript (oracle s)) =
      tree.replay (tree.transcript (oracle t)) at h'
    simpa only [replay_transcript, hs, ht] using h'
  simpa only [Fintype.card_coe, card_transcript] using
    Fintype.card_le_of_injective encode hinj

end AdaptiveTree

/-- The value-oracle selector of the strong-access hidden-shift problem. -/
inductive StrongQuery (m : ℕ)
  | original (x y : BVec m)
  | shifted (x y : BVec m)
  | dual (x y : BVec m)

/-- Answer a strong-access query in the zero-offset Maiorana–McFarland family. -/
def strongAnswer {m : ℕ} (π : Equiv.Perm (BVec m)) (s : BVec m × BVec m) :
    StrongQuery m → ZMod 2
  | .original x y => mmF π (x, y)
  | .shifted x y => mmGs π s (x, y)
  | .dual x y => mmFdual π x y

/-- Success on a fixed shift with a finite, input-independent distribution of classical seeds. -/
noncomputable def successWeight {Seed : Type*} [Fintype Seed] {m q : ℕ}
    (π : Equiv.Perm (BVec m)) (weight : Seed → ℝ)
    (tree : Seed → AdaptiveTree (StrongQuery m) (BVec m × BVec m) q)
    (s : BVec m × BVec m) : ℝ := by
  classical
  exact ∑ r, if (tree r).run (strongAnswer π s) = s then weight r else 0

/-- The sum of randomized success probabilities over all shifts is at most `2^q`,
including when oracle queries depend on the previous answers. -/
theorem sum_successWeight_le {Seed : Type*} [Fintype Seed] {m q : ℕ}
    (π : Equiv.Perm (BVec m)) (weight : Seed → ℝ) (hw : ∀ r, 0 ≤ weight r)
    (hnorm : ∑ r, weight r = 1)
    (tree : Seed → AdaptiveTree (StrongQuery m) (BVec m × BVec m) q) :
    (∑ s, successWeight π weight tree s) ≤ (2 : ℝ) ^ q := by
  classical
  unfold successWeight
  rw [Finset.sum_comm, ← mul_one ((2 : ℝ) ^ q), ← hnorm, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro r _
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right
    (by exact_mod_cast (tree r).card_correct_le (strongAnswer π)) (hw r)

/-- A randomized adaptive strategy with success strictly above one half on every shift
requires at least `2 * m` queries in the worst case. -/
theorem strong_query_bound_of_success {Seed : Type*} [Fintype Seed] {m q : ℕ}
    (π : Equiv.Perm (BVec m)) (weight : Seed → ℝ) (hw : ∀ r, 0 ≤ weight r)
    (hnorm : ∑ r, weight r = 1)
    (tree : Seed → AdaptiveTree (StrongQuery m) (BVec m × BVec m) q)
    (hs : ∀ s, (1 : ℝ) / 2 < successWeight π weight tree s) :
    2 * m ≤ q := by
  by_contra! hq
  classical
  have hsum : (∑ _ : BVec m × BVec m, (1 : ℝ) / 2) <
      ∑ s, successWeight π weight tree s :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun s _ => hs s)
  rw [Finset.sum_const, Finset.card_univ, card_shift, nsmul_eq_mul, Nat.cast_pow] at hsum
  norm_num at hsum
  have hpow : (2 : ℕ) ^ (q + 1) ≤ 2 ^ (2 * m) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have hpow' : (2 : ℝ) ^ (q + 1) ≤ (2 : ℝ) ^ (2 * m) := by exact_mod_cast hpow
  rw [pow_succ] at hpow'
  linarith [sum_successWeight_le π weight hw hnorm tree]

end Qatlib.Papers.NonlinBool08.MainResults
