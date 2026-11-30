/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.DecisionTrees97.AdaptiveRecovery

/-!
# The even-bush oracle family and recovery process

Fixed source quant-ph/9706062v2, Section III, the paragraph beginning "Let us turn to the
functions that determine the quantum penetrable tree just discussed". The Public modules
`Qatlib.Papers.DecisionTrees97.ClassicalWord.LevelPred`,
`Qatlib.Papers.DecisionTrees97.UniformQueryBound` and
`Qatlib.Papers.DecisionTrees97.AdaptiveRecovery` prove the level predicate, the uniform
informative-query bound and the word-indexed recovery process with its expected budget
`4 * m + 2`. They leave two things open: the endpoint premises are hypotheses on an abstract
final predicate, and the process carries the hidden word instead of an oracle.

This module closes both for the even-bush tree of [FarhiGutmann1998].

* `evenBushPrev`, `evenBushEnd`, `evenBushFamily`: the penultimate and the last predicate and
  the complete family of level constraints for a hidden word `w` and an endpoint bit `c`.
  `evenBushFamily_below`, `evenBushFamily_penultimate`, `evenBushFamily_last` and
  `evenBushFamily_support` evaluate the family and identify the full words that pass every
  level.
* `evenBushLast_onehot`, `evenBushLast_prefix_promise`, `evenBushLast_hit`: the endpoint
  premises of `Qatlib.Papers.DecisionTrees97.AdaptiveRecovery.fullRecover_correct` and
  `endpoint_decides`, derived from the family.
* `evenBushPrev_eq_family_penultimate`: for an even word length the predicate the process
  calls is the family's penultimate level.
* `StagePromise`, `accessibleRecover`, `accessibleFull`: one process, uniform in the word
  length, whose only access to the instance is one call of the penultimate predicate per trial
  query and two calls of the last predicate. `accessibleFull_eq` identifies it with the Public
  word-indexed process, so `accessibleFull_recover`, `accessibleFull_decides` and
  `accessibleFull_exp` follow.
* `fullRecover_unbounded`, `fullRecover_ne_run`, `accessibleFull_unbounded`,
  `accessibleFull_ne_run`: the stopping time is unbounded, so the process is not the run of any
  deterministic finite-depth `QueryTree`.

Boundaries (deliberately not covered here): the parity convention is the one the source states
for an even word length. For an odd word length the predicate the process calls and the
family's penultimate level differ on queries that disagree with `w` only in the last bit
(`evenBushPrev_part_company`). The random walk of the separation result, the per-stage
optimality of the trial, and any lifting of the deterministic depth lower bound to this
randomized model remain out of scope.
-/

@[expose] public section

set_option autoImplicit false

namespace Qatlib.Papers.DecisionTrees97.ClassicalWord.AccessibleOracle

open Qatlib.Papers.DecisionTrees97.ClassicalWord.LevelPred
open Qatlib.Papers.DecisionTrees97.AdaptiveRecovery
open Qatlib.Concepts.QueryComplexity.AdaptiveInfo.ClassicalDefs (QueryTree run run_queries_le_depth)
open scoped ENNReal

/-! ### The even-bush predicates -/

/-- A query that agrees with the word passes the level predicate, whatever the initial flag. -/
theorem lvlAuxF_agree : ∀ (m : ℕ) (b : Bool) (v : Fin m → Bool), lvlAuxF b v v = true
  | 0, _, _ => rfl
  | m + 1, b, v => by
      rw [lvlAuxF_step, ite_eq_left rfl]
      exact lvlAuxF_agree m (!b) (Fin.tail v)

/-- The penultimate-level predicate of the even-bush tree with hidden word `w`: `false` exactly
when the first position where the query differs from `w` is odd, counting from one. -/
def evenBushPrev {n : ℕ} (w : Fin n → Bool) (x : Fin n → Bool) : Bool :=
  lvlAuxF (flagAt 0) w x

/-- The last-level predicate of the even-bush tree: it is `true` at most at the hidden word
`w`, and there exactly when the endpoint bit `c` is `true`. -/
def evenBushEnd (c : Bool) {n : ℕ} (w : Fin n → Bool) (x : Fin n → Bool) : Bool :=
  c && decide (x = w)

/-- The complete even-bush oracle family for the hidden word `w` of length `n` and the endpoint
bit `c`: `level i` is the constraint carried by a level-`i` node. Levels more than one below the
last impose no constraint, the penultimate level is the parity predicate and the last level is
one-hot at `w`. A query longer than the word names no node and is refused. -/
def evenBushFamily (c : Bool) {n : ℕ} (w : Fin n → Bool) (i : ℕ) (x : Fin i → Bool) : Bool :=
  if i + 2 ≤ n then true
  else if h : i = n then evenBushEnd c w (fun j : Fin n => x (Fin.cast h.symm j))
  else if h : i + 1 = n then evenBushPrev (fun j : Fin i => w ⟨j, by omega⟩) x
  else false

/-- Levels more than one below the last impose no constraint. -/
theorem evenBushFamily_below (c : Bool) {n : ℕ} (w : Fin n → Bool) {i : ℕ} (h : i + 2 ≤ n)
    (x : Fin i → Bool) : evenBushFamily c w i x = true := by
  unfold evenBushFamily
  rw [ite_eq_left h]

/-- The penultimate level of the family is the parity predicate. -/
theorem evenBushFamily_penultimate (c : Bool) {n : ℕ} (w : Fin (n + 1) → Bool)
    (x : Fin n → Bool) :
    evenBushFamily c w n x = evenBushPrev (fun j : Fin n => w j.castSucc) x := by
  unfold evenBushFamily
  rw [ite_eq_right (by omega : ¬ n + 2 ≤ n + 1), dite_eq_right (by omega : ¬ n = n + 1),
    dite_eq_left rfl]
  rfl

/-- The last level of the family is the one-hot predicate. -/
theorem evenBushFamily_last (c : Bool) {n : ℕ} (w x : Fin (n + 1) → Bool) :
    evenBushFamily c w (n + 1) x = evenBushEnd c w x := by
  unfold evenBushFamily
  rw [ite_eq_right (by omega : ¬ n + 1 + 2 ≤ n + 1), dite_eq_left rfl, Fin.cast_refl]
  rfl

/-- The last-level predicate passes exactly when the endpoint bit is set and the query is the
hidden word. -/
theorem evenBushEnd_eq_true_iff (c : Bool) {n : ℕ} (w x : Fin n → Bool) :
    evenBushEnd c w x = true ↔ c = true ∧ x = w := by
  simp [evenBushEnd]

/-- One-hot encoding of the last level: a word passing it is the hidden word. -/
theorem evenBushEnd_onehot (c : Bool) {n : ℕ} {w x : Fin n → Bool}
    (h : evenBushEnd c w x = true) : x = w :=
  ((evenBushEnd_eq_true_iff c w x).mp h).2

/-- The last level passes the hidden word exactly when the endpoint bit is `true`. -/
theorem evenBushEnd_hit {n : ℕ} (w : Fin n → Bool) : evenBushEnd true w w = true := by
  simp [evenBushEnd]

/-- The full words whose every level prefix passes the family's constraint: the nodes left at
the bottom level. -/
def familySupport (f : (i : ℕ) → (Fin i → Bool) → Bool) (n : ℕ) : Set (Fin n → Bool) :=
  {x | ∀ i : ℕ, ∀ _ : i ≤ n, f i (fun j : Fin i => x ⟨j, by omega⟩) = true}

/-- The even-bush family supports exactly its hidden word, and only when the endpoint exists. -/
theorem evenBushFamily_support (c : Bool) {n : ℕ} (w : Fin (n + 1) → Bool) :
    familySupport (evenBushFamily c w) (n + 1) = if c then {w} else ∅ := by
  ext x
  simp only [Set.mem_ofPred_eq, familySupport]
  constructor
  · intro hx
    have hlast : evenBushEnd c w x = true := by
      simpa [evenBushFamily_last] using hx (n + 1) (le_refl _)
    obtain ⟨hc, hxw⟩ := (evenBushEnd_eq_true_iff c w x).mp hlast
    subst hc
    subst hxw
    simp
  · intro hx
    cases c with
    | false =>
        rw [ite_eq_right (by decide : ¬ (false = true))] at hx
        exact absurd hx (by simp)
    | true =>
        rw [ite_eq_left (by decide : true = true), Set.mem_singleton_iff] at hx
        have hw : w = x := hx.symm
        subst hw
        intro i hi
        rcases Nat.lt_or_ge i (n + 1) with hlt | hge
        · by_cases hb : i + 2 ≤ n + 1
          · exact evenBushFamily_below true w hb _
          · have hie : n = i := by omega
            subst hie
            rw [evenBushFamily_penultimate]
            exact lvlAuxF_agree _ _ _
        · have hie : n + 1 = i := (Nat.le_antisymm hi hge).symm
          subst hie
          rw [evenBushFamily_last]
          exact evenBushEnd_hit w

/-! ### The endpoint premises of the recovery process -/

/-- The last-level predicate of the family in the curried form the recovery process uses. -/
def evenBushLast (c : Bool) {m : ℕ} (w : Fin (m + 1) → Bool) : (Fin m → Bool) × Bool → Bool :=
  fun p => evenBushEnd c w (Fin.snoc p.1 p.2)

/-- One-hot premise: a pair passing the last level extends the hidden prefix and carries the
hidden last bit. -/
theorem evenBushLast_onehot (c : Bool) {m : ℕ} (w : Fin (m + 1) → Bool)
    {p : (Fin m → Bool) × Bool} (h : evenBushLast c w p = true) :
    (∀ i : Fin m, p.1 i = w i.castSucc) ∧ p.2 = w (Fin.last m) := by
  have h' : evenBushEnd c w (Fin.snoc p.1 p.2) = true := h
  have hw : Fin.snoc p.1 p.2 = w := evenBushEnd_onehot c h'
  refine ⟨fun i => ?_, ?_⟩
  · rw [← hw, Fin.snoc_castSucc]
  · rw [← hw, Fin.snoc_last]

/-- Prefix premise of the two-evaluation decision: a passing pair extends the hidden prefix. -/
theorem evenBushLast_prefix_promise (c : Bool) {m : ℕ} (w : Fin (m + 1) → Bool)
    (p : (Fin m → Bool) × Bool) (h : evenBushLast c w p = true) (i : Fin m) :
    p.1 i = w i.castSucc :=
  (evenBushLast_onehot c w h).1 i

/-- Hit premise: with endpoint `true` the last level passes the hidden word. -/
theorem evenBushLast_hit {m : ℕ} (w : Fin (m + 1) → Bool) :
    evenBushLast true w ⟨fun i => w i.castSucc, w (Fin.last m)⟩ = true := by
  show evenBushEnd true w (Fin.snoc _ _) = true
  rw [snoc_eq_of_prefix _ _ (fun _ => rfl) rfl, evenBushEnd_hit]

/-! ### The predicate the process calls and the family's penultimate level -/

/-- Stripping the first component commutes with dropping the last one. -/
theorem tail_init {n : ℕ} (v : Fin (n + 2) → Bool) :
    Fin.tail (Fin.init v) = Fin.init (Fin.tail v) := by
  funext i
  show Fin.init v i.succ = Fin.tail v i.castSucc
  show v i.succ.castSucc = v i.castSucc.succ
  rw [Fin.succ_castSucc]

/-- Dropping agreeing last components does not change the level predicate. -/
theorem lvlAuxF_init_of_last_eq (n : ℕ) (b : Bool) (v x : Fin (n + 1) → Bool)
    (h : v (Fin.last n) = x (Fin.last n)) :
    lvlAuxF b v x = lvlAuxF b (Fin.init v) (Fin.init x) := by
  induction n generalizing b with
  | zero =>
      have hv : v ⟨0, by omega⟩ = x ⟨0, by omega⟩ := by simpa using h
      rw [lvlAuxF_step b v x, ite_eq_left hv]
      rfl
  | succ n ih =>
      have hc : (Fin.init v) ⟨0, by omega⟩ = v ⟨0, by omega⟩ := rfl
      have hc' : (Fin.init x) ⟨0, by omega⟩ = x ⟨0, by omega⟩ := rfl
      rw [lvlAuxF_step b v x, lvlAuxF_step b (Fin.init v) (Fin.init x), hc, hc', tail_init,
        tail_init]
      by_cases hv : v ⟨0, by omega⟩ = x ⟨0, by omega⟩
      · rw [ite_eq_left hv, ite_eq_left hv]
        have h' : (Fin.tail v) (Fin.last n) = (Fin.tail x) (Fin.last n) := by
          show v (Fin.last n).succ = x (Fin.last n).succ
          rw [Fin.succ_last]
          exact h
        exact ih (!b) (Fin.tail v) (Fin.tail x) h'
      · rw [ite_eq_right hv, ite_eq_right hv]

/-- A query that agrees with the word below its last bit and differs there receives the flag of
the last position. -/
theorem evenBushPrev_last_ne {k : ℕ} (w x : Fin (k + 2) → Bool)
    (h : ∀ i : Fin (k + 1), x i.castSucc = w i.castSucc)
    (hne : x (Fin.last (k + 1)) ≠ w (Fin.last (k + 1))) :
    evenBushPrev w x = flagAt (k + 1) := by
  have hprefix : ∀ i : Fin (k + 2), (i : ℕ) < k + 1 → w i = x i := by
    intro i hi
    have hne : i ≠ Fin.last (k + 1) := by
      intro hc
      rw [hc] at hi
      simp at hi
    obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq (n := k + 1) (i := i).mpr hne
    exact (h j).symm
  show lvlAuxF (flagAt 0) w x = _
  rw [lvlAuxF_full_eq_staged (k + 1) 1 w x hprefix]
  have e1 : (suf (k + 1) 1 w) ⟨0, by omega⟩ = w (Fin.last (k + 1)) := rfl
  have e2 : (suf (k + 1) 1 x) ⟨0, by omega⟩ = x (Fin.last (k + 1)) := rfl
  rw [lvlAuxF_step, e1, e2, ite_eq_right (fun hc => hne hc.symm)]

/-- The level predicate on two-bit words. -/
theorem lvlAuxF_two (b : Bool) (u v : Fin 2 → Bool) :
    lvlAuxF b u v = if u ⟨0, by omega⟩ = v ⟨0, by omega⟩ then
      (if u (Fin.last 1) = v (Fin.last 1) then true else !b) else b := by
  rw [lvlAuxF_step b u v]
  by_cases h0 : u ⟨0, by omega⟩ = v ⟨0, by omega⟩
  · rw [ite_eq_left h0, ite_eq_left h0]
    rw [lvlAuxF_step (!b) (Fin.tail u) (Fin.tail v)]
    rfl
  · rw [ite_eq_right h0, ite_eq_right h0]

/-- Reassembling a first bit and the stripped prefixes. -/
theorem init_eq_init {n : ℕ} {w x : Fin (n + 2) → Bool} (h0 : w ⟨0, by omega⟩ = x ⟨0, by omega⟩)
    (h : Fin.init (Fin.tail w) = Fin.init (Fin.tail x)) : Fin.init w = Fin.init x := by
  funext i
  induction i using Fin.cases with
  | zero => exact h0
  | succ j =>
      show Fin.tail (Fin.init w) j = Fin.tail (Fin.init x) j
      rw [tail_init, tail_init, h]

/-- The predicate the process calls extends the family's penultimate level: both read the same
answer unless the query agrees with the word below its last bit and differs there, when the
process predicate answers with the flag of the last position. -/
theorem evenBushPrev_init_eq_or : ∀ (b : Bool) (k : ℕ) (w x : Fin (k + 2) → Bool),
    lvlAuxF b w x = lvlAuxF b (Fin.init w) (Fin.init x) ∨
      (Fin.init w = Fin.init x ∧ w (Fin.last (k + 1)) ≠ x (Fin.last (k + 1)) ∧
        lvlAuxF b w x = flipFlag (k + 1) b)
  | b, 0, w, x => by
      have e0 : (Fin.init w) ⟨0, by omega⟩ = w ⟨0, by omega⟩ := rfl
      have e0' : (Fin.init x) ⟨0, by omega⟩ = x ⟨0, by omega⟩ := rfl
      rw [lvlAuxF_two, lvlAuxF_step b (Fin.init w) (Fin.init x), e0, e0']
      by_cases hv : w ⟨0, by omega⟩ = x ⟨0, by omega⟩
      · rw [ite_eq_left hv, ite_eq_left hv]
        by_cases hl : w (Fin.last 1) = x (Fin.last 1)
        · rw [ite_eq_left hl]
          left
          rfl
        · right
          refine ⟨funext fun i => ?_, hl, ite_eq_right hl⟩
          fin_cases i
          exact hv
      · rw [ite_eq_right hv, ite_eq_right hv]
        left
        rfl
  | b, k + 1, w, x => by
      have e0 : (Fin.init w) ⟨0, by omega⟩ = w ⟨0, by omega⟩ := rfl
      have e0' : (Fin.init x) ⟨0, by omega⟩ = x ⟨0, by omega⟩ := rfl
      rw [lvlAuxF_step b w x, lvlAuxF_step b (Fin.init w) (Fin.init x), e0, e0', tail_init,
        tail_init]
      by_cases hv : w ⟨0, by omega⟩ = x ⟨0, by omega⟩
      · rw [ite_eq_left hv, ite_eq_left hv]
        rcases evenBushPrev_init_eq_or (!b) k (Fin.tail w) (Fin.tail x) with h | ⟨hinit, hlast, hflag⟩
        · left
          exact h
        · right
          refine ⟨init_eq_init hv hinit, ?_, hflag⟩
          intro hc
          apply hlast
          show w (Fin.last (k + 1)).succ = x (Fin.last (k + 1)).succ
          rw [Fin.succ_last]
          exact hc
      · rw [ite_eq_right hv, ite_eq_right hv]
        left
        rfl

/-- For an even word length the last bit of a query never matters: the predicate the process
calls is the family's penultimate level. -/
theorem evenBushPrev_eq_family_penultimate {k : ℕ} (c : Bool) (w x : Fin (k + 2) → Bool)
    (hpar : k % 2 = 0) :
    evenBushPrev w x = evenBushFamily c w (k + 1) (Fin.init x) := by
  rw [evenBushFamily_penultimate]
  unfold evenBushPrev
  rcases evenBushPrev_init_eq_or (flagAt 0) k w x with h | ⟨hinit, _, hflag⟩
  · exact h
  · have hf : flagAt (k + 1) = true := by
      rw [flagAt, decide_eq_true_eq]
      omega
    rw [hflag, flipFlag_flagAt, hf, ← hinit]
    exact (lvlAuxF_agree _ _ _).symm

/-- For an odd word length the two predicates part company: a query that agrees with the word
below its last bit and differs there passes the family's penultimate level but is refused by
the predicate the process calls. -/
theorem evenBushPrev_part_company {k : ℕ} (c : Bool) (w x : Fin (k + 2) → Bool)
    (hinit : Fin.init x = Fin.init w)
    (hne : x (Fin.last (k + 1)) ≠ w (Fin.last (k + 1))) (hpar : k % 2 = 1) :
    evenBushPrev w x = false ∧ evenBushFamily c w (k + 1) (Fin.init x) = true := by
  have hagree : ∀ i : Fin (k + 1), x i.castSucc = w i.castSucc := by
    intro i
    show x i.castSucc = w i.castSucc
    exact congrFun hinit i
  constructor
  · rw [evenBushPrev_last_ne w x hagree hne, flagAt, ← Bool.not_eq_true, decide_eq_true_eq]
    omega
  · rw [evenBushFamily_penultimate, hinit]
    exact lvlAuxF_agree _ _ _

/-! ### The oracle-driven process -/

/-- The reachable-stage promise for a staged oracle `G` with `r` free positions and initial flag
`b`: an informative query exists, and after a certified bit `c` the restricted oracle
`s ↦ G (Fin.cons c s)` satisfies the promise for the next stage. -/
def StagePromise (b : Bool) : (r : ℕ) → ((Fin r → Bool) → Bool) → Prop
  | 0, _ => True
  | 1, _ => True
  | r + 2, G =>
      (∃ q, G q = !b) ∧ ∀ c : Bool, (∃ q, G q = !b ∧ q ⟨0, by omega⟩ = c) →
        StagePromise (!b) (r + 1) (fun s => G (Fin.cons c s))

/-- A certified restriction of the level predicate is the staged predicate of the next stage. -/
theorem lvlAuxF_cons_self {r : ℕ} (b : Bool) (v : Fin (r + 1) → Bool) (s : Fin r → Bool) :
    lvlAuxF b v (Fin.cons (v ⟨0, by omega⟩) s) = lvlAuxF (!b) (Fin.tail v) s := by
  rw [lvlAuxF_step b v (Fin.cons (v ⟨0, by omega⟩) s)]
  show (if v ⟨0, by omega⟩ = v ⟨0, by omega⟩ then
      lvlAuxF (!b) (Fin.tail v) (Fin.tail (Fin.cons (v ⟨0, by omega⟩) s : Fin (r + 1) → Bool))
      else b) = lvlAuxF (!b) (Fin.tail v) s
  rw [ite_eq_left rfl, Fin.tail_cons]

/-- The staged level predicate satisfies the reachable-stage promise. -/
theorem stagePromise_lvlAuxF : ∀ (r : ℕ) (b : Bool) (v : Fin r → Bool),
    StagePromise b r (lvlAuxF b v) := by
  intro r
  induction r using twoStepInd with
  | h0 => intro b v; exact trivial
  | h1 => intro b v; exact trivial
  | hs r ih =>
      intro b v
      refine ⟨tailNonempty b v, fun c hc => ?_⟩
      obtain ⟨q, hq, hq0⟩ := hc
      have hbit : c = v ⟨0, by omega⟩ := hq0.symm.trans (identBit_zero b v q hq).symm
      subst hbit
      have hrest : (fun s => lvlAuxF b v (Fin.cons (v ⟨0, by omega⟩) s)) =
          lvlAuxF (!b) (Fin.tail v) := funext fun s => lvlAuxF_cons_self b v s
      rw [hrest]
      exact ih (!b) (Fin.tail v)

/-- The oracle-driven trial stages. With `r` free positions and flag `b`, one trial queries the
staged oracle `G` on uniformly drawn words until the informative answer `!b` arrives; the
stopped query certifies its leading bit, and the process continues with `G` restricted through
that bit. Each call of `G` is one call of the penultimate-level predicate. The stopped trial
supplies the informative answer on its support. The last component of
the returned word is not certified by any call: it is the placeholder that
`Qatlib.Papers.DecisionTrees97.AdaptiveRecovery.fullRecover` replaces by the two final
evaluations. -/
noncomputable def accessibleRecover : (r : ℕ) → (b : Bool) → (G : (Fin r → Bool) → Bool) →
    StagePromise b r G → PMF ((Fin r → Bool) × ℕ)
  | 0, _, _, _ => PMF.pure (fun _ => false, 0)
  | 1, _, _, _ => PMF.pure (fun _ => false, 0)
  | r + 2, b, G, hp =>
      (trialPMF G (!b) hp.1).bindOnSupport fun q hq =>
        let h := trialPMF_support G (!b) hp.1 hq
        (accessibleRecover (r + 1) (!b) (fun s => G (Fin.cons (q.1 ⟨0, by omega⟩) s))
          (hp.2 _ ⟨q.1, h, rfl⟩)).bind fun s =>
          PMF.pure (Fin.cons (q.1 ⟨0, by omega⟩) s.1, q.2 + 1 + s.2)

/-- Replace the last component of a word by `false`: the uncertified bit. -/
def padLast : (r : ℕ) → (Fin r → Bool) → (Fin r → Bool)
  | 0, _ => fun _ => false
  | 1, _ => fun _ => false
  | r + 2, v => Fin.cons (v ⟨0, by omega⟩) (padLast (r + 1) (Fin.tail v))

/-- Padding commutes with prepending a certified bit. -/
theorem padLast_cons (c : Bool) {r : ℕ} (u : Fin (r + 1) → Bool) :
    padLast (r + 2) (Fin.cons c u) = Fin.cons c (padLast (r + 1) u) := by
  simp only [padLast, Fin.tail_cons]
  rfl

/-- Padding leaves every component but the last one unchanged. -/
theorem padLast_castSucc : ∀ (r : ℕ) (v : Fin (r + 1) → Bool) (i : Fin r),
    padLast (r + 1) v i.castSucc = v i.castSucc
  | 0, _, i => absurd i.isLt (Nat.not_lt_zero _)
  | r + 1, v, i => by
      induction i using Fin.cases with
      | zero =>
          simp only [padLast]
          rfl
      | succ j =>
          rw [← Fin.succ_castSucc]
          simp only [padLast, Fin.cons_succ]
          exact padLast_castSucc r (Fin.tail v) j

/-- A continuation using a support witness agrees with an ordinary bind when their
continuations agree on that support. -/
theorem bindOnSupport_eq_bind_of_eq {α β : Type} (p : PMF α)
    (f : ∀ a ∈ p.support, PMF β) (g : α → PMF β)
    (h : ∀ a ha, f a ha = g a) : p.bindOnSupport f = p.bind g := by
  have hf : f = fun a _ => g a := by
    funext a ha
    exact h a ha
  rw [hf, PMF.bindOnSupport_eq_bind]

/-- An element is supported by its own point mass. -/
theorem mem_support_pure_eq {α : Type} {a a' : α} (h : a' = a) : a' ∈ (PMF.pure a).support :=
  (PMF.mem_support_pure_iff a a').mpr h

/-- A bind supports every outcome assembled from supported parts. -/
theorem mem_support_bind {α β : Type} {p : PMF α} {f : α → PMF β} {b : β} {a : α}
    (ha : a ∈ p.support) (hb : b ∈ (f a).support) : b ∈ (p.bind f).support :=
  (PMF.mem_support_bind_iff p f b).mpr ⟨a, ha, hb⟩

/-- The oracle-driven trial stages are the word-indexed stages once the uncertified last bit is
replaced by `false`. -/
theorem accessibleRecover_eq (r : ℕ) (b : Bool) (v : Fin r → Bool)
    (G : (Fin r → Bool) → Bool) (hG : G = lvlAuxF b v) (hp : StagePromise b r G) :
    accessibleRecover r b G hp =
      (trialRecover r b v).bind fun s => PMF.pure (padLast r s.1, s.2) := by
  induction r using twoStepInd generalizing b with
  | h0 =>
      simp only [accessibleRecover, trialRecover, PMF.pure_bind, padLast]
  | h1 =>
      simp only [accessibleRecover, trialRecover, PMF.pure_bind, padLast]
  | hs r ih =>
      rw [hG] at hp
      subst hG
      simp only [accessibleRecover, trialRecover, PMF.bind_bind]
      refine bindOnSupport_eq_bind_of_eq _ _ _ fun q hq => ?_
      have h : lvlAuxF b v q.1 = !b := trialPMF_support _ _ _ hq
      have hrest : (fun s => lvlAuxF b v (Fin.cons (q.1 ⟨0, by omega⟩) s)) =
          lvlAuxF (!b) (Fin.tail v) := by
        funext s
        rw [← identBit_zero b v q.1 h]
        exact lvlAuxF_cons_self b v s
      rw [ih (!b) (Fin.tail v) _ hrest (hp.2 _ ⟨q.1, h, rfl⟩)]
      simp only [PMF.bind_bind, PMF.pure_bind, padLast_cons]

/-- The complete oracle-driven procedure for a hidden word of length `m + 1`: the trial stages,
then the last bit and the decision bit from two evaluations of the last-level predicate on the
recovered prefix. The count is the total number of oracle calls. -/
noncomputable def accessibleFull {m : ℕ} (prev : (Fin (m + 1) → Bool) → Bool)
    (last : (Fin m → Bool) × Bool → Bool) (hp : StagePromise (flagAt 0) (m + 1) prev) :
    PMF (((Fin (m + 1) → Bool) × Bool) × ℕ) :=
  (accessibleRecover (m + 1) (flagAt 0) prev hp).bind fun s =>
    let queryPrefix : Fin m → Bool := fun i => s.1 i.castSucc
    let falseHit := last (queryPrefix, false)
    let trueHit := last (queryPrefix, true)
    PMF.pure ((Fin.snoc queryPrefix (if falseHit then false else true), falseHit || trueHit), s.2 + 2)

/-- The oracle-driven procedure is the Public word-indexed procedure with its decision bit
attached, whenever the penultimate predicate is the family's. -/
theorem accessibleFull_eq {m : ℕ} (prev : (Fin (m + 1) → Bool) → Bool)
    (last : (Fin m → Bool) × Bool → Bool) (w : Fin (m + 1) → Bool)
    (hprev : prev = evenBushPrev w) (hp : StagePromise (flagAt 0) (m + 1) prev) :
    accessibleFull prev last hp =
      (fullRecover last w).bind fun s =>
        PMF.pure ((s.1, last ((fun i : Fin m => s.1 i.castSucc), false) ||
          last ((fun i : Fin m => s.1 i.castSucc), true)), s.2) := by
  subst hprev
  unfold accessibleFull fullRecover
  rw [accessibleRecover_eq (m + 1) (flagAt 0) w (evenBushPrev w) rfl hp]
  simp only [PMF.bind_bind, PMF.pure_bind, Fin.snoc_castSucc]
  apply PMF.ext
  intro y
  simp only [PMF.bind_apply]
  refine tsum_congr fun s => ?_
  rw [show (fun i : Fin m => padLast (m + 1) s.1 i.castSucc) = (fun i => s.1 i.castSucc) from
    funext fun i => padLast_castSucc m s.1 i]

/-- Every outcome of the oracle-driven procedure recovers the hidden word, under the endpoint
premises. -/
theorem accessibleFull_recover {m : ℕ} (prev : (Fin (m + 1) → Bool) → Bool)
    (last : (Fin m → Bool) × Bool → Bool) (w : Fin (m + 1) → Bool)
    (hprev : prev = evenBushPrev w) (hp : StagePromise (flagAt 0) (m + 1) prev)
    (honehot : ∀ p : (Fin m → Bool) × Bool, last p = true →
      (∀ i : Fin m, p.1 i = w i.castSucc) ∧ p.2 = w (Fin.last m))
    (hw : last ⟨fun i => w i.castSucc, w (Fin.last m)⟩ = true)
    {o : ((Fin (m + 1) → Bool) × Bool) × ℕ}
    (ho : o ∈ (accessibleFull prev last hp).support) : o.1.1 = w := by
  rw [accessibleFull_eq prev last w hprev hp] at ho
  rw [PMF.mem_support_bind_iff] at ho
  obtain ⟨s, hs, ho'⟩ := ho
  rw [PMF.mem_support_pure_iff] at ho'
  rw [ho']
  exact fullRecover_correct last w honehot hw s hs

/-- A Boolean that holds exactly when a decidable proposition does equals its decision. -/
theorem bool_eq_decide_of_iff {P : Prop} [Decidable P] {b : Bool} (h : b = true ↔ P) :
    b = decide P := by
  cases b with
  | true => simpa using h.mp rfl
  | false =>
      have hnp : ¬ P := fun hp => absurd (h.mpr hp) (by simp)
      simpa using hnp

/-- The decision bit of every outcome answers the decision question of the last level: whether
any pair passes it. -/
theorem accessibleFull_decides {m : ℕ} (prev : (Fin (m + 1) → Bool) → Bool)
    (last : (Fin m → Bool) × Bool → Bool) (w : Fin (m + 1) → Bool)
    (hprev : prev = evenBushPrev w) (hp : StagePromise (flagAt 0) (m + 1) prev)
    (hpromise : ∀ p : (Fin m → Bool) × Bool, last p = true → ∀ i : Fin m, p.1 i = w i.castSucc)
    {o : ((Fin (m + 1) → Bool) × Bool) × ℕ}
    (ho : o ∈ (accessibleFull prev last hp).support) :
    o.1.2 = decide (∃ p : (Fin m → Bool) × Bool, last p = true) := by
  rw [accessibleFull_eq prev last w hprev hp, PMF.mem_support_bind_iff] at ho
  obtain ⟨s, hs, ho'⟩ := ho
  rw [PMF.mem_support_pure_iff] at ho'
  rw [ho']
  unfold fullRecover at hs
  rw [PMF.mem_support_bind_iff] at hs
  obtain ⟨s', hs', hs2⟩ := hs
  rw [PMF.mem_support_pure_iff] at hs2
  subst hs2
  dsimp only
  simp only [Fin.snoc_castSucc]
  have hpre : ∀ i : Fin m, s'.1 i.castSucc = w i.castSucc := fun i =>
    trialRecover_correct (m + 1) (flagAt 0) w s' hs' i.castSucc (by
      have hi : (i : ℕ) < m := i.isLt
      simp only [Fin.val_castSucc]
      omega)
  rw [show (fun i : Fin m => s'.1 i.castSucc) = (fun i => w i.castSucc) from funext hpre]
  refine bool_eq_decide_of_iff ?_
  rw [Bool.or_eq_true]
  exact (endpoint_decides last w hpromise).symm

/-- The expectation of a pure continuation only reads the mapped value. -/
theorem pexp_bind_pure {α β : Type} [DecidableEq β] (μ : PMF α) (f : α → β)
    (X : β → ℝ≥0∞) :
    pexp (μ.bind fun s => PMF.pure (f s)) X = pexp μ (fun s => X (f s)) := by
  rw [pexp_bind]
  refine tsum_congr fun s => ?_
  rw [pexp_pure]
  exact mul_comm _ _

/-- The expected number of calls of the oracle-driven procedure is the Public budget. -/
theorem accessibleFull_exp {m : ℕ} (prev : (Fin (m + 1) → Bool) → Bool)
    (last : (Fin m → Bool) × Bool → Bool) (w : Fin (m + 1) → Bool)
    (hprev : prev = evenBushPrev w) (hp : StagePromise (flagAt 0) (m + 1) prev) :
    pexp (accessibleFull prev last hp) (fun o => ((o.2 : ℕ) : ℝ≥0∞)) ≤
      ((4 * m + 2 : ℕ) : ℝ≥0∞) := by
  rw [accessibleFull_eq prev last w hprev hp, pexp_bind_pure]
  exact fullRecover_exp last w

/-! ### The randomized process is not a deterministic query tree -/

/-- The failure mass of a level-predicate stage is positive: a query that differs from the word
in the first position is never informative. -/
theorem trialFail_lvlAuxF_ne_zero {r : ℕ} (b : Bool) (v : Fin (r + 2) → Bool) :
    trialFail (lvlAuxF b v) (!b) ≠ 0 := by
  rw [trialFail_eq_failCard _ _ (tailNonempty b v)]
  refine mul_ne_zero ?_ (by simp)
  have ht : lvlAuxF b v (Fin.cons (!(v ⟨0, by omega⟩)) (Fin.tail v)) ≠ !b := by
    rw [lvlAuxF_step]
    show (if v ⟨0, by omega⟩ = !(v ⟨0, by omega⟩) then _ else b) ≠ !b
    rw [ite_eq_right (by cases v ⟨0, by omega⟩ <;> decide)]
    cases b <;> decide
  have hmem : Fin.cons (!(v ⟨0, by omega⟩)) (Fin.tail v) ∈
      Finset.univ.filter fun q : Fin (r + 2) → Bool => lvlAuxF b v q ≠ !b := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ht
  exact mod_cast Finset.card_ne_zero_of_mem hmem

/-- The word-indexed recovery is unbounded: with at least one trial stage, every bound on the
number of queries is exceeded by some record of positive mass. -/
theorem fullRecover_unbounded {k : ℕ} (fn : ((Fin (k + 1) → Bool) × Bool) → Bool)
    (w : Fin (k + 2) → Bool) (B : ℕ) :
    ∃ s ∈ (fullRecover fn w).support, B ≤ s.2 := by
  obtain ⟨q, hq⟩ := tailNonempty (flagAt 0) w
  obtain ⟨s₀, hs₀⟩ := (trialRecover (k + 1) (!(flagAt 0)) (Fin.tail w)).support_nonempty
  have hq' : (q, B) ∈
      (trialPMF (lvlAuxF (flagAt 0) w) (!(flagAt 0)) (tailNonempty (flagAt 0) w)).support := by
    rw [PMF.mem_support_iff]
    show (if lvlAuxF (flagAt 0) w q = !(flagAt 0) then trialFail _ _ ^ B * _ else 0) ≠ 0
    rw [ite_eq_left hq]
    exact mul_ne_zero (pow_ne_zero _ (trialFail_lvlAuxF_ne_zero _ _)) (by simp)
  have hs : (Fin.cons (q ⟨0, by omega⟩) s₀.1, B + 1 + s₀.2) ∈
      (trialRecover (k + 2) (flagAt 0) w).support := by
    simp only [trialRecover, PMF.mem_support_bind_iff]
    exact ⟨(q, B), hq', ⟨s₀, hs₀, mem_support_pure_eq rfl⟩⟩
  refine ⟨(Fin.snoc (fun i : Fin (k + 1) => (Fin.cons (q ⟨0, by omega⟩) s₀.1 : Fin (k + 2) → Bool) i.castSucc)
      (if fn ((fun i : Fin (k + 1) => (Fin.cons (q ⟨0, by omega⟩) s₀.1 : Fin (k + 2) → Bool) i.castSucc), false)
        then false else true), B + 1 + s₀.2 + 2), ?_, by omega⟩
  unfold fullRecover
  rw [PMF.mem_support_bind_iff]
  exact ⟨_, hs, mem_support_pure_eq rfl⟩

/-- The word-indexed recovery is a random process with unbounded stopping time, not the run of
a deterministic finite-depth query tree. -/
theorem fullRecover_ne_run {k : ℕ} (fn : ((Fin (k + 1) → Bool) × Bool) → Bool)
    (w : Fin (k + 2) → Bool) {I A : Type} [Fintype A] (oracle : I → A)
    (tree : QueryTree I A (Fin (k + 2) → Bool)) :
    fullRecover fn w ≠ PMF.pure (run oracle tree) := by
  intro h
  obtain ⟨s, hs, hle⟩ := fullRecover_unbounded fn w ((run oracle tree).2 + 1)
  rw [h, PMF.mem_support_pure_iff] at hs
  rw [← hs] at hle
  have := run_queries_le_depth oracle tree
  omega

/-- The oracle-driven procedure is unbounded. -/
theorem accessibleFull_unbounded {k : ℕ} (prev : (Fin (k + 2) → Bool) → Bool)
    (last : ((Fin (k + 1) → Bool) × Bool) → Bool) (w : Fin (k + 2) → Bool)
    (hprev : prev = evenBushPrev w) (hp : StagePromise (flagAt 0) (k + 2) prev) (B : ℕ) :
    ∃ o ∈ (accessibleFull prev last hp).support, B ≤ o.2 := by
  obtain ⟨s, hs, hle⟩ := fullRecover_unbounded last w B
  refine ⟨((s.1, last ((fun i : Fin (k + 1) => s.1 i.castSucc), false) ||
    last ((fun i : Fin (k + 1) => s.1 i.castSucc), true)), s.2), ?_, hle⟩
  rw [accessibleFull_eq prev last w hprev hp]
  exact mem_support_bind hs (mem_support_pure_eq rfl)

/-- The oracle-driven procedure is not the run of a deterministic finite-depth query tree. -/
theorem accessibleFull_ne_run {k : ℕ} (prev : (Fin (k + 2) → Bool) → Bool)
    (last : ((Fin (k + 1) → Bool) × Bool) → Bool) (w : Fin (k + 2) → Bool)
    (hprev : prev = evenBushPrev w) (hp : StagePromise (flagAt 0) (k + 2) prev)
    {I A : Type} [Fintype A] (oracle : I → A)
    (tree : QueryTree I A ((Fin (k + 2) → Bool) × Bool)) :
    accessibleFull prev last hp ≠ PMF.pure (run oracle tree) := by
  intro h
  obtain ⟨o, ho, hle⟩ :=
    accessibleFull_unbounded prev last w hprev hp ((run oracle tree).2 + 1)
  rw [h, PMF.mem_support_pure_iff] at ho
  rw [← ho] at hle
  have := run_queries_le_depth oracle tree
  omega

end Qatlib.Papers.DecisionTrees97.ClassicalWord.AccessibleOracle
