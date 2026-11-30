/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Algebra.BigOperators.Group.List.Lemmas

@[expose] public section

/-!
# Completing factorization with a verified splitter

Section 5 of [Shor1997] reduces obtaining a proper factor to order finding, with classical
handling of even inputs and prime powers. Here the splitter supplies a candidate proper
factor for each composite input. The recursive procedure verifies the candidate, divides
exactly, and combines the prime leaves. The bound counts splitter invocations on each run,
including failures. Prime testing and the splitter's internal quantum and classical costs
are outside this count.

[Fixed source, pp. 15–16](https://arxiv.org/pdf/quant-ph/9508027v2#page=15).
-/

set_option autoImplicit false

namespace Qatlib.Papers.ShorFactoring97.FactorAlgorithm

/-- A candidate `d` is a proper factor of `n` when it divides `n` and is strictly between
one and `n`. -/
abbrev ProperFactor (n d : ℕ) : Prop := 1 < d ∧ d < n ∧ d ∣ n

/-- The exact quotient by a proper factor is also at least two and strictly smaller. -/
theorem proper_factor_quotient {n d : ℕ} (h : ProperFactor n d) :
    1 < n / d ∧ n / d < n := by
  have hm := Nat.div_mul_cancel h.2.2
  refine ⟨?_, Nat.div_lt_self (by omega) h.1⟩
  by_contra! hq
  have hb := Nat.mul_le_mul_right d hq
  rw [hm, one_mul] at hb
  omega

/-- A splitter is complete up to `n` if it supplies a valid candidate for every composite
input in that range. -/
def SplitterCompleteThrough (split : ℕ → Option ℕ) (n : ℕ) : Prop :=
  ∀ m, 2 ≤ m → m ≤ n → ¬ m.Prime → ∃ d, split m = some d ∧ ProperFactor m d

/-- The optional prime factorization and splitter count produced by a run. -/
structure FactorizationRun where
  /-- Prime factors including multiplicities when the run succeeds. -/
  factors : Option (List ℕ)
  /-- The number of requests made to the proper-factor splitter. -/
  splitterCalls : ℕ

/-- The unit has an empty factor list and a prime is its own factor list. -/
def directFactorization (n : ℕ) : Option (List ℕ) :=
  if n = 1 then some [] else if n.Prime then some [n] else none

/-- Obtain the direct result or process a certified proper split. The recursion consumes
one unit of depth at each split, with no calls at the depth limit. -/
def factorWithDepth (split : ℕ → Option ℕ) : ℕ → ℕ → FactorizationRun
  | 0, n => ⟨directFactorization n, 0⟩
  | fuel + 1, n =>
    match directFactorization n with
    | some ps => ⟨some ps, 0⟩
    | none =>
      if n < 2 then ⟨none, 0⟩ else
      match split n with
      | none => ⟨none, 1⟩
      | some d =>
        if ProperFactor n d then
          let left := factorWithDepth split fuel d
          let right := factorWithDepth split fuel (n / d)
          ⟨left.factors.bind (fun xs => right.factors.map (xs ++ ·)),
            1 + left.splitterCalls + right.splitterCalls⟩
        else ⟨none, 1⟩

/-- Run verified recursive factorization with depth allowance `n`. Successful splits always
decrease the input, and the per-run query bound is logarithmic in `n`. -/
def factorWithSplitter (split : ℕ → Option ℕ) (n : ℕ) : FactorizationRun :=
  factorWithDepth split n n

/-- The direct result has the original product and only prime factors. -/
private theorem direct_factorization_sound {n : ℕ} {ps : List ℕ}
    (h : directFactorization n = some ps) : ps.prod = n ∧ ∀ p ∈ ps, p.Prime := by
  unfold directFactorization at h
  by_cases h1 : n = 1
  · simp [h1] at h
    subst ps
    simp [h1]
  · by_cases hp : n.Prime
    · simp [h1, hp] at h
      subst ps
      simp [hp]
    · simp [h1, hp] at h

/-- A composite input at least two is at least four. -/
private theorem composite_four_le {n : ℕ} (h₂ : 2 ≤ n) (hp : ¬ n.Prime) : 4 ≤ n := by
  by_contra! h
  have hn : n = 2 ∨ n = 3 := by omega
  rcases hn with rfl | rfl
  · exact hp Nat.prime_two
  · exact hp Nat.prime_three

/-- A depth-limited run preserves prime-factor soundness and the binary product budget.
Depth at least `n` suffices for completeness on positive inputs with a valid splitter. -/
theorem factorization_depth_spec (split : ℕ → Option ℕ) (fuel n : ℕ) :
    let run := factorWithDepth split fuel n
    (∀ ps, run.factors = some ps → ps.prod = n ∧ ∀ p ∈ ps, p.Prime) ∧
    (2 ≤ n → 2 ^ (run.splitterCalls + 1) ≤ n) ∧
    (0 < n → n ≤ fuel → SplitterCompleteThrough split n → run.factors.isSome) := by
  induction fuel generalizing n with
  | zero =>
    dsimp [factorWithDepth]
    exact ⟨fun _ => direct_factorization_sound, by simp, by omega⟩
  | succ fuel ih =>
    dsimp only
    rw [factorWithDepth]
    cases hd : directFactorization n with
    | some ps =>
      simp only
      refine ⟨?_, by simp, by simp⟩
      intro qs hqs
      exact direct_factorization_sound (hd.trans hqs)
    | none =>
      simp only
      by_cases h₂ : n < 2
      · have hn : n = 0 := by
          have h1 : n ≠ 1 := by
            intro h
            simp [directFactorization, h] at hd
          omega
        simp [hn]
      have hprime : ¬ n.Prime := by
        intro hp
        simp [directFactorization, hp.ne_one, hp] at hd
      have hfour := composite_four_le (by omega : 2 ≤ n) hprime
      rw [ite_eq_right h₂]
      cases hs : split n with
      | none =>
        refine ⟨by simp, fun _ => hfour, ?_⟩
        intro _ _ h
        obtain ⟨d, hsd, _⟩ := h n (by omega) le_rfl hprime
        simp [hs] at hsd
      | some d =>
        dsimp only
        by_cases hv : ProperFactor n d
        · rw [ite_eq_left hv]
          obtain ⟨hdpos, hdlt, hdvd⟩ := hv
          obtain ⟨hqpos, hqlt⟩ := proper_factor_quotient (show ProperFactor n d from
            ⟨hdpos, hdlt, hdvd⟩)
          obtain ⟨hlsound, hlbudget, hlcomplete⟩ := ih d
          obtain ⟨hrsound, hrbudget, hrcomplete⟩ := ih (n / d)
          let left := factorWithDepth split fuel d
          let right := factorWithDepth split fuel (n / d)
          refine ⟨?_, ?_, ?_⟩
          · change ∀ ps, left.factors.bind (fun xs => right.factors.map (xs ++ ·)) = some ps →
              ps.prod = n ∧ ∀ p ∈ ps, p.Prime
            intro ps hps
            cases hl : left.factors with
            | none => simp [hl] at hps
            | some xs =>
              cases hr : right.factors with
              | none => simp [hl, hr] at hps
              | some ys =>
                simp [hl, hr] at hps
                subst ps
                obtain ⟨hx, hpx⟩ := hlsound xs hl
                obtain ⟨hy, hpy⟩ := hrsound ys hr
                constructor
                · rw [List.prod_append, hx, hy, Nat.mul_comm, Nat.div_mul_cancel hdvd]
                · intro p hm
                  rw [List.mem_append] at hm
                  exact hm.elim (hpx p) (hpy p)
          · intro _
            change 2 ^ (1 + left.splitterCalls + right.splitterCalls + 1) ≤ n
            calc
              _ = 2 ^ (left.splitterCalls + 1) * 2 ^ (right.splitterCalls + 1) := by
                rw [← pow_add]
                congr 1
                omega
              _ ≤ d * (n / d) := Nat.mul_le_mul (hlbudget (by omega)) (hrbudget (by omega))
              _ = n := by rw [Nat.mul_comm, Nat.div_mul_cancel hdvd]
          · intro _ hfuel h
            have hl : left.factors.isSome := hlcomplete (by omega) (by omega)
              (fun m hm hmd hmp => h m hm (hmd.trans hdlt.le) hmp)
            have hr : right.factors.isSome := hrcomplete (by omega) (by omega)
              (fun m hm hmq hmp => h m hm (hmq.trans hqlt.le) hmp)
            change (left.factors.bind fun xs => right.factors.map (xs ++ ·)).isSome
            cases hl' : left.factors <;> cases hr' : right.factors <;> simp_all
        · rw [ite_eq_right hv]
          refine ⟨by simp, fun _ => hfour, ?_⟩
          intro _ _ h
          obtain ⟨e, hse, he⟩ := h n (by omega) le_rfl hprime
          rw [hs, Option.some.injEq] at hse
          subst e
          exact (hv he).elim

/-- Every successful output is a prime factorization, and even a failed run makes at most
`floor(log₂ n) - 1` splitter calls for `n ≥ 2`. -/
theorem factorization_splitter_guarantee (split : ℕ → Option ℕ) (n : ℕ) (hn : 2 ≤ n) :
    let run := factorWithSplitter split n
    (∀ ps, run.factors = some ps → ps.prod = n ∧ ∀ p ∈ ps, p.Prime) ∧
    run.splitterCalls ≤ n.log2 - 1 ∧
    (SplitterCompleteThrough split n → run.factors.isSome) := by
  dsimp only
  obtain ⟨hsound, hbudget, hcomplete⟩ := factorization_depth_spec split n n
  have hb : (factorWithSplitter split n).splitterCalls + 1 ≤ n.log2 :=
    (Nat.le_log2 (by omega : n ≠ 0)).mpr (hbudget hn)
  exact ⟨hsound, by omega, fun h => hcomplete (by omega) le_rfl h⟩

end Qatlib.Papers.ShorFactoring97.FactorAlgorithm
