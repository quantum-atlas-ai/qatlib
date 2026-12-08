/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Tactic.Linarith
public import Qatlib.Papers.AdiabEquiv04.MainResults.WireNormRun

@[expose] public section

/-!
# Polynomial time on the original binary wire fields

The counts measure native transitions. The bound depends on the
number of input bits, even if the original numeric wire labels are
arbitrarily large.
-/

set_option autoImplicit false

open Turing

namespace Qatlib.Papers.AdiabEquiv04.MainResults.WireNormalize.NativeNorm

/-- A key's bit count is bounded by that of a table containing it. -/
private theorem key_le_table (key : Key) (table : List Key) (h : key ∈ table) :
    key.length ≤ (table.flatMap keyCode).length := by
  induction table with
  | nil => simp at h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with h | h
    · subst x
      simp only [List.flatMap_cons, List.length_append, key_size]
      omega
    · have hn := ih h
      simp only [List.flatMap_cons, List.length_append]
      omega

/-- A suffix has at most the original table's encoded length. -/
private theorem table_drop_le (table : List Key) (i : ℕ) :
    ((table.drop i).flatMap keyCode).length ≤ (table.flatMap keyCode).length := by
  have h := congrArg (fun ls => (ls.flatMap keyCode).length) (List.take_append_drop i table)
  simp only [List.flatMap_append, List.length_append] at h
  omega

/-- Overhead for the actual table copy, discard and rank write is
linear in the input table size for each query. -/
private theorem overhead_le (key : Key) (table : List Key) (h : key ∈ table) :
    keyTime table key ≤ NativeFind.time key table + 5 * (table.flatMap keyCode).length + 6 := by
  have hkey := key_le_table key table h
  have hdrop := table_drop_le table (table.idxOf key + 1)
  have hindex := List.idxOf_lt_length_of_mem h
  have hfields := field_count_le table
  unfold keyTime
  omega

/-- The total rank loop counts its per-key cycles in the source order. -/
private theorem loop_as_sum (table : List Key) (gates : List WirePair) :
    loopTime table gates = ((fields gates).map (keyTime table)).sum := by
  induction gates with
  | nil => rfl
  | cons g gs ih =>
    change keyTime table g.1 + keyTime table g.2 + loopTime table gs =
      (([g.1, g.2] ++ fields gs).map (keyTime table)).sum
    simp [ih, Nat.add_assoc]

/-- Sum the overhead in the same bit-level resource model. -/
private theorem sum_overhead (table queries : List Key)
    (sub : ∀ key ∈ queries, key ∈ table) :
    (queries.map (keyTime table)).sum ≤
      (queries.map (fun key => NativeFind.time key table)).sum +
        queries.length * (5 * (table.flatMap keyCode).length + 6) := by
  induction queries with
  | nil => simp
  | cons key rest ih =>
    have hkey := overhead_le key table (sub key List.mem_cons_self)
    have hrest := ih (fun x h => sub x (List.mem_cons_of_mem key h))
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    rw [Nat.succ_mul rest.length (5 * (table.flatMap keyCode).length + 6)]
    omega

/-- The full pair loop runs in quadratic time in the serialized input. -/
theorem loop_time_le (gates : List WirePair) :
    loopTime (fields gates) gates ≤
      12 * (inputCode gates).length ^ 2 + 6 * (inputCode gates).length := by
  let table := fields gates
  let p := (inputCode gates).length
  have hfields : table.length ≤ p := field_count_le table
  have hsum : (table.map (keyTime table)).sum ≤ (table.map (fun key => NativeFind.time key table)).sum +
      table.length * (5 * p + 6) :=
    sum_overhead table table (fun _ h => h)
  have hsearch : (table.map (fun key => NativeFind.time key table)).sum ≤ p * (7 * p) :=
    NativeFind.search_total_le table table
  have hproduct := Nat.mul_le_mul_right (5 * p + 6) hfields
  rw [loop_as_sum]
  change (table.map (keyTime table)).sum ≤ 12 * p ^ 2 + 6 * p
  nlinarith only [hsum, hsearch, hproduct]

/-- Every emitted unary rank fits in one bit per original address
field. This counts output bits, separately from native transitions. -/
theorem payload_le (gates : List WirePair) :
    (rankBits (fields gates) gates).length ≤ (inputCode gates).length ^ 2 := by
  let table := fields gates
  let p := (inputCode gates).length
  have hfields : table.length ≤ p := field_count_le table
  have hword (key : Key) (h : key ∈ table) : (rankWord table key).length ≤ p := by
    have hi := List.idxOf_lt_length_of_mem h
    simp only [rankWord, unary, List.length_append, List.length_replicate, List.length_singleton]
    omega
  have hconcat (queries : List Key) (hsub : ∀ key ∈ queries, key ∈ table) :
      (queries.flatMap (rankWord table)).length ≤ queries.length * p := by
    induction queries with
    | nil => simp
    | cons key rest ih =>
      have h₁ := hword key (hsub key List.mem_cons_self)
      have h₂ := ih (fun x h => hsub x (List.mem_cons_of_mem key h))
      simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
      omega
  change (table.flatMap (rankWord table)).length ≤ p ^ 2
  exact (hconcat table (fun _ h => h)).trans (by
    rw [pow_two]
    exact Nat.mul_le_mul_right p hfields)

/-- The complete native normalizer is quadratic in raw input bits. -/
theorem total_time_le (gates : List WirePair) :
    totalTime gates ≤ 32 * ((inputCode gates).length + 1) ^ 2 := by
  let p := (inputCode gates).length
  have hcount : 2 * gates.length ≤ p := by
    rw [← field_length]
    exact field_count_le (fields gates)
  have he : gates.length - 1 + 1 ≤ p + 1 := by omega
  have hlo : loopTime (fields gates) gates ≤ 12 * p ^ 2 + 6 * p := loop_time_le gates
  have hpay : (rankBits (fields gates) gates).length ≤ p ^ 2 := payload_le gates
  change (2 * p + 2) + loopTime (fields gates) gates + 1 + (p + 1) +
    ((rankBits (fields gates) gates).length + 1) + (gates.length - 1 + 1) + (2 * gates.length + 1) ≤
      32 * (p + 1) ^ 2
  nlinarith only [hcount, he, hlo, hpay, Nat.zero_le p]

/-- A single finite machine computes the normalization in polynomial
time in the original serialized binary wire description. -/
noncomputable def normalizerPoly :
    TM2ComputableInPolyTime inputCode (id : List Bool → List Bool) outputBits where
  tm := machine
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := Polynomial.C 32 * (Polynomial.X + 1) ^ 2
  outputsFun gates := {
    steps := totalTime gates
    evals_in_steps := by
      change (flip bind machine.step)^[totalTime gates]
        (some (initList machine (List.map id (inputCode gates)))) =
        some (haltList machine (List.map id (outputBits gates)))
      rw [List.map_id, List.map_id]
      exact runs gates
    steps_le_m := by simpa using total_time_le gates
  }

end Qatlib.Papers.AdiabEquiv04.MainResults.WireNormalize.NativeNorm
