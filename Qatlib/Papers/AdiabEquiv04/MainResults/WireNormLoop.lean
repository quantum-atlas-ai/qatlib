/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabEquiv04.MainResults.WireNormStages

@[expose] public section

/-!
# Native iteration over the raw binary wire fields

Each query begins with the same immutable input table. A pair of
successive keys writes two first-occurrence ranks and advances the
clock's gate count once.
-/

set_option autoImplicit false

namespace Qatlib.Papers.AdiabEquiv04.MainResults.WireNormalize.NativeNorm

/-- The unary representation used by the existing endpoint compiler. -/
def unary (n : ℕ) : List Bool := List.replicate n true ++ [false]

/-- The unary word of the source key's first occurrence. -/
def rankWord (table : List Key) (key : Key) : List Bool :=
  unary (table.idxOf key)

/-- The rank word for each addressed source wire, in gate order. -/
def rankBits (table : List Key) (gates : List WirePair) : List Bool :=
  (fields gates).flatMap (rankWord table)

/-- Intermediate tapes between consecutive binary queries. -/
def loopTapes (table query rev width gates : List Bool) : Tapes :=
  {query := query, master := table, rev := rev, wireCount := width, gateCount := gates}

/-- Count one cycle, including making and discarding the fresh
candidate table and writing the unary rank. -/
def keyTime (table : List Key) (key : Key) : ℕ :=
  1 + (2 * (table.flatMap keyCode).length + 2) + NativeFind.time key table +
    ((table.drop (table.idxOf key + 1)).flatMap keyCode).length + 1 +
    (key.length + 1) + (table.idxOf key + 1)

/-- One binary field makes one native rank query, updates the header
counters, and writes its rank in reverse order. -/
theorem run_key (odd : Bool) (table : List Key) (key : Key) (member : key ∈ table)
    (queryTail rev width gates : List Bool) :
    At (keyTime table key)
      (cfg (some (.check odd))
        (loopTapes (table.flatMap keyCode) (keyCode key ++ queryTail) rev width gates))
      (cfg (some (.check (!odd)))
        (loopTapes (table.flatMap keyCode) queryTail ((rankWord table key).reverse ++ rev)
          (true :: width) (if odd then true :: gates else gates))) := by
  let s := loopTapes (table.flatMap keyCode) queryTail rev width gates
  let q := keyCode key ++ queryTail
  let i := table.idxOf key
  let pending := (table.drop (i + 1)).flatMap keyCode
  let stamp := List.replicate i true
  have h₁ := check_key odd s key
  have h₂ := copy_table odd {s with query := q}
  have h₃ := run_search odd s key queryTail table member
  have h₄ := clear_cand odd {s with query := q, rank := stamp} pending
  have h₅ := skip_key odd {s with rank := stamp} key
  have h₆ := emit_rank odd {s with
    wireCount := true :: width,
    gateCount := if odd then true :: gates else gates} i
  have hrun := (((((h₁.append h₂).append h₃).append h₄).append h₅).append h₆)
  simpa only [keyTime, loopTapes, rankWord, unary, List.reverse_append, List.reverse_singleton,
    List.reverse_replicate, List.cons_append, List.nil_append, Nat.add_assoc, s, q, i, stamp, pending] using hrun

/-- The exact serial mark-and-rank loop time for a list of gate pairs. -/
def loopTime (table : List Key) : List WirePair → ℕ
  | [] => 0
  | g :: gs => keyTime table g.1 + keyTime table g.2 + loopTime table gs

/-- The two input fields of the next pair are visited in order.
At every pair boundary the gate counter is the number of complete pairs. -/
theorem run_loop (table : List Key) (gates : List WirePair)
    (sub : ∀ key ∈ fields gates, key ∈ table) (rev width count : List Bool) :
    At (loopTime table gates)
      (cfg (some (.check false)) (loopTapes (table.flatMap keyCode) (inputCode gates) rev width count))
      (cfg (some (.check false)) (loopTapes (table.flatMap keyCode) [] ((rankBits table gates).reverse ++ rev)
        (List.replicate (2 * gates.length) true ++ width)
        (List.replicate gates.length true ++ count))) := by
  induction gates generalizing rev width count with
  | nil => rfl
  | cons g gs ih =>
    have hA : g.1 ∈ table := sub _ (by simp [fields])
    have hB : g.2 ∈ table := sub _ (by simp [fields])
    have htail : ∀ key ∈ fields gs, key ∈ table := by
      intro key h
      apply sub key
      simp only [fields, List.flatMap_cons, List.cons_append, List.mem_cons]
      exact Or.inr (Or.inr h)
    let rest := inputCode gs
    let out₁ := (rankWord table g.1).reverse ++ rev
    let out₂ := (rankWord table g.2).reverse ++ out₁
    have h₁ := run_key false table g.1 hA (keyCode g.2 ++ rest) rev width count
    have h₂ := run_key true table g.2 hB rest out₁ (true :: width) count
    have h₃ := ih htail out₂ (true :: true :: width) (true :: count)
    have hw : List.replicate (2 * gs.length) true ++ true :: true :: width =
        List.replicate (2 * (gs.length + 1)) true ++ width := by
      change List.replicate (2 * gs.length) true ++ (List.replicate 2 true ++ width) = _
      rw [← List.append_assoc, ← List.replicate_add, Nat.mul_succ]
    have hg : List.replicate gs.length true ++ true :: count =
        List.replicate (gs.length + 1) true ++ count := by
      change List.replicate gs.length true ++ (List.replicate 1 true ++ count) = _
      rw [← List.append_assoc, ← List.replicate_add]
    have hrun := (h₁.append h₂).append h₃
    simpa [loopTime, rankBits, inputCode, fields, rest, out₁, out₂, List.reverse_append,
      List.append_assoc, hw, hg] using hrun

end Qatlib.Papers.AdiabEquiv04.MainResults.WireNormalize.NativeNorm
