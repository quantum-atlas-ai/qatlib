/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabEquiv04.MainResults.WireNormLoop

@[expose] public section

/-!
# Exact binary-to-unary wire normalization

The serial machine receives the raw marked binary wire fields and
halts with both unary headers and the complete unary wire-pair stream.
-/

set_option autoImplicit false

open Turing

namespace Qatlib.Papers.AdiabEquiv04.MainResults.WireNormalize.NativeNorm

attribute [local simp] cfg NativeCopy.save FinTM2.step program Turing.TM2.step Turing.TM2.stepAux
  Tapes.read Tapes.write Tapes.upd_read List.replicate_succ

local macro "finish_step" : tactic => `(tactic| (apply At.one; simp; rfl))

/-- An empty query tape begins the last output phase. -/
private theorem check_empty (s : Tapes) :
    At 1 (cfg (some (.check false)) {s with query := []})
      (cfg (some .clearTable) {s with query := []}) := by
  finish_step

/-- Discard the immutable input copy before halting. -/
private theorem clear_master (s : Tapes) (raw : List Bool) :
    At (raw.length + 1) (cfg (some .clearTable) {s with master := raw})
      (cfg (some .payload) {s with master := []}) := by
  induction raw with
  | nil => finish_step
  | cons b raw ih =>
    have h : At 1 (cfg (some .clearTable) {s with master := b :: raw})
        (cfg (some .clearTable) {s with master := raw}) := by
      finish_step
    simpa only [List.length_cons, Nat.add_comm 1 (raw.length + 1)] using h.append ih

/-- Reverse the payload into reading order, then write the adjacent
clock field's terminator and discard one token from the gate count. -/
private theorem write_payload (s : Tapes) (rev out : List Bool) :
    At (rev.length + 1) (cfg (some .payload) {s with rev := rev, output := out})
      (cfg (some .edges) {s with
        rev := [], output := false :: (rev.reverse ++ out), gateCount := s.gateCount.tail}) := by
  induction rev generalizing out with
  | nil => finish_step
  | cons b rev ih =>
    have h : At 1 (cfg (some .payload) {s with rev := b :: rev, output := out})
        (cfg (some .payload) {s with rev := rev, output := b :: out}) := by
      finish_step
    simpa only [List.length_cons, Nat.add_comm 1 (rev.length + 1), List.reverse_cons,
      List.append_assoc, List.singleton_append] using h.append (ih (b :: out))

/-- Write the adjacent clock count and the wire field's terminator. -/
private theorem write_edges (s : Tapes) (n : ℕ) (out : List Bool) :
    At (n + 1) (cfg (some .edges) {s with gateCount := List.replicate n true, output := out})
      (cfg (some .width) {s with
        gateCount := [], output := false :: (List.replicate n true ++ out)}) := by
  induction n generalizing out with
  | zero => finish_step
  | succ n ih =>
    have h : At 1
        (cfg (some .edges) {s with gateCount := List.replicate (n + 1) true, output := out})
        (cfg (some .edges) {s with gateCount := List.replicate n true, output := true :: out}) := by
      finish_step
    simpa only [Nat.add_comm 1 (n + 1), List.replicate_succ, List.cons_append, rep_push] using
      h.append (ih (true :: out))

/-- Write the wire width and halt with the complete encoded output. -/
private theorem write_width (s : Tapes) (n : ℕ) (out : List Bool) :
    At (n + 1) (cfg (some .width) {s with wireCount := List.replicate n true, output := out})
      (cfg none {s with wireCount := [], output := List.replicate n true ++ out}) := by
  induction n generalizing out with
  | zero => finish_step
  | succ n ih =>
    have h : At 1
        (cfg (some .width) {s with wireCount := List.replicate (n + 1) true, output := out})
        (cfg (some .width) {s with wireCount := List.replicate n true, output := true :: out}) := by
      finish_step
    simpa only [Nat.add_comm 1 (n + 1), List.replicate_succ, List.cons_append, rep_push] using
      h.append (ih (true :: out))

/-- Initial configuration for the native input alphabet. -/
private theorem norm_init (raw : List Bool) :
    initList machine raw = cfg (some (.initial false)) {query := raw} := by
  unfold initList cfg
  congr 1
  funext k
  rcases k with (i | j) | b
  · fin_cases i <;> rfl
  · fin_cases j <;> rfl
  · fin_cases b <;> rfl

/-- Final configuration with the output stack alone populated. -/
private theorem halt_cfg (out : List Bool) :
    haltList machine out = cfg none {output := out} := by
  unfold haltList cfg
  congr 1
  funext k
  rcases k with (i | j) | b
  · fin_cases i <;> rfl
  · fin_cases j <;> rfl
  · fin_cases b <;> rfl

/-- Bit stream consumed by the existing endpoint compiler. -/
def outputBits (gates : List WirePair) : List Bool :=
  unary (2 * gates.length) ++ unary (gates.length - 1) ++ rankBits (fields gates) gates

/-- Exact native running time from raw input through normalized output. -/
def totalTime (gates : List WirePair) : ℕ :=
  let p := (inputCode gates).length
  (2 * p + 2) + loopTime (fields gates) gates + 1 + (p + 1) +
    ((rankBits (fields gates) gates).length + 1) + (gates.length - 1 + 1) + (2 * gates.length + 1)

/-- The same fixed finite machine processes the whole raw binary
circuit and returns the normalized endpoint-compiler input exactly. -/
theorem runs (gates : List WirePair) :
    At (totalTime gates) (initList machine (inputCode gates)) (haltList machine (outputBits gates)) := by
  let raw := inputCode gates
  let payload := rankBits (fields gates) gates
  let n := 2 * gates.length
  let e := gates.length - 1
  let width := List.replicate n true
  let count := List.replicate gates.length true
  let decoded : Tapes := {rev := payload.reverse, wireCount := width, gateCount := count}
  let looped : Tapes := {decoded with master := raw}
  have h₁ := initial_copy raw
  have h₂ := run_loop (fields gates) gates (fun _ h => h) [] [] []
  simp only [List.append_nil] at h₂
  have h₃ := check_empty looped
  have h₄ := clear_master decoded raw
  have h₅ := write_payload {wireCount := width, gateCount := count} payload.reverse []
  rw [List.length_reverse, List.reverse_reverse, List.append_nil, List.tail_replicate] at h₅
  have h₆ := write_edges {wireCount := width} e (false :: payload)
  have h₇ := write_width {} n (false :: (List.replicate e true ++ false :: payload))
  rw [norm_init, halt_cfg]
  have hrun := ((((((h₁.append h₂).append h₃).append h₄).append h₅).append h₆).append h₇)
  simpa only [totalTime, outputBits, unary, List.append_assoc, List.singleton_append,
    List.cons_append, List.nil_append, raw, payload, n, e] using hrun

end Qatlib.Papers.AdiabEquiv04.MainResults.WireNormalize.NativeNorm
