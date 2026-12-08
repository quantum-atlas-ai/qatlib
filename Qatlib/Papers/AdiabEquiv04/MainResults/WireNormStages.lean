/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabEquiv04.MainResults.WireNormMachine

@[expose] public section

/-!
# Exact serial wire-normalizer stages

The complete finite controller reuses the native copy and search
programs. This file identifies their exact boundaries in the outer
machine and verifies the local transitions between searches.
-/

set_option autoImplicit false

open Turing StateTransition

namespace Qatlib.Papers.AdiabEquiv04.MainResults.WireNormalize.NativeNorm

/-- The displayed stack contents at a boundary of the serial program. -/
structure Tapes where
  query : List Bool := []
  scratch : List Bool := []
  copied : List Bool := []
  candidates : List Bool := []
  rank : List Bool := []
  master : List Bool := []
  rev : List Bool := []
  wireCount : List Bool := []
  gateCount : List Bool := []
  output : List Bool := []

/-- Read the stack corresponding to an address in the nested sum. -/
def Tapes.read (s : Tapes) : Stack → List Bool
  | .inl (.inl i) => if i = 0 then s.query else if i = 1 then s.scratch else s.copied
  | .inl (.inr j) => if j = 0 then s.candidates else s.rank
  | .inr k =>
    if k = 0 then s.master
    else if k = 1 then s.rev
    else if k = 2 then s.wireCount
    else if k = 3 then s.gateCount
    else s.output

/-- Replace the displayed tape at one concrete address. -/
def Tapes.write (s : Tapes) (bits : List Bool) : Stack → Tapes
  | .inl (.inl i) =>
    if i = 0 then {s with query := bits}
    else if i = 1 then {s with scratch := bits}
    else {s with copied := bits}
  | .inl (.inr j) => if j = 0 then {s with candidates := bits} else {s with rank := bits}
  | .inr k =>
    if k = 0 then {s with master := bits}
    else if k = 1 then {s with rev := bits}
    else if k = 2 then {s with wireCount := bits}
    else if k = 3 then {s with gateCount := bits}
    else {s with output := bits}

/-- A native stack update has exactly the displayed effect. -/
theorem Tapes.upd_read (s : Tapes) (k : Stack) (bits : List Bool) :
    Function.update s.read k bits = (s.write bits k).read := by
  funext j
  rcases k with (i | b) | c <;> rcases j with (i' | b') | c'
  · fin_cases i <;> fin_cases i' <;> rfl
  · fin_cases i <;> fin_cases b' <;> rfl
  · fin_cases i <;> fin_cases c' <;> rfl
  · fin_cases b <;> fin_cases i' <;> rfl
  · fin_cases b <;> fin_cases b' <;> rfl
  · fin_cases b <;> fin_cases c' <;> rfl
  · fin_cases c <;> fin_cases i' <;> rfl
  · fin_cases c <;> fin_cases b' <;> rfl
  · fin_cases c <;> fin_cases c' <;> rfl

/-- Every outer stage begins with the finite working memory reset. -/
def cfg (label : Option Label) (s : Tapes) : machine.Cfg :=
  ⟨label, NativeCopy.save none, s.read⟩

/-- Exact execution in the assembled serial program. -/
def At (steps : ℕ) (a b : machine.Cfg) : Prop :=
  (flip bind machine.step)^[steps] (some a) = some b

/-- Lift one native step to its exact execution count. -/
theorem At.one {a b : machine.Cfg} (h : machine.step a = some b) : At 1 a b := h

/-- Consecutive native executions add their exact step counts. -/
theorem At.append {m n : ℕ} {a b c : machine.Cfg} (h : At m a b) (g : At n b c) :
    At (m + n) a c := by
  unfold At at *
  rw [Nat.add_comm m n, Function.iterate_add_apply, h, g]

/-- Expand the displayed initial copy configuration. -/
private theorem init_cfg (l : Option Bool) (s : Tapes) (bits : List Bool) :
    extendBoolConfiguration initOrder Label.initial (.check false)
        (fun j => s.read (initOrder.symm (.inr j))) (NativeBulk.cfg l s.query [] bits) =
      cfg (some (l.elim (.check false) Label.initial)) {s with scratch := [], master := bits} := by
  unfold extendBoolConfiguration cfg
  congr 1
  funext j
  rcases j with (i | b) | c
  · fin_cases i <;> rfl
  · fin_cases b <;> rfl
  · fin_cases c <;> rfl

/-- Copying the entire raw input leaves the query queue and the
permanent binary table in independent tapes. -/
theorem initial_copy (raw : List Bool) :
    At (2 * raw.length + 2) (cfg (some (.initial false)) {query := raw})
      (cfg (some (.check false)) {query := raw, master := raw}) := by
  let s : Tapes := {query := raw}
  have h := extend_bool_execution initOrder Label.initial (.check false)
    (fun j => s.read (initOrder.symm (.inr j))) NativeBulk.program program (fun _ => rfl)
    (2 * raw.length + 2) _ _ (NativeBulk.copies raw [])
  change _ = some (extendBoolConfiguration initOrder Label.initial (.check false)
    (fun j => s.read (initOrder.symm (.inr j))) (NativeBulk.cfg none s.query [] (raw ++ []))) at h
  rw [List.append_nil, init_cfg, init_cfg] at h
  exact h

/-- The fresh candidate table and empty scratch stack in the copy stage. -/
private theorem table_cfg (odd : Bool) (l : Option Bool) (s : Tapes) (bits : List Bool) :
    extendBoolConfiguration tableOrder (Label.table odd) (.search odd NativeFind.beginCopy)
        (fun j => s.read (tableOrder.symm (.inr j))) (NativeBulk.cfg l s.master [] bits) =
      cfg (some (l.elim (.search odd NativeFind.beginCopy) (Label.table odd)))
        {s with scratch := [], candidates := bits} := by
  unfold extendBoolConfiguration cfg
  congr 1
  funext j
  rcases j with (i | b) | c
  · fin_cases i <;> rfl
  · fin_cases b <;> rfl
  · fin_cases c <;> rfl

/-- Prepare a fresh candidate table for the next query. -/
theorem copy_table (odd : Bool) (s : Tapes) :
    At (2 * s.master.length + 2)
      (cfg (some (.table odd false)) {s with scratch := [], candidates := []})
      (cfg (some (.search odd NativeFind.beginCopy)) {s with scratch := [], candidates := s.master}) := by
  have h := extend_bool_execution tableOrder (Label.table odd) (.search odd NativeFind.beginCopy)
    (fun j => s.read (tableOrder.symm (.inr j))) NativeBulk.program program (fun _ => rfl)
    (2 * s.master.length + 2) _ _ (NativeBulk.copies s.master [])
  rw [List.append_nil, table_cfg, table_cfg] at h
  exact h

/-- The search's work stacks and the remaining serial state follow
the existing order of the nested stack sum. -/
private theorem find_cfg (odd : Bool) (l : Option NativeFind.Label) (s : Tapes)
    (q c r : List Bool) :
    extendBoolConfiguration (Equiv.refl Stack) (Label.search odd) (.clear odd)
        (fun j => s.read (.inr j)) (NativeFind.cfg l (NativeCopy.save none) q [] c r) =
      cfg (some (l.elim (.clear odd) (Label.search odd)))
        {s with query := q, scratch := [], copied := [], candidates := c, rank := r} := by
  unfold extendBoolConfiguration cfg
  congr 1
  funext j
  rcases j with (i | b) | c'
  · fin_cases i <;> rfl
  · fin_cases b <;> rfl
  · fin_cases c' <;> rfl

/-- Run the exact native search in the outer controller. -/
theorem run_search (odd : Bool) (s : Tapes) (key : Key) (tail : List Bool)
    (table : List Key) (h : key ∈ table) :
    At (NativeFind.time key table)
      (cfg (some (.search odd NativeFind.beginCopy))
        {s with
          query := keyCode key ++ tail, scratch := [], copied := [],
          candidates := table.flatMap keyCode, rank := []})
      (cfg (some (.clear odd))
        {s with
          query := keyCode key ++ tail, scratch := [], copied := [],
          candidates := (table.drop (table.idxOf key + 1)).flatMap keyCode,
          rank := List.replicate (table.idxOf key) true}) := by
  have hrun := extend_bool_execution (Equiv.refl Stack) (Label.search odd) (.clear odd)
    (fun j => s.read (.inr j)) NativeFind.program program (fun _ => rfl)
    (NativeFind.time key table) _ _ (NativeFind.finds key tail [] table h)
  rw [List.append_nil, find_cfg, find_cfg] at hrun
  exact hrun

attribute [local simp] cfg NativeCopy.save FinTM2.step program Turing.TM2.step Turing.TM2.stepAux
  Tapes.read Tapes.write Tapes.upd_read keyCode List.replicate_succ

local macro "serial_step" : tactic => `(tactic| (apply At.one; simp; rfl))

/-- A nonempty query starts a new candidate copy. -/
theorem check_key (odd : Bool) (s : Tapes) (key : Key) :
    At 1 (cfg (some (.check odd)) {s with query := keyCode key ++ s.query})
      (cfg (some (.table odd false)) {s with query := keyCode key ++ s.query}) := by
  cases key <;> serial_step

/-- Discard the unused suffix of the candidate input. -/
theorem clear_cand (odd : Bool) (s : Tapes) (candidates : List Bool) :
    At (candidates.length + 1)
      (cfg (some (.clear odd)) {s with candidates := candidates})
      (cfg (some (.skip odd)) {s with candidates := []}) := by
  induction candidates with
  | nil => serial_step
  | cons b candidates ih =>
    have h : At 1 (cfg (some (.clear odd)) {s with candidates := b :: candidates})
        (cfg (some (.clear odd)) {s with candidates := candidates}) := by
      serial_step
    simpa only [List.length_cons, Nat.add_comm 1 (candidates.length + 1)] using h.append ih

/-- Skip one original binary query and update the width and complete
gate counts according to its parity. -/
theorem skip_key (odd : Bool) (s : Tapes) (key : Key) :
    At (key.length + 1)
      (cfg (some (.skip odd)) {s with query := keyCode key ++ s.query})
      (cfg (some (.emit odd)) {s with
        wireCount := true :: s.wireCount,
        gateCount := if odd then true :: s.gateCount else s.gateCount}) := by
  induction key with
  | nil => cases odd <;> serial_step
  | cons b key ih =>
    have h : At 1 (cfg (some (.skip odd)) {s with query := keyCode (b :: key) ++ s.query})
        (cfg (some (.skip odd)) {s with query := keyCode key ++ s.query}) := by
      serial_step
    simpa only [List.length_cons, Nat.add_comm 1 (key.length + 1)] using h.append ih

/-- Appending a true bit to either end of a unary run is equivalent. -/
theorem rep_push (n : ℕ) (out : List Bool) :
    List.replicate n true ++ true :: out = true :: (List.replicate n true ++ out) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [List.replicate_succ, List.cons_append, ih]

/-- Write the new unary rank onto the reversed output tape. -/
theorem emit_rank (odd : Bool) (s : Tapes) (r : ℕ) :
    At (r + 1) (cfg (some (.emit odd)) {s with rank := List.replicate r true})
      (cfg (some (.check (!odd))) {s with
        rank := [], rev := false :: (List.replicate r true ++ s.rev)}) := by
  induction r generalizing s with
  | zero => serial_step
  | succ r ih =>
    have h : At 1 (cfg (some (.emit odd)) {s with rank := List.replicate (r + 1) true})
        (cfg (some (.emit odd)) {s with rank := List.replicate r true, rev := true :: s.rev}) := by
      serial_step
    simpa only [Nat.add_comm 1 (r + 1), List.replicate_succ, List.cons_append, rep_push] using
      h.append (ih {s with rev := true :: s.rev})

end Qatlib.Papers.AdiabEquiv04.MainResults.WireNormalize.NativeNorm
