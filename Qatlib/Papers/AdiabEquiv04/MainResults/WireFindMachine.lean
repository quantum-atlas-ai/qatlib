/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabEquiv04.MainResults.ClockStackStages
public import Qatlib.Papers.AdiabEquiv04.MainResults.WireCopyMachine

@[expose] public section

/-!
# Native search for the first occurrence of a binary wire

The machine keeps its query, consumes successive table fields,
and stops with a unary rank counter at the first match.
-/

set_option autoImplicit false

open Turing StateTransition
open Turing.TM2.Stmt

namespace Qatlib.Papers.AdiabEquiv04.MainResults.WireNormalize

namespace NativeFind

/-- The copier work stacks, remaining table, and rank counter. -/
abbrev Stack := Fin 3 ⊕ Fin 2

/-- The copier, the comparator, and the control hand-offs. -/
abbrev Label := Bool ⊕ (NativeCmp.Label ⊕ Bool)

/-- The first comparator stack is the copied key, followed by the
unread table. Other stacks pass unchanged through that stage. -/
def cmpOrder : Stack ≃ Bool ⊕ Fin 3 where
  toFun
    | .inl i => if i = 2 then .inl false else .inr i
    | .inr j => if j = 0 then .inl true else .inr 2
  invFun
    | .inl right => if right then .inr 0 else .inl 2
    | .inr i => if i = 2 then .inr 1 else .inl i
  left_inv s := by
    rcases s with i | j
    · fin_cases i <;> rfl
    · fin_cases j <;> rfl
  right_inv s := by
    rcases s with b | i
    · cases b <;> rfl
    · fin_cases i <;> rfl

/-- The copier starts with its ordinary entry label. -/
def beginCopy : Label := .inl false

/-- The start and finish controls of the comparison stage. -/
def control (finished : Bool) : Label := .inr (.inr finished)

/-- Inject a comparator label into the complete search control. -/
def compareLabel (l : NativeCmp.Label) : Label := .inr (.inl l)

/-- Exact finite control for a search, incrementing the rank only
after a failed comparison. -/
def program : Label → TM2.Stmt (fun _ : Stack => Bool) Label NativeCmp.Memory
  | .inl l => extendBoolStatement Sum.inl Sum.inl (control false) (NativeCopy.program l)
  | .inr (.inl l) =>
    extendBoolStatement (fun j => cmpOrder.symm (.inl j)) compareLabel
      (control true) (NativeCmp.program l)
  | .inr (.inr false) =>
    load (fun _ => NativeCmp.verdict true) (goto (fun _ => compareLabel .both))
  | .inr (.inr true) =>
    branch (fun s => s.1) (load (fun _ => NativeCopy.save none) halt)
      (push (.inr 1) (fun _ => true) <|
        load (fun _ => NativeCopy.save none) (goto (fun _ => beginCopy)))

/-- The fixed machine uses the search stacks with their finite control. -/
abbrev machine : FinTM2 where
  K := Stack
  k₀ := .inl 0
  k₁ := .inr 1
  Γ _ := Bool
  Λ := Label
  main := beginCopy
  σ := NativeCmp.Memory
  initialState := NativeCopy.save none
  m := program

/-- The scratch stack is empty between search stages. -/
def contents (query copied table rank : List Bool) : Stack → List Bool :=
  Sum.elim (NativeCopy.contents query [] copied) (fun j => if j = 0 then table else rank)

/-- The exact configuration of a search at one boundary between stages. -/
def cfg (label : Option Label) (memory : NativeCmp.Memory) (query copied table rank : List Bool) :
    machine.Cfg :=
  ⟨label, memory, contents query copied table rank⟩

/-- The search execution relation counts native transitions. -/
def At (steps : ℕ) (a b : machine.Cfg) : Prop :=
  (flip bind machine.step)^[steps] (some a) = some b

/-- Lift one native transition. -/
theorem At.one {a b : machine.Cfg} (h : machine.step a = some b) : At 1 a b := h

/-- Consecutive executions add their transition counts. -/
theorem At.append {m n : ℕ} {a b c : machine.Cfg} (h : At m a b) (g : At n b c) :
    At (m + n) a c := by
  unfold At at *
  rw [Nat.add_comm m n, Function.iterate_add_apply, h, g]

/-- The embedded copier preserves the query and the rest of the search state. -/
private theorem copy (key : Key) (queryTail table rank : List Bool) :
    At (3 * key.length + 3)
      (cfg (some beginCopy) (NativeCopy.save none) (keyCode key ++ queryTail) [] table rank)
      (cfg (some (control false)) (NativeCopy.save none)
        (keyCode key ++ queryTail) (keyCode key) table rank) := by
  have h := extend_bool_execution (Equiv.refl Stack) Sum.inl (control false)
    (fun j => if j = 0 then table else rank) NativeCopy.program program (fun _ => rfl)
    (3 * key.length + 3) _ _ (NativeCopy.copies key queryTail [])
  rw [List.append_nil] at h
  exact h

/-- The extra stacks in the comparator stage hold the original query,
the copier's empty temporary stack, and the unary rank. -/
private def cmpExtra (query rank : List Bool) (i : Fin 3) : List Bool :=
  if i = 0 then query else if i = 1 then [] else rank

/-- Embedding a comparator configuration gives its designated
two working stacks without moving the other lists. -/
private theorem cmp_cfg (label : Option NativeCmp.Label) (agree : Bool)
    (query left right rank : List Bool) :
    extendBoolConfiguration cmpOrder compareLabel (control true) (cmpExtra query rank)
        (NativeCmp.cfg label agree left right) =
      cfg (some (label.elim (control true) compareLabel)) (NativeCmp.verdict agree)
        query left right rank := by
  unfold extendBoolConfiguration cfg
  congr 1
  funext j
  rcases j with i | k
  · fin_cases i <;> rfl
  · fin_cases k <;> rfl

/-- A comparison consumes the current table field and reaches its
decision without modifying the permanent query or rank. -/
private theorem compare (key current : Key) (query tableTail rank : List Bool) :
    At (max key.length current.length + 1)
      (cfg (some (compareLabel .both)) (NativeCmp.verdict true)
        query (keyCode key) (keyCode current ++ tableTail) rank)
      (cfg (some (control true)) (NativeCmp.verdict (decide (key = current)))
        query [] tableTail rank) := by
  have h := extend_bool_execution cmpOrder compareLabel (control true) (cmpExtra query rank)
    NativeCmp.program program (fun _ => rfl) (max key.length current.length + 1) _ _
    (NativeCmp.compares key current [] tableTail true)
  rw [cmp_cfg, cmp_cfg, List.append_nil, Bool.true_and] at h
  exact h

/-- Updating the rank counter does not affect the query or table. -/
private theorem upd_rank (query copied table rank extra : List Bool) :
    Function.update (contents query copied table rank) (.inr 1) extra =
      contents query copied table extra := by
  funext j
  rcases j with i | k
  · fin_cases i <;> rfl
  · fin_cases k <;> rfl

attribute [local simp] machine cfg FinTM2.step program Turing.TM2.step Turing.TM2.stepAux
  control compareLabel beginCopy NativeCmp.verdict NativeCopy.save upd_rank

/-- The finite control sets the comparison verdict before the scan. -/
private theorem begin_cmp (query copied table rank : List Bool) :
    At 1
      (cfg (some (control false)) (NativeCopy.save none) query copied table rank)
      (cfg (some (compareLabel .both)) (NativeCmp.verdict true) query copied table rank) := by
  apply At.one
  rfl

/-- The failed search branch increases the counter by one and retries. -/
private theorem miss (query table rank : List Bool) :
    At 1
      (cfg (some (control true)) (NativeCmp.verdict false) query [] table rank)
      (cfg (some beginCopy) (NativeCopy.save none) query [] table (true :: rank)) := by
  apply At.one
  simp
  rfl

/-- The successful search branch halts with the exact accumulated rank. -/
private theorem hit (query table rank : List Bool) :
    At 1
      (cfg (some (control true)) (NativeCmp.verdict true) query [] table rank)
      (cfg none (NativeCopy.save none) query [] table rank) := by
  apply At.one
  rfl

/-- The exact cycle cost for the current candidate field. -/
def cycle (key current : Key) : ℕ := 3 * key.length + 3 + 1 + (max key.length current.length + 1) + 1

/-- Search time up to the first match for a candidate list known to
contain the query. -/
def time (key : Key) : List Key → ℕ
  | [] => 0
  | x :: xs => cycle key x + if key = x then 0 else time key xs

/-- The complete search cost depends only on the bit lengths of the
key and the serialized table. -/
theorem time_le (key : Key) (table : List Key) :
    time key table ≤ (table.flatMap keyCode).length * (4 * key.length + 7) := by
  induction table with
  | nil => simp [time]
  | cons x xs ih =>
    let cost := 4 * key.length + 7
    have hmore : 2 * x.length ≤ (2 * x.length) * cost := by
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left (2 * x.length) (show 1 ≤ cost by
        dsimp [cost]
        omega)
    have hcycle : cycle key x ≤ (keyCode x).length * cost := by
      rw [key_size, Nat.add_mul, Nat.one_mul]
      unfold cycle
      dsimp [cost] at *
      omega
    have hrec : time key (x :: xs) ≤ cycle key x + time key xs := by
      rw [time]
      split <;> omega
    refine Nat.le_trans hrec ?_
    simpa only [List.flatMap_cons, List.length_append, Nat.add_mul, cost] using Nat.add_le_add hcycle ih

/-- The sum of the exact native search counts for the supplied keys is
quadratic in their combined bit length and that of the shared table. -/
theorem search_total_le (queries table : List Key) :
    (queries.map fun key => time key table).sum ≤
      (queries.flatMap keyCode).length * (7 * (table.flatMap keyCode).length) := by
  induction queries with
  | nil => simp
  | cons key rest ih =>
    have hsize : 4 * key.length + 7 ≤ 7 * (keyCode key).length := by
      rw [key_size]
      omega
    have hkey := Nat.le_trans (time_le key table) (Nat.mul_le_mul_left _ hsize)
    rw [show (table.flatMap keyCode).length * (7 * (keyCode key).length) =
      (keyCode key).length * (7 * (table.flatMap keyCode).length) by
      simp only [Nat.mul_assoc, Nat.mul_comm]] at hkey
    simpa only [List.map_cons, List.sum_cons, List.flatMap_cons, List.length_append, Nat.add_mul]
      using Nat.add_le_add hkey ih

/-- The query counter can prepend a popped unary bit on either side
of its all-true prefix. -/
private theorem rep_push (n : ℕ) (rank : List Bool) :
    List.replicate n true ++ true :: rank = true :: (List.replicate n true ++ rank) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [List.replicate_succ, List.cons_append, ih]

/-- One actual finite machine finds the first occurrence, preserves the
query, and returns the unary rank. The table suffix begins after the match. -/
theorem finds (key : Key) (queryTail rank : List Bool) (table : List Key) (h : key ∈ table) :
    At (time key table)
      (cfg (some beginCopy) (NativeCopy.save none) (keyCode key ++ queryTail) []
        (table.flatMap keyCode) rank)
      (cfg none (NativeCopy.save none) (keyCode key ++ queryTail) []
        ((table.drop (table.idxOf key + 1)).flatMap keyCode)
        (List.replicate (table.idxOf key) true ++ rank)) := by
  induction table generalizing rank with
  | nil => simp at h
  | cons x table ih =>
    let rest := table.flatMap keyCode
    let query := keyCode key ++ queryTail
    let candidates := keyCode x ++ rest
    have hstart := (copy key queryTail candidates rank).append
      (begin_cmp query (keyCode key) candidates rank)
    have hcomp := hstart.append (compare key x query rest rank)
    by_cases heq : key = x
    · subst x
      have hyes : decide (key = key) = true := by simp
      rw [hyes] at hcomp
      have hrun := hcomp.append (hit query rest rank)
      simpa [cycle, time, query, candidates, rest] using hrun
    · have hno : decide (key = x) = false := by simp [heq]
      rw [hno] at hcomp
      have hrun := hcomp.append (miss query rest rank)
      have hm : key ∈ table := (List.mem_cons.mp h).resolve_left heq
      have hrest := ih (true :: rank) hm
      have handoff := hrun.append hrest
      have hne : x ≠ key := Ne.symm heq
      simpa [cycle, time, query, candidates, rest, heq, hne, rep_push, List.replicate_succ] using handoff

end NativeFind

end Qatlib.Papers.AdiabEquiv04.MainResults.WireNormalize
