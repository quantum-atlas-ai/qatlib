/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout.PhaseCleanCompile
public import Mathlib.Data.Fin.Embedding
public import Mathlib.Data.Fin.Tuple.Basic

@[expose] public section

/-!
# Fresh wire addresses for straight-line phase arithmetic

The Boolean circuits of [Kitaev1995], Section 2.1, assign every operation
to a fresh wire. Here an instruction reads only earlier addresses by
typing. The circuit extraction assigns consecutive target wires and uses
the addressed clean compiler for the source quantum basis.
-/

set_option autoImplicit false
set_option warningAsError true

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit

namespace Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout

/-- A Boolean operation reading only the prefix of wires already assigned. -/
inductive PhaseFreshGate (n : ℕ) where
  | const (b : Bool)
  | unary (invert : Bool) (a : Fin n)
  | binary (op : PhaseBoolBinary) (a b : Fin n)

/-- The Boolean meaning of one operation on its available prefix. -/
def PhaseFreshGate.eval {n : ℕ} (g : PhaseFreshGate n) (x : Reg n) : Bool :=
  match g with
  | .const b => b
  | .unary inv a => inv ^^ x a
  | .binary op a b => op.eval (x a) (x b)

/-- The physical address of an instruction's newly allocated wire is `n`. -/
def PhaseFreshGate.address {n N : ℕ} (g : PhaseFreshGate n) (h : n+1 ≤ N) : PhaseBoolInstruction N :=
  let t := (Fin.last n).castLE h
  let e := fun i : Fin n => i.castLE (Nat.le_succ_of_le (Nat.le_refl n) |>.trans h)
  match g with
  | .const b => .const b t
  | .unary inv a => .unary inv (e a) t (fun he => (Nat.ne_of_lt a.isLt) (congrArg Fin.val he))
  | .binary op a b => .binary op (e a) (e b) t
      (fun he => (Nat.ne_of_lt a.isLt) (congrArg Fin.val he))
      (fun he => (Nat.ne_of_lt b.isLt) (congrArg Fin.val he))

/-- The concrete destination is exactly the first unused address. -/
private theorem phase_fresh_gate_target {n N : ℕ} (g : PhaseFreshGate n) (h : n+1 ≤ N) :
    (g.address h).target = (Fin.last n).castLE h := by
  cases g <;> rfl

/-- Every concrete control address precedes the destination. -/
private theorem phase_fresh_gate_reads_older {n N : ℕ} (g : PhaseFreshGate n) (h : n+1 ≤ N) :
    ∀ i ∈ (g.address h).controls, i.val < n := by
  cases g with
  | const b => simp [PhaseFreshGate.address, PhaseBoolInstruction.controls]
  | unary inv a =>
    intro i hi
    simp only [PhaseFreshGate.address, PhaseBoolInstruction.controls, List.mem_singleton] at hi
    rw [hi]
    exact a.isLt
  | binary op a b =>
    intro i hi
    simp only [PhaseFreshGate.address, PhaseBoolInstruction.controls, List.mem_cons,
      List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · exact a.isLt
    · exact b.isLt

/-- Evaluating the addressed instruction reads the same wires as the
Boolean operation on the smaller prefix. -/
private theorem phase_fresh_gate_address_value {n N : ℕ} (g : PhaseFreshGate n) (h : n+1 ≤ N)
    (x : Reg N) (y : Reg n) (hy : ∀ i : Fin n, x (i.castLE (by omega : n ≤ N)) = y i) :
    (g.address h).value x = g.eval y := by
  cases g with
  | const b => rfl
  | unary inv a =>
    change (inv ^^ x (a.castLE (by omega))) = (inv ^^ y a)
    rw [hy]
  | binary op a b =>
    change op.eval (x (a.castLE (by omega))) (x (b.castLE (by omega))) = op.eval (y a) (y b)
    rw [hy, hy]

/-- A typed sequence from an input prefix of size `n` to a live wire
prefix of size `m`. The `push` constructor allocates exactly one wire. -/
inductive PhaseFreshProgram : ℕ → ℕ → Type where
  | empty (n : ℕ) : PhaseFreshProgram n n
  | push {n m : ℕ} (p : PhaseFreshProgram n m) (g : PhaseFreshGate m) : PhaseFreshProgram n (m+1)

/-- Every program preserves the addresses of all its original wires. -/
theorem PhaseFreshProgram.bound {n m : ℕ} (p : PhaseFreshProgram n m) : n ≤ m := by
  induction p with
  | empty => exact le_rfl
  | push p _ ih => exact ih.trans (Nat.le_succ _)

/-- Evaluates the program on its input register, extending the register by
one Boolean value at each step. -/
def PhaseFreshProgram.run {n m : ℕ} (p : PhaseFreshProgram n m) (x : Reg n) : Reg m :=
  match p with
  | .empty _ => x
  | .push before g => let u := before.run x; Fin.snoc u (g.eval u)

/-- Concatenates programs with matching live-wire sizes. -/
def PhaseFreshProgram.then {n m k : ℕ} (p : PhaseFreshProgram n m) (q : PhaseFreshProgram m k) :
    PhaseFreshProgram n k :=
  match q with
  | .empty _ => p
  | .push before g => .push (p.then before) g

/-- Executing a concatenation first evaluates its initial program. -/
theorem phase_fresh_then_run {n m k : ℕ} (p : PhaseFreshProgram n m) (q : PhaseFreshProgram m k)
    (x : Reg n) : (p.then q).run x = q.run (p.run x) := by
  induction q with
  | empty => rfl
  | push before g ih => simp [PhaseFreshProgram.then, PhaseFreshProgram.run, ih]

/-- The values on the starting prefix survive all fresh updates. -/
theorem phase_fresh_old_value {n m : ℕ} (p : PhaseFreshProgram n m) (x : Reg n) (i : Fin n) :
    p.run x (i.castLE p.bound) = x i := by
  induction p with
  | empty => rfl
  | @push k before g ih =>
    have he : i.castLE (PhaseFreshProgram.push before g).bound = (i.castLE before.bound).castSucc := rfl
    rw [he, PhaseFreshProgram.run, Fin.snoc_castSucc, ih]

/-- Reads a list of wire addresses from a state. -/
def phaseReadWires {n : ℕ} (x : Reg n) (w : List (Fin n)) : List Bool := w.map x

/-- Assigns every operation of a program its physical address in the
larger register, retaining the topological order. -/
def PhaseFreshProgram.address {n m N : ℕ} (p : PhaseFreshProgram n m) (h : m ≤ N) :
    List (PhaseBoolInstruction N) :=
  match p with
  | .empty _ => []
  | @PhaseFreshProgram.push _ j before g =>
    before.address ((Nat.le_succ j).trans h) ++ [g.address h]

/-- A fresh program with `m-n` assignments occupies exactly `m-n`
workspace positions and emits one Boolean instruction per position. -/
theorem phase_fresh_address_length {n m N : ℕ} (p : PhaseFreshProgram n m) (h : m ≤ N) :
    (p.address h).length = m-n := by
  induction p with
  | empty => simp [PhaseFreshProgram.address]
  | push before g ih =>
    simp only [PhaseFreshProgram.address, List.length_append, List.length_singleton, ih]
    have hb := before.bound
    omega

/-- Each addressed target is inside the workspace, and every control
precedes that target. -/
theorem phase_fresh_address_range {n m N : ℕ} (p : PhaseFreshProgram n m) (h : m ≤ N) :
    ∀ g ∈ p.address h, n ≤ g.target.val ∧ g.target.val < m ∧ ∀ i ∈ g.controls, i.val < g.target.val := by
  induction p with
  | empty => simp [PhaseFreshProgram.address]
  | @push j before g ih =>
    intro a ha
    rcases List.mem_append.mp ha with hp | hl
    · obtain ⟨h₁, h₂, h₃⟩ := ih _ a hp
      exact ⟨h₁, h₂.trans (Nat.lt_succ_self _), h₃⟩
    · obtain rfl := List.mem_singleton.mp hl
      rw [phase_fresh_gate_target g h]
      exact ⟨before.bound, Nat.lt_succ_self _, phase_fresh_gate_reads_older g h⟩

/-- The compiler receives each physical target at most once. -/
theorem phase_fresh_address_nodup {n m N : ℕ} (p : PhaseFreshProgram n m) (h : m ≤ N) :
    ((p.address h).map PhaseBoolInstruction.target).Nodup := by
  induction p with
  | empty => simp [PhaseFreshProgram.address]
  | @push j before g ih =>
    simp only [PhaseFreshProgram.address, List.map_append, List.map_cons, List.map_nil,
      List.nodup_append, List.nodup_singleton, true_and]
    refine ⟨ih _, ?_⟩
    intro t ht u hu
    obtain rfl := List.mem_singleton.mp hu
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ht
    have hj := (phase_fresh_address_range before _ a ha).2.1
    rw [phase_fresh_gate_target g h]
    exact fun he => (Nat.ne_of_lt hj) (congrArg Fin.val he)

/-- Ordinary Boolean evaluation composes over lists of assignments. -/
private theorem phase_eval_boolean_append {n : ℕ} (a b : List (PhaseBoolInstruction n)) (x : Reg n) :
    phaseEvalBoolean (a++b) x = phaseEvalBoolean b (phaseEvalBoolean a x) := by
  induction a generalizing x with
  | nil => rfl
  | cons g gs ih => exact ih _

/-- The concrete address extraction evaluates the typed program on the
initial prefix and returns its live values at the same addresses. -/
theorem phase_fresh_address_eval {n m N : ℕ} (p : PhaseFreshProgram n m) (h : m ≤ N) (x : Reg N) :
    ∀ i : Fin m, (phaseEvalBoolean (p.address h) x) (i.castLE h) =
      (p.run (fun j => x (j.castLE (p.bound.trans h)))) i := by
  induction p with
  | empty => intro i; rfl
  | @push j before g ih =>
    let hj : j ≤ N := (Nat.le_succ j).trans h
    let z := phaseEvalBoolean (before.address hj) x
    let u := before.run (fun k => x (k.castLE (before.bound.trans hj)))
    have hzu : ∀ a : Fin j, z (a.castLE hj) = u a := ih _
    have hv : (g.address h).value z = g.eval u := phase_fresh_gate_address_value g h z u hzu
    intro i
    rw [PhaseFreshProgram.address, phase_eval_boolean_append]
    change Function.update z (g.address h).target ((g.address h).value z) (i.castLE h) =
      (Fin.snoc u (g.eval u) : Reg (j+1)) i
    rw [phase_fresh_gate_target g h, hv]
    induction i using Fin.lastCases with
    | last => rw [Function.update_self, Fin.snoc_last]
    | cast a =>
      rw [Function.update_of_ne (fun he => (Nat.ne_of_lt a.isLt) (congrArg Fin.val he)), Fin.snoc_castSucc]
      exact hzu a

/-- The live value wires precede a disjoint contiguous output bank. -/
def phaseFreshLayout {m d : ℕ} (outs : Fin d → Fin m) : PhaseOutputLayout (m+d) d where
  read i := (outs i).castAdd d
  out := Fin.natAddEmb m
  separate i j := fun h => by
    have he := congrArg Fin.val h
    change (outs i).val = m+j.val at he
    omega

/-- The actual `Q` word for the fresh program with a separate clean output copy. -/
noncomputable def phaseFreshCircuit {n m d : ℕ} (p : PhaseFreshProgram n m) (outs : Fin d → Fin m) :
    Circuit (Reg (m+d)) :=
  phaseCleanCircuit (p.address (Nat.le_add_right m d)) (phaseFreshLayout outs)

/-- The physical circuit uses at most six `Q` gates per assigned wire,
plus one copy gate per result, and has no oracle calls. -/
theorem phase_fresh_circuit_resources {n m d : ℕ} (p : PhaseFreshProgram n m) (outs : Fin d → Fin m) :
    let c := phaseFreshCircuit p outs
    IsUnitaryCircuit c ∧ QueryCount c = 0 ∧ GateCount c ≤ 6*(m-n)+d := by
  obtain ⟨hu, hq, _, hg⟩ := phase_clean_circuit_resources (p.address (Nat.le_add_right m d))
    (phaseFreshLayout outs)
  rw [phase_fresh_address_length] at hg
  exact ⟨hu, hq, hg⟩

/-- The physical circuit XORs the typed program's selected outputs into
the target bank and restores all input and workspace bits. -/
theorem phase_fresh_circuit_on_ket {n m d : ℕ} (p : PhaseFreshProgram n m) (outs : Fin d → Fin m)
    (x : Reg (m+d)) (hz : ∀ i : Fin (m+d), n ≤ i.val → i.val < m → x i = false) :
    let y := phaseRunClassical (phaseCleanWord (p.address (Nat.le_add_right m d)) (phaseFreshLayout outs)) x
    let x₀ : Reg n := fun j => x (j.castLE (p.bound.trans (Nat.le_add_right m d)))
    Run (1 : Matrix (Reg (m+d)) (Reg (m+d)) ℂ) (phaseFreshCircuit p outs) (Ket x) = Ket y ∧
      (∀ i : Fin (m+d), i.val < m → y i = x i) ∧
      (∀ j : Fin d, y (Fin.natAdd m j) = (x (Fin.natAdd m j) ^^ (p.run x₀) (outs j))) := by
  let h := Nat.le_add_right m d
  let c := p.address h
  let l := phaseFreshLayout outs
  have hzero : ∀ g ∈ c, x g.target = false := fun g hg =>
    let hg' := phase_fresh_address_range p h g hg
    hz _ hg'.1 hg'.2.1
  have hsep : ∀ g ∈ c, (∀ j, g.target ≠ l.out j) ∧ ∀ i ∈ g.controls, ∀ j, i ≠ l.out j := by
    intro g hg
    obtain ⟨_, ht, hi⟩ := phase_fresh_address_range p h g hg
    constructor
    · intro j he
      have hb := congrArg Fin.val he
      change g.target.val = m+j.val at hb
      omega
    · intro i hmem j he
      have hb := congrArg Fin.val he
      change i.val = m+j.val at hb
      have hilt := hi i hmem
      omega
  obtain ⟨hrun, hkeep, hcop⟩ := phase_clean_circuit_on_ket c l x
    (phase_fresh_address_nodup p h) hzero hsep
  refine ⟨hrun, ?_, ?_⟩
  · intro i hi
    apply hkeep
    intro j he
    have hb := congrArg Fin.val he
    change i.val = m+j.val at hb
    omega
  · intro j
    have he := hcop j
    have ht := phase_fresh_address_eval p h x (outs j)
    change _ = (x (Fin.natAdd m j) ^^ phaseEvalBoolean c x ((outs j).castLE h)) at he
    rw [ht] at he
    exact he

end Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout
