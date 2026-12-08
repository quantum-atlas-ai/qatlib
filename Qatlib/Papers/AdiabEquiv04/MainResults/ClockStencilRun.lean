/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabEquiv04.MainResults.ClockStencilMachine

@[expose] public section

/-!
# Exact execution of the clock stencil scanner

The shared addressed endpoint list of [AharonovEtAl2007Adiabatic],
Theorem 3.1, consumes one fixed-alphabet label per propagation term.
The scanner uses one native transition per address bit, one per
result record, and two empty reads.
-/

set_option autoImplicit false

open Turing StateTransition

namespace Qatlib.Papers.AdiabEquiv04.MainResults.StencilMachine

/-- The finite decoder output and remaining labels after one complete address. -/
def resolveTerm {g n L : ℕ} (first : Bool) (a : ClockTermCode n L) (tags : List (Fin g)) :
    Option (Bool × List (Fin g) × ClockLocalRecord (Fin g)) :=
  match a with
  | .clockInit => some (first, tags, .clockInit)
  | .input _ => some (first, tags, .input)
  | .clockPenalty _ => some (first, tags, .clockPenalty)
  | .propagation .. =>
    match tags with
    | [] => none
    | tag :: tail => some (false, tail, propRecord first tail.isEmpty tag)

/-- Resolve each stencil in order, consuming the entire original gate label tape. -/
def resolve {g n L : ℕ} (first : Bool) (as : List (ClockTermCode n L)) (tags : List (Fin g)) :
    Option (List (ClockLocalRecord (Fin g))) :=
  match as with
  | [] => if tags.isEmpty then some [] else none
  | a :: rest => do
    let (first, tags, record) ← resolveTerm first a tags
    let records ← resolve first rest tags
    pure (record :: records)

/-- Consume the tag and field of an input or clock penalty. -/
private theorem scan_penalty {g : ℕ} (first clock : Bool) (index : ℕ)
    (b t r o : List (Symbol g)) :
    At ((if clock then 2 else 1) + index + 2)
      (cfg (some (reading first 0)) (fields [(if clock then 2 else 1), index] ++ b) t r o)
      (cfg (some (reading first 0)) b t
        (record (if clock then .clockPenalty else .input) :: r) o) := by
  let entry : ClockLocalRecord (Fin g) := if clock then .clockPenalty else .input
  have hf : nextField first 0 = reading first 0 := rfl
  have hw := skip_word first 0 index b t (record entry :: r) o
  rw [hf] at hw
  cases clock
  · have h₁ := read_true first 0 (.inl false :: (fields [index] ++ b)) t r o
    have h₂ := emit_penalty first false (fields [index] ++ b) t r o
    have h := (h₁.append h₂).append hw
    convert h using 1 <;> first | rfl | (simp; omega)
  · have h₁ := read_true first 0 (.inl true :: .inl false :: (fields [index] ++ b)) t r o
    have h₂ := read_true first 1 (.inl false :: (fields [index] ++ b)) t r o
    have h₃ := emit_penalty first true (fields [index] ++ b) t r o
    have h := ((h₁.append h₂).append h₃).append hw
    convert h using 1 <;> first | rfl | (simp; omega)

/-- Consume the propagation tag and the three unary address fields. -/
private theorem scan_prop {g : ℕ} (first : Bool) (step i j : ℕ) (label : Fin g)
    (b : List (Symbol g)) (t : List (Fin g)) (r o : List (Symbol g)) :
    At (step + i + j + 7)
      (cfg (some (reading first 0)) (fields [3, step, i, j] ++ b) (tag label :: t.map tag) r o)
      (cfg (some (reading false 0)) b (t.map tag)
        (record (propRecord first t.isEmpty label) :: r) o) := by
  let tail := fields [step] ++ (fields [i] ++ (fields [j] ++ b))
  let labels := t.map tag
  let a := propRecord first t.isEmpty label
  have he : labels.head?.isNone = t.isEmpty := by cases t <;> rfl
  have h₀ := read_true first 0 (.inl true :: .inl true :: .inl false :: tail) (tag label :: labels) r o
  have h₁ := read_true first 1 (.inl true :: .inl false :: tail) (tag label :: labels) r o
  have h₂ := read_true first 2 (.inl false :: tail) (tag label :: labels) r o
  have h₃ := emit_prop first label tail labels r o
  rw [he] at h₃
  have h₄ := skip_word false 2 step (fields [i] ++ (fields [j] ++ b)) labels (record a :: r) o
  have h₅ := skip_word false 1 i (fields [j] ++ b) labels (record a :: r) o
  have h₆ := skip_word false 0 j b labels (record a :: r) o
  change At (step + 1) _ (cfg (some (skipping false 1)) _ _ _ _) at h₄
  change At (i + 1) _ (cfg (some (skipping false 0)) _ _ _ _) at h₅
  change At (j + 1) _ (cfg (some (reading false 0)) _ _ _ _) at h₆
  have h := (((((h₀.append h₁).append h₂).append h₃).append h₄).append h₅).append h₆
  have hcost : 1 + 1 + 1 + 1 + (step + 1) + (i + 1) + (j + 1) = step + i + j + 7 := by omega
  rw [hcost] at h
  have hfields : fields [3, step, i, j] ++ b =
      .inl true :: .inl true :: .inl true :: .inl false :: tail := by
    simp only [fields, tail, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.map_append, List.append_assoc]
    rfl
  rw [hfields]
  exact h

/-- A successful record resolution is executed in exactly as many transitions
as its self-delimiting address consumes bits. -/
theorem run_term {g n L : ℕ} (first next : Bool) (a : ClockTermCode n L)
    (tags rest : List (Fin g)) (stencil : ClockLocalRecord (Fin g))
    (b r o : List (Symbol g)) (h : resolveTerm first a tags = some (next, rest, stencil)) :
    At a.bits.length (cfg (some (reading first 0)) (a.bits.map Sum.inl ++ b) (tags.map tag) r o)
      (cfg (some (reading next 0)) b (rest.map tag) (record stencil :: r) o) := by
  cases a with
  | clockInit =>
    simp only [resolveTerm, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact emit_init first b (tags.map tag) r o
  | input i =>
    simp only [resolveTerm, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    have hc : (ClockTermCode.bits (.input i : ClockTermCode n L)).length = 1 + i.val + 2 := by
      simp [ClockTermCode.bits, ClockTermCode.words, ClockTermCode.unaryWord]
      omega
    rw [hc]
    exact scan_penalty first false i.val b (tags.map tag) r o
  | clockPenalty i =>
    simp only [resolveTerm, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    have hc : (ClockTermCode.bits (.clockPenalty i : ClockTermCode n L)).length = 2 + i.val + 2 := by
      simp [ClockTermCode.bits, ClockTermCode.words, ClockTermCode.unaryWord]
      omega
    rw [hc]
    exact scan_penalty first true i.val b (tags.map tag) r o
  | propagation l i j =>
    cases tags with
    | nil => simp [resolveTerm] at h
    | cons label tail =>
      simp only [resolveTerm, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      have hc : (ClockTermCode.bits (.propagation l i j : ClockTermCode n L)).length =
          l.val + i.val + j.val + 7 := by
        simp [ClockTermCode.bits, ClockTermCode.words, ClockTermCode.unaryWord]
        omega
      rw [hc]
      exact scan_prop first l.val i.val j.val label b tail r o

/-- In a successful scan the first pass consumes every bit and leaves
the stencils in reverse order. -/
theorem scan {g n L : ℕ} (first : Bool) (as : List (ClockTermCode n L)) (tags : List (Fin g))
    (rs : List (ClockLocalRecord (Fin g))) (r o : List (Symbol g))
    (h : resolve first as tags = some rs) :
    At ((ClockTermCode.encode as).length + 1)
      (cfg (some (reading first 0)) ((ClockTermCode.encode as).map Sum.inl) (tags.map tag) r o)
      (cfg (some none) [] [] ((rs.map record).reverse ++ r) o) := by
  induction as generalizing first tags rs r with
  | nil =>
    cases tags with
    | nil =>
      have he : [] = rs := by simpa [resolve] using h
      subst rs
      exact end_input first r o
    | cons _ _ => simp [resolve] at h
  | cons a as ih =>
    cases ht : resolveTerm first a tags with
    | none => simp [resolve, ht] at h
    | some outcome =>
      obtain ⟨next, tail, stencil⟩ := outcome
      cases hs : resolve next as tail with
      | none => simp [resolve, ht, hs] at h
      | some rest =>
        have he : stencil :: rest = rs := by simpa [resolve, ht, hs] using h
        subst rs
        have h₁ := run_term first next a tags tail stencil ((ClockTermCode.encode as).map Sum.inl) r o ht
        have h₂ := ih next tail rest (record stencil :: r) hs
        simpa only [ClockTermCode.encode, List.flatMap_cons, List.length_append, List.map_append,
          List.map_cons, List.reverse_cons, List.append_assoc, List.singleton_append, Nat.add_assoc]
          using h₁.append h₂

/-- The native scanner consumes the compiled bit stream and loaded
gate labels in linear time, and outputs the resolved stencil sequence. -/
theorem scanner_runs {g n L : ℕ} (as : List (ClockTermCode n L)) (tags : List (Fin g))
    (rs : List (ClockLocalRecord (Fin g))) (h : resolve true as tags = some rs) :
    At ((ClockTermCode.encode as).length + rs.length + 2)
      (cfg (some (reading true 0)) ((ClockTermCode.encode as).map Sum.inl) (tags.map tag) [] [])
      (cfg none [] [] [] (rs.map record)) := by
  have h₁ := scan true as tags rs [] [] h
  have h₂ := restore (rs.map record).reverse []
  rw [List.append_nil] at h₁
  rw [List.length_reverse, List.length_map, List.reverse_reverse, List.append_nil] at h₂
  have hc : ((ClockTermCode.encode as).length + 1) + (rs.length + 1) =
      (ClockTermCode.encode as).length + rs.length + 2 := by omega
  simpa only [hc] using h₁.append h₂

end Qatlib.Papers.AdiabEquiv04.MainResults.StencilMachine
