/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.Resource.DenseElimination
public import Mathlib.Basic.Complex.Basic

@[expose] public section

/-!
# Finite variable elimination along a physical site order

A local contraction for the data needed in arXiv:1901.07653v3,
Eq. (36), can share intermediate results across partial histories.
We eliminate one site per transition and tabulate only the future
variables needed by factors already introduced.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.CutContraction

open Finset
open Resource.DenseElimination

variable {N : ℕ} {D : Fin N → Type} [∀ i, Fintype (D i)]

/-- An assignment of one finite history label at each site. -/
abbrev Assignment (D : Fin N → Type) := (i : Fin N) → D i

/-- The labels carried across one cut. -/
abbrev Key (D : Fin N → Type) (A : Finset (Fin N)) := (i : A) → D i

/-- Read only the labels in a given cut. -/
def project (A : Finset (Fin N)) (x : Assignment D) : Key D A := fun i => x i

/-- Fill the unused coordinates with a fixed label. -/
def extend (x : Assignment D) (A : Finset (Fin N)) (y : Key D A) : Assignment D :=
  fun i => if h : i ∈ A then y ⟨i,h⟩ else x i

omit [∀ i, Fintype (D i)] in
/-- The extension agrees on every selected site. -/
theorem extend_project (z x : Assignment D) {A : Finset (Fin N)} {i : Fin N} (hi : i ∈ A) :
    extend z A (project A x) i = x i := by simp [extend, project, hi]

/-- A record of which labels are retained after every site. Processing
site i may introduce dependencies on future labels. A retained label
can be dropped only when its own site is eliminated. -/
structure Cuts (N : ℕ) where
  /-- The future sites represented in the table at each cut. -/
  live : ℕ → Finset (Fin N)
  /-- Every retained site is still ahead of the cut. -/
  future : ∀ t i, i ∈ live t → t ≤ i.val
  /-- Previously needed future labels are available at the next transition. -/
  keep : ∀ i j : Fin N, j ∈ live i.val → j ≠ i → j ∈ live (i.val+1)

/-- A family of site factors with counted real arithmetic. -/
abbrev Factors (D : Fin N → Type) := Fin N → Assignment D → Run ℂ

/-- A site's factor can use the current label and the next retained table key. -/
def Local (K : Cuts N) (g : Factors D) : Prop :=
  ∀ (i : Fin N) (x y : Assignment D), x i = y i →
    (∀ j ∈ K.live (i.val+1), x j = y j) → (g i x).value = (g i y).value

/-- The transition uses one previously tabulated entry and a local factor.
Each summand pays for a complex product and an addition, eight real operations. -/
def transition (K : Cuts N) (g : Factors D) (i : Fin N)
    (f : Key D (K.live i.val) → ℂ) (x : Assignment D) : Run ℂ :=
  let terms := tabulate fun a : D i =>
    let y := Function.update x i a
    let r := g i y
    (⟨f (project (K.live i.val) y) * r.value, r.work + 8⟩ : Run ℂ)
  terms.bind fun v => ⟨∑ a, v a, 0⟩

/-- Materialize a new row of the contraction only once. Values in the
previous row are shared by every summand of every new entry. -/
def messages (K : Cuts N) (g : Factors D) (z : Assignment D) :
    (t : ℕ) → Run (Key D (K.live t) → ℂ)
  | 0 => ⟨fun _ => 1,0⟩
  | t+1 =>
    if h : t < N then
      (messages K g z t).bind fun f => tabulate fun y =>
        transition K g ⟨t,h⟩ f (extend z (K.live (t+1)) y)
    else ⟨fun _ => 0,0⟩

/-- Evaluate the shared table at the projection of an arbitrary full assignment. -/
def message (K : Cuts N) (g : Factors D) (z : Assignment D) (t : ℕ)
    (x : Assignment D) : ℂ :=
  (messages K g z t).value (project (K.live t) x)

/-- The last table has no remaining variables. -/
def contract (K : Cuts N) (g : Factors D) (z : Assignment D) : Run ℂ :=
  (messages K g z N).bind fun f => ⟨f (project (K.live N) z),0⟩

omit [∀ i, Fintype (D i)] in
private theorem updated (z x : Assignment D) {A : Finset (Fin N)} {i j : Fin N}
    (a : D i) (h : j ≠ i → j ∈ A) :
    Function.update (extend z A (project A x)) i a j = Function.update x i a j := by
  by_cases he : j = i
  · subst j
    simp
  rw [Function.update_of_ne he, Function.update_of_ne he, extend_project z x (h he)]

/-- The table transition is the exact sum over all possible histories
at the current site. Thus discarded coordinates cannot affect an entry. -/
theorem message_succ {K : Cuts N} {g : Factors D} (hg : Local K g)
    (z x : Assignment D) (i : Fin N) :
    message K g z (i.val+1) x =
      ∑ a : D i, message K g z i.val (Function.update x i a) *
        (g i (Function.update x i a)).value := by
  unfold message
  rw [messages, dite_eq_left i.isLt]
  simp only [Run.bind, tabulate, transition, Nat.add_zero]
  refine sum_congr rfl fun a _ => ?_
  have hp : project (K.live i.val)
      (Function.update (extend z (K.live (i.val+1)) (project (K.live (i.val+1)) x)) i a) =
      project (K.live i.val) (Function.update x i a) := by
    funext j
    exact updated z x a (K.keep i j j.property)
  rw [hp, hg i _ _ (updated z x a (fun h => (h rfl).elim)) (fun _ hj => updated z x a (fun _ => hj))]

end Qatlib.Papers.QImagTime19.MainResults.CutContraction
