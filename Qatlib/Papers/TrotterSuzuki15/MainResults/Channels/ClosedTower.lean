/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Channels.ScalarGraphs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Graph closures after arbitrary nesting depth
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Channels

open Filter Set
open scoped Topology ContDiff
open DomainFlow Wall
variable {δ x y t C L ε M : ℝ} {j k m n p r : ℕ} {a b : Ambient}
variable {U V : ℕ → ℝ → Gate Ambient} {u v z w : Space}
variable {A B : (n : ℕ) → Operator (Test (width n))}
variable {G H : ℝ → Gate Space} {X Y : Module.End ℂ Domain}
open SourceTermCount

/-- Every signed generator in its full derivative graph. -/
def baseGraph (i : Fin 2) : Relation :=
  {p | Moves (physical i.castSucc) p.1 p.2}

/-- The full graph of a nested commutator before taking any
closure. The order convention agrees with the algebraic fold. -/
def nestedGraph (i : Fin 2) (xs : List (Fin 2)) : Relation :=
  xs.foldl outerGraph (baseGraph i)

/-- Applying a first outer letter gives the ordinary intersection
of the two product domains. -/
theorem graph_two (i j : Fin 2) :
    outerGraph (baseGraph i) j = bracketGraph j.castSucc i.castSucc := rfl

/-- Further nesting preserves zero on all actual arguments,
and the resulting graph always contains all common tests. -/
theorem keep_zero {Γ : Relation} (h : ScalarGraph Γ 0) (xs : List (Fin 2)) :
    ScalarGraph (xs.foldl outerGraph Γ) 0 := by
  induction xs generalizing Γ with
  | nil => exact h
  | cons i xs ih => exact ih (outer_zero h i)

/-- All higher raw nested commutators are zero on their actual
domains, each of which contains the common dense test space. -/
theorem raw_zero (i : Fin 2) (xs : List (Fin 2)) (hx : 2 ≤ xs.length) :
    ScalarGraph (nestedGraph i xs) 0 := by
  match xs with
  | [] => simp at hx
  | [_] => simp at hx
  | j::k::ys =>
    rw [nestedGraph,List.foldl_cons,List.foldl_cons,graph_two]
    exact keep_zero (outer_zero (pair_scalar _ _) _) _

/-- Closure is taken once after the complete nested product.
At length three and above it gives the zero map on the full
physical space. -/
theorem closed_zero (i : Fin 2) (xs : List (Fin 2)) (hx : 2 ≤ xs.length) :
    closure (nestedGraph i xs) = {p : Space × Space | p.2 = 0} := by
  rw [scalar_closure (raw_zero i xs hx)]
  simp only [zero_smul]

/-- At depth two a closed bracket has norm one throughout the
fixed trajectory. Thus this is a noncommutative example. -/
theorem closed_one (s : ℝ) :
    ∃ v, (evolution s mixture,v) ∈ closure (nestedGraph 1 [0]) ∧ ‖v‖ = 1 := by
  rw [nestedGraph,List.foldl_cons,List.foldl_nil,graph_two,closed_brackets]
  refine ⟨answer 0 1 (evolution s mixture),rfl,?_⟩
  simp [answer,coefficient,norm_smul,mixture_norm]

/-- Even at the same depth some raw products have no value
at this input. This comparison records exactly where closure
is essential to the fixed-input statement. -/
theorem raw_closed_difference :
    (mixture,0) ∈ closure (nestedGraph 0 [0]) ∧ ¬ ∃ v, (mixture,v) ∈ nestedGraph 0 [0] := by
  rw [nestedGraph,List.foldl_cons,List.foldl_nil,graph_two]
  refine ⟨?_,outside_product⟩
  rw [closed_brackets]
  change 0 = answer 0 0 mixture
  simp [answer,coefficient]

end Qatlib.Papers.TrotterSuzuki15.MainResults.Channels
