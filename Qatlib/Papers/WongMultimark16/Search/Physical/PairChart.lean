/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.WongMultimark16.Search.Physical.ChartLayout
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# From a partition of clique labels to an ordered-pair diagram

We analyze the continuous-time search of [WongMultimark2016] in the full vertex space.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.WongMultimark16.Search.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
open Qatlib.Papers.Connectivity14.MainResults.Physical.Simplex
variable {m n s d k : ℕ} {i : Label m} {u v : Vertex m} {γ : ℝ}
variable {D : Diagram s d} {r : Label m → Fin s} {f : Vertex m → Fin d}


/-- Class of a vertex from the types of its two endpoints. -/
def paint (e : Label m → Fin n) (z : Fin n → Fin n → Fin d) (v : Vertex m) :=
  z (e v.1) (e v.2.val)

/-- A finite check on label types. The self-loop of a singleton type is
irrelevant, since such an ordered pair is never a physical vertex. -/
def Matches (D : Diagram s d) (w : Fin n → ℕ) (a : Fin n → Fin s)
    (z : Fin n → Fin n → Fin d) :=
  (∀ g : Fin s → ℂ, ∑ t, (w t:ℂ)*g (a t) = ∑ i, (D.height i:ℂ)*g i) ∧
  (∀ t (g : Fin d → ℂ), (∑ b, (w b:ℂ)*g (z t b)) - g (z t t) =
    ∑ c, (D.line (a t) c:ℂ)*g c) ∧
  (∀ t b, a t = D.owner (z t b)) ∧
  (∀ t b, t ≠ b → z b t = D.mate (z t b)) ∧
  (∀ t, 2 ≤ w t → z t t = D.mate (z t t)) ∧
  (∀ c, 0 < D.size c)

variable {w : Fin n → ℕ} {a : Fin n → Fin s} {z : Fin n → Fin n → Fin d}
variable {e : Label m → Fin n}

/-- The type-level checks imply a per-clique count at every physical vertex. -/
theorem Matches.row (h : Matches D w a z) (hc : Counts e w) (i : Label m) :
    Counts (fun j : Arm i => paint e z ⟨i,j⟩) (D.line (a (e i))) := by
  apply counts_of_sum
  intro g
  have he := others (fun j => g (z (e i) (e j))) i
  rw [hc.sum (fun b => g (z (e i) b)),h.2.1] at he
  exact he

/-- The compression, including the case of two exchangeable pairs of
distinguished cliques, follows from the finite label table. -/
theorem Matches.realize (h : Matches D w a z) (hc : Counts e w) :
    Realized D (a ∘ e) (paint e z) := by
  refine ⟨counts_of_sum (fun g => ?_),h.row hc,fun v => h.2.2.1 _ _,?_,h.2.2.2.2.2⟩
  · exact (hc.sum (fun i => g (a i))).trans (h.1 g)
  intro v
  change z (e v.2.val) (e v.1) = D.mate (z (e v.1) (e v.2.val))
  by_cases he : e v.2.val = e v.1
  · rw [← he]
    exact h.2.2.2.2.1 _ (hc.repeated v.2.property he)
  exact h.2.2.2.1 _ _ (Ne.symm he)

end Qatlib.Papers.WongMultimark16.Search.Physical
