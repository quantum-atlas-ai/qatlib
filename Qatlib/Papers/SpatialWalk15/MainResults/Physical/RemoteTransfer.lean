/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.BasePermutations
public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.RemoteFiber
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Removing mark-independent preprocessing in the decorated graph

We study the Hamiltonian and search guarantees of [ChakrabortyEtAl2016].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.SpatialWalk15.MainResults.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
open MeasureTheory SimpleGraph
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {n k r m : ℕ} {p : unitInterval}
variable {H A B : Matrix V V ℂ} {M : Matrix V V ℝ} {s w x y z u v : EuclideanSpace ℂ V}
variable {a b c d t ε δ η σ : ℝ}

namespace Decoration

variable {δ₀ D : ℝ} {i j : V}
variable {q l : ℕ} {γ : ℝ}
open Function

/-- Every return amplitude on words avoiding a is identical, including
between labels of different local types. -/
theorem constant_remote (a : Fin q) (b : Label) (γ t : ℝ) :
    ∃ w : ℂ, ∀ x ∈ (exceptional a)ᶜ,
      walk (graphWalk (graph q) (repeated a,b) γ) t (ket (repeated a,b)) x = w := by
  by_cases he : ((exceptional a)ᶜ).Nonempty
  · obtain ⟨⟨y,d⟩,hy⟩ := he
    refine ⟨walk (graphWalk (graph q) (repeated a,b) γ) t (ket (repeated a,b)) (y,d),?_⟩
    rintro ⟨x,c⟩ hx
    have hn : y ≠ repeated a := fun h => (absent.mp hy 0) (congrFun h 0)
    exact (column_permute (absent.mp hx) (absent.mp hy) b c γ t).trans
      (same_walk hn (base q) b γ t c d)
  exact ⟨0,fun j hj => (he ⟨j,hj⟩).elim⟩

/-- A measurement bound at all seven versions of a marked word
from the same common input. -/
theorem compare_at {ψ : EuclideanSpace ℂ (Base q × Label)} (hx : ‖ψ‖ = 1) (a : Fin q)
    (hs : (exceptional a).card ≤ ((exceptional a)ᶜ).card) (b : Label) (γ t : ℝ) :
    fromInput (graph q) (repeated a,b) γ t ψ ≤ 2*hit (graph q) (repeated a,b) γ t +
      8*Orbit.portion (exceptional a) (Orbit.contrast ψ) := by
  have hn := Fintype.card_pos_iff.mpr
    (show Nonempty (Base q × Label) from ⟨(repeated a,b)⟩)
  obtain ⟨w,hw⟩ := constant_remote a b γ (-t)
  have hh := Orbit.hermitian (graph q) (repeated a,b) γ
  have he := Orbit.compare hn hx ((walk_norm hh (-t) _).trans (ket_norm (repeated a,b))) hs hw
  rw [← backwards hh,← backwards hh,read_ket,read_ket] at he
  exact he

end Decoration

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
