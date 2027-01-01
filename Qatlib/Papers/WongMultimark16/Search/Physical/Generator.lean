/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.WongMultimark16.Search.Physical.VertexAction
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Hamiltonian and common phase for multiple marked vertices

We analyze the continuous-time search of [WongMultimark2016] in the full vertex space.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.WongMultimark16.Search.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
open Qatlib.Papers.Connectivity14.MainResults.Physical.Simplex
variable {m p k : ℕ} {R : Finset (Label m)} {F : Finset (Vertex m)}
variable {a b c t γ δ ε β : ℝ} {i : Label m} {v : Vertex m} {x y : Vec m}

/-- Continuous-time search on the simplex of complete graphs, with
one diagonal potential term for each accepted vertex. -/
def generator (F : Finset (Vertex m)) (γ : ℝ) := (-(γ:ℂ)) • adjacency m - oracle F

/-- The search Hamiltonian is Hermitian at every real rate. -/
theorem generator_hermitian (F : Finset (Vertex m)) (γ : ℝ) :
    (generator F γ).IsHermitian := by
  have ha := ((blocks_hermitian m).sub Matrix.isHermitian_one).add (matching_hermitian m)
  have hr : IsSelfAdjoint (-(γ:ℂ)) := by simp [IsSelfAdjoint,RCLike.star_def]
  exact (ha.smul hr).sub (oracle_hermitian _)

/-- Subtract the common eigenvalue of the free uniform state. -/
def shifted (F : Finset (Vertex m)) (γ : ℝ) : Vec m →L[ℂ] Vec m :=
  op (generator F γ) - ((-(m*γ):ℝ):ℂ) • ContinuousLinearMap.id ℂ (Vec m)

/-- Exact physical interpretation of the centered operator. -/
theorem shifted_eq (F : Finset (Vertex m)) (γ : ℝ) (x : Vec m) :
    shifted F γ x = op (generator F γ) x - ((-(m*γ):ℝ):ℂ) • x := rfl

/-- Split the potential and the free motion. -/
theorem shifted_act (F : Finset (Vertex m)) (γ : ℝ) (x : Vec m) :
    shifted F γ x = ((m:ℂ)*γ) • x - op (oracle F) x - (γ:ℂ) • op (adjacency m) x := by
  have h : op (generator F γ) x =
      (-(γ:ℂ)) • op (adjacency m) x - op (oracle F) x := by
    simp only [generator,map_sub,map_smul]
    rfl
  rw [shifted_eq,h]
  push_cast
  module

/-- The initial state couples to all marks with the same amplitude. -/
theorem from_whole (F : Finset (Vertex m)) (γ : ℝ) :
    shifted F γ (whole m) = -indicator F := by
  have h : op (oracle F) (whole m) = indicator F := included (Finset.subset_univ _)
  rw [shifted_act,act_whole,h]
  module

/-- Exact coupling of the active row sum. -/
theorem from_rows (h : F ⊆ rows R) (γ : ℝ) :
    shifted F γ (indicator (rows R)) =
      (γ:ℂ) • (indicator (rows R) - indicator (back R)) - indicator F := by
  rw [shifted_act,act_rows,included h]
  module

/-- The reverse columns erase the row dependence, with a correction
on marked positions having both endpoints in the active set. -/
theorem from_back (F : Finset (Vertex m)) (R : Finset (Label m)) (γ : ℝ) :
    shifted F γ (indicator (back R)) =
      (γ:ℂ) • (((m:ℂ)+1) • indicator (back R) - (R.card:ℂ) • whole m) -
      indicator (F ∩ back R) := by
  have e : op (oracle F) (indicator (back R)) = indicator (F ∩ back R) := by
    ext1 v
    simp only [oracle_at,ind_at,Finset.mem_inter]
    by_cases he : v ∈ F <;> simp [he]
  rw [shifted_act,act_back,e]
  module

/-- Exact marked-sector action for all bridge patterns. -/
theorem Layout.from_marks (h : Layout R F k) (γ : ℝ) :
    shifted F γ (indicator F) = ((m:ℂ)*γ-1) • indicator F +
      (γ:ℂ) • (indicator F - indicator (reverseSet F) - (k:ℂ) • indicator (rows R)) := by
  rw [shifted_act,included (show F ⊆ F from le_rfl),h.action]
  module

end Qatlib.Papers.WongMultimark16.Search.Physical
