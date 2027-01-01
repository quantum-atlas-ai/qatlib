/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.WongMultimark16.Search.Physical.Binary
public import Qatlib.Papers.WongMultimark16.Search.Physical.Scales
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The original complete graph with an arbitrary accepted set

We analyze the continuous-time search of [WongMultimark2016] in the full vertex space.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.WongMultimark16.Search.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
variable {n k : ℕ} {F : Finset (Fin n)} {a b c γ β t ω : ℝ} {x y : EuclideanSpace ℂ (Fin n)}


namespace Complete

/-- All entries, including the diagonal, equal one. -/
def allOnes (n : ℕ) : Matrix (Fin n) (Fin n) ℂ := Matrix.of (fun _ _ => 1)

/-- Every edge of the loopless complete graph. -/
def adjacency (n : ℕ) := allOnes n - 1

/-- The full continuous-time complete graph search Hamiltonian. -/
def search (F : Finset (Fin n)) (γ : ℝ) := (-(γ:ℂ)) • adjacency n - oracle F

/-- Physical initial uniform state. -/
def start (n : ℕ) : EuclideanSpace ℂ (Fin n) := uniform Finset.univ

/-- Pointwise verification of the graph and its diagonal. -/
theorem entries (i j : Fin n) : adjacency n i j = if i = j then 0 else 1 := by
  by_cases he : i = j <;> simp [adjacency,allOnes,he]

/-- The all-ones term sums all coordinates. -/
theorem sum_all (x : EuclideanSpace ℂ (Fin n)) (i : Fin n) :
    op (allOnes n) x i = ∑ j, x j := by
  rw [at_vertex,mulVec,dotProduct]
  simp [allOnes]

/-- The exact amplitude of each coordinate of the physical input. -/
theorem start_at (i : Fin n) : start n i = (ρ n:ℂ) := by
  simp [start,uniform,ind_at]

/-- Action on the physical uniform input. -/
theorem sum_start (n : ℕ) : op (allOnes n) (start n) = (n:ℂ) • start n := by
  ext1 i
  simp [sum_all,start_at]

/-- The overlap between the initial state and the accepted uniform state. -/
theorem overlap (hn : 0 < n) (hk : F.card = k) :
    op (allOnes n) (uniform F) = ((n:ℂ)*lastCoupling n k) • start n := by
  have hr : (n:ℝ)*lastCoupling n k * ρ n = ρ k*k := by
    unfold lastCoupling
    rw [mul_comm (ρ k),size_rho]
    linear_combination Real.sqrt k * rho_square hn
  have hs : (n:ℂ)*lastCoupling n k * ρ n = (ρ k:ℂ)*k := by exact_mod_cast hr
  ext1 i
  rw [sum_all,PiLp.smul_apply,smul_eq_mul,start_at,hs,uniform]
  simp [ind_at,hk,mul_comm]

/-- The oracle on the physical input gives the expected accepted amplitude. -/
theorem marked (hf : 0 < F.card) :
    op (oracle F) (start n) = (lastCoupling n F.card:ℂ) • uniform F := by
  have hr : lastCoupling n F.card * ρ F.card = ρ n := by
    rw [lastCoupling,mul_right_comm,sqrt_rho hf,one_mul]
  rw [start,uniform,map_smul,included (Finset.subset_univ _),Finset.card_univ,
    Fintype.card_fin,uniform,← mul_smul,← Complex.ofReal_mul,hr]

/-- Separate the common diagonal term of a loopless complete graph. -/
theorem act (F : Finset (Fin n)) (γ : ℝ) (x : EuclideanSpace ℂ (Fin n)) :
    op (search F γ) x = (-(γ:ℂ)) • (op (allOnes n) x - x) - op (oracle F) x := by
  rw [search,adjacency,map_sub,map_smul,map_sub,map_one]
  rfl

/-- Every k-subset gives the same pair of equations, including the common shift γ. -/
theorem model (hn : 0 < n) (hk : 0 < k) (hc : F.card = k) (γ : ℝ) :
    Binary (search F γ) F (start n) (uniform F) (γ-n*γ) (n*γ) (lastCoupling n k) := by
  have hp : 0 < F.card := hc.symm ▸ hk
  have hi := marked hp
  rw [hc] at hi
  have he : op (oracle F) (uniform F) = uniform F := by
    rw [uniform,map_smul,included (show F ⊆ F from le_rfl)]
  refine ⟨?_,?_,hi,he,uniform_norm (by simp [hn]),uniform_norm hp⟩
  · rw [act,sum_start,hi]
    push_cast
    module
  rw [act,overlap hn hc,he]
  push_cast
  module

end Complete

end Qatlib.Papers.WongMultimark16.Search.Physical
