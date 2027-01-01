/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.BlindClock
public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.NearClique
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# An admissible density defined at every graph order

We study the Hamiltonian and search guarantees of [ChakrabortyEtAl2016].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.SpatialWalk15.MainResults.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
open MeasureTheory
open SimpleGraph hiding degree
open scoped Classical
namespace Forest
open Common

variable {V : Type} [Fintype V] [DecidableEq V] {i j k v w u z : V}
variable {G A : SimpleGraph V} {r n m R L : ℕ} {p : unitInterval}
variable {a b c d ε δ η σ : ℝ}
open Sparse (degree degree_pos small small_pos small_pow small_limit window)
variable {S D : Finset V} {x y z₀ f g : V → ℝ} {q t B M K C L₀ : ℝ}
variable {E : ℝ}
variable {γ e T : ℝ} {ψ Z : EuclideanSpace ℂ V}


/-- The sampled graph orders are strictly increasing. -/
theorem increasing : StrictMono nodes := by
  apply strictMono_nat_of_lt_succ
  intro n
  unfold nodes
  exact (pow_lt_pow_left₀ (Nat.lt_succ_self n) (Nat.zero_le _)
    (by omega : 128*(n+1) ≠ 0)).trans_le
      (pow_le_pow_right₀ (by omega) (by omega))

/-- A total edge density, extended with p=1/2 away from the
counterexample orders. The guard keeps every probability strictly interior. -/
def allOrders (n : ℕ) : unitInterval :=
  let p := prob (Function.invFun nodes n)
  if n ∈ Set.range nodes ∧ 0 < (p:ℝ) ∧ (p:ℝ) < 1 ∧ Real.log n^(3/2:ℝ)/n ≤ (p:ℝ) then p
  else ⟨1/2,by constructor <;> norm_num⟩

/-- The counterfamily uses neither endpoint of the probability interval. -/
theorem interior_density (n : ℕ) : 0 < (allOrders n:ℝ) ∧ (allOrders n:ℝ) < 1 := by
  unfold allOrders
  dsimp only
  split
  · next h => exact ⟨h.2.1,h.2.2.1⟩
  norm_num

/-- The total function satisfies the literal threshold. -/
theorem orders_range : PaperRange allOrders := by
  let p : unitInterval := ⟨1/2,by constructor <;> norm_num⟩
  have ht := (constant_dense p (by norm_num [p])).paper
  filter_upwards [ht] with n hn
  unfold allOrders
  dsimp only
  split
  · next h => exact h.2.2.2
  exact hn

/-- Exact agreement with the sparse construction on its subsequence. -/
theorem orders_match : ∀ᶠ m in atTop, allOrders (nodes m) = prob m := by
  filter_upwards [printed_range,eventually_ge_atTop 2] with m hm hu
  have hp : 0 < m := by omega
  have hd := degree_pos hp
  have hn := nodes_pos hp
  have hh : 0 < (prob m:ℝ) := by rw [prob_eq hp]; positivity
  have hl : (prob m:ℝ) < 1 := by linarith [prob_half hu]
  unfold allOrders
  dsimp only
  rw [Function.leftInverse_invFun increasing.injective m,ite_eq_left ⟨⟨m,rfl⟩,hh,hl,hm⟩]

/-- Restriction of an all-orders high-probability assertion to this
subsequence, without any change to the graph law. -/
theorem restrict_orders {P : ∀ n, SimpleGraph (Fin n) → Prop} (h : Whp allOrders P) :
    Frequent (fun m G => P (nodes m) G) := by
  apply ((whp_iff.mp h).comp nodes_limit).congr'
  filter_upwards [orders_match] with m hm
  simp only [Function.comp_apply,hm]

end Forest

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
