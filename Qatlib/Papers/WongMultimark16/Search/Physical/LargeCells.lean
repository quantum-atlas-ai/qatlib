/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.WongMultimark16.Search.Physical.UniformDifference
public import Qatlib.Papers.WongMultimark16.Search.Physical.TwoStage
public import Qatlib.Papers.WongMultimark16.Search.Physical.ChartLayout
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Bulk and intermediate states of the first simplex pulse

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

/-- The uniform state on all ordered pairs is exactly the physical input. -/
theorem uniform_all (m : ℕ) :
    uniform (Finset.univ : Finset (Vertex m)) = start m := by
  have he : rows (Finset.univ : Finset (Label m)) = Finset.univ := by
    ext v
    simp [in_rows]
  rw [← all_rows,he]

/-- The amplitude of a single vertex never exceeds 1/M. -/
theorem start_scale (hm : 0 < m) : ρ (m*(m+1)) ≤ (ρ m)^2 := by
  rw [rho_product,sq]
  refine mul_le_mul_of_nonneg_left ?_ (rho_pos hm).le
  exact inv_anti₀ (by positivity) (Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ m))

/-- Removing q positions per active clique perturbs the intermediate state
by at most twice the square root of the missing fraction. -/
theorem active_distance {B : Finset (Vertex m)} {q : ℕ} (hp : 0 < R.card)
    (hs : B ⊆ rows R) (hc : 0 < B.card) (he : (rows R).card - B.card ≤ R.card*q) :
    ‖uniform (rows R) - uniform B‖ ≤ 2*(ρ m * Real.sqrt q) := by
  refine (subset_distance hs hc he).trans_eq ?_
  rw [rows_card,rho_product,Nat.cast_mul,Real.sqrt_mul (by positivity)]
  linear_combination 2*ρ m*Real.sqrt q * sqrt_rho hp

/-- The large class on the ordinary cliques omits at most 2(q+1)M vertices. -/
theorem bulk_missing {q : ℕ} (hm : q+2 ≤ m) :
    m*(m+1) - (m-q)*(m-q-1) ≤ m*(2*(q+1)) := by
  apply Nat.sub_le_iff_le_add.mpr
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [show q+2+l-q=2+l by omega,show 2+l-1=1+l by omega]
  nlinarith

/-- Quantitative interpretation of the approximation of the input by
the g or m state of Table 1. -/
theorem bulk_distance {G : Finset (Vertex m)} {q : ℕ} (hm : q+2 ≤ m)
    (hc : G.card = (m-q)*(m-q-1)) :
    ‖start m - uniform G‖ ≤ 2*(ρ m * Real.sqrt (2*((q:ℝ)+1))) := by
  have hs : 0 < m := by omega
  have hp : 0 < G.card := by rw [hc]; exact Nat.mul_pos (by omega) (by omega)
  have he := subset_distance (Finset.subset_univ G) hp
    (q := m*(2*(q+1))) (by rw [hc,Finset.card_univ,Simplex.card]; exact bulk_missing hm)
  rw [Finset.card_univ,Simplex.card,uniform_all,Nat.cast_mul,Real.sqrt_mul (by positivity)] at he
  refine he.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (start_scale hs) (by positivity)) (by norm_num)).trans_eq ?_)
  push_cast
  linear_combination 2*ρ m*Real.sqrt (2*((q:ℝ)+1)) * sqrt_rho hs

end Qatlib.Papers.WongMultimark16.Search.Physical
