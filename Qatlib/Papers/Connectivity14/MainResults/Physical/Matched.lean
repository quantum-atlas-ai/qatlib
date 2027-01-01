/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.Connectivity14.MainResults.Physical.JoinedCuts
public import Qatlib.Papers.Connectivity14.MainResults.Physical.JoinedGap
public import Qatlib.Papers.Connectivity14.MainResults.Physical.SimplexSpectrum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Equal-size graph pairs ordered by all four connectivities

We work with the physical search Hamiltonians of [MeyerWong2015].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.Connectivity14.MainResults.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {n m k : ℕ} {x y t s a b c h d g E r δ ε γ : ℝ}
variable {A H B : Matrix ι ι ℂ} {u v w : EuclideanSpace ℂ ι}

namespace Comparison

/-- Choose each joined clique to have half the order of the simplex. -/
def half (m : ℕ) := m*(m+1)/2

/-- There is no rounding loss in matching the vertex counts. -/
theorem twice (m : ℕ) : 2*half m = m*(m+1) := by
  have he : 2 ∣ m*(m+1) := by
    by_cases hm : m%2 = 0
    · exact dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero hm) _
    exact dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero (by omega)) _
  exact Nat.mul_div_cancel' he

/-- Exact equality of the two physical register dimensions. -/
theorem same_size (m : ℕ) :
    Fintype.card (Joined.Vertex (half m)) = Fintype.card (Simplex.Vertex m) := by
  rw [Joined.card,Simplex.card,twice]

/-- Bounds on the size of a joined clique. -/
theorem bounds (m : ℕ) : m ≤ half m ∧ half m ≤ m^2 := by
  have ht := twice m
  have h : m ≤ m^2 := by
    cases m
    · simp
    · nlinarith
  constructor <;> nlinarith

/-- Large simplex orders give large matched clique sizes. -/
theorem unbounded : Tendsto half atTop atTop :=
  tendsto_atTop_mono (fun m => (bounds m).1) tendsto_id

/-- At the same vertex count both simplex cuts, the simplex Laplacian
gap and the simplex normalized gap are strictly larger. -/
def ordered (m : ℕ) (j : Fin (half m)) :=
  vertexConnectivity (Joined.adjacency j) 1 ∧
  edgeConnectivity (Joined.adjacency j) 1 ∧
  vertexConnectivity (Simplex.adjacency m) m ∧
  edgeConnectivity (Simplex.adjacency m) m ∧ 1 < m ∧
  ∃ x y, Gap (Joined.laplacian j) x ∧
    Gap (normalized (Joined.laplacian j) (Joined.degrees j)) y ∧
    Gap (Simplex.laplacian m) 1 ∧
    Gap (normalized (Simplex.laplacian m) (fun _ => (m:ℝ))) (1/(m:ℝ)) ∧
    x < 1 ∧ y < 1/(m:ℝ)

/-- All four comparisons hold at every order from four onwards.
Both corrected joined-clique estimates are used. -/
theorem strict (hm : 4 ≤ m) (j : Fin (half m)) : ordered m j := by
  have hh := (bounds m).1
  have ht : 2 ≤ half m := by omega
  have h₀ : 2 ≤ m := by omega
  have hp : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hr : 4 ≤ (m:ℝ) := by exact_mod_cast hm
  have hq : (m:ℝ) ≤ half m := by exact_mod_cast hh
  have hv := hp.trans_le hq
  obtain ⟨i,hi⟩ := Fintype.exists_ne_of_one_lt_card (by rw [Fintype.card_fin]; exact ht) j
  obtain ⟨x,hx,_,_,ha⟩ := Joined.algebraic ht j
  obtain ⟨y,hy,_,_,hb⟩ := Joined.normalized_gap ht j
  obtain ⟨hc,hd⟩ := Simplex.cuts h₀
  refine ⟨Joined.vertex_one hi,Joined.edge_one j,hc,hd,by omega,x,y,hx,hy,
    Simplex.algebraic h₀,Simplex.normalized_gap h₀,ha.trans_lt ?_,hb.trans_lt ?_⟩
  · rw [div_lt_iff₀ hv]
    linarith
  · rw [div_lt_div_iff₀ (by positivity) hp]
    nlinarith

end Comparison

end Qatlib.Papers.Connectivity14.MainResults.Physical
