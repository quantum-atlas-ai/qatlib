/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.WongMultimark16.Search.Physical.FinalDirections
public import Qatlib.Papers.WongMultimark16.Search.Physical.SingleArrow
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Physical eigenvectors in the normalized cyclic diagrams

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


/-- Genuine directions close to the red and blue color combinations. -/
def CellDirections (D : Diagram s d) (f : Vertex m → Fin d) (b c : Fin d)
    (k : ℕ) (a : ℝ) :=
  Directions (generator (D.marks f) (1/m)) (-1) (lastCoupling m k)
    (a/2*lastCoupling m k) a (D.embed f (ket c)) (D.embed f (ket b))

/-- The two-color and three-color cases share the same eigenstate limit. -/
theorem final_colors (hk : 0 < k) (q : ℕ) {a : ℝ} (ha : 0 < a) (hc : a ≤ 1/2) :
    ∀ᶠ m : ℕ in atTop, ∀ (D : Diagram s d) (r : Label m → Fin s) (f : Vertex m → Fin d),
      Realized D r f → ∀ b c, D.red = {c} → D.size b = (m+1)*(m-q) →
      Layout Finset.univ (D.marks f) k → CellDirections D f b c k a := by
  have hv := final_directions hk (half_pos ha) (by linarith)
  have hh := (rho_limit.mul_const (Real.sqrt q)).const_mul 2
  rw [zero_mul,mul_zero] at hh
  filter_upwards [hv,hh.eventually_lt_const (half_pos ha),eventually_gt_atTop q] with m hm he hq
  intro D r f h b c hr hb hl
  have hp : 0 < (Finset.univ : Finset (Label m)).card := by simp [Label]
  have ht := hm _ _ hp hl (h.one_direction hr)
  have hs : (classes f {b}).card = (m+1)*(m-q) := by rw [h.event_size]; simp [hb]
  have hd := active_distance (B := classes f {b}) (q := q) hp
    (by intro v _; simp [in_rows]) (by rw [hs]; exact Nat.mul_pos (by omega) (by omega))
    (by rw [rows_card,hs,Finset.card_univ]; simp only [Label,Fintype.card_fin,Nat.mul_sub]; omega)
  have hx : ‖uniform (D.marks f) - D.embed f (ket c)‖ ≤ 0 := by
    rw [h.basis,Diagram.marks,hr,sub_self,norm_zero]
  rw [← h.basis] at hd
  exact (ht.change hx hd).mono (by linarith)

/-- The three-dimensional case, for all separated offset patterns. -/
theorem Directed.directions (hk : 0 < k) {a : ℝ} (ha : 0 < a) (hc : a ≤ 1/2) :
    ∀ᶠ m : ℕ in atTop, ∀ P : Finset (Label m), Separated P → 0 ∉ P → P.card = k →
      CellDirections (data m k) (color P) 1 0 k a := by
  filter_upwards [final_colors (s := 1) (d := 3) hk (2*k) ha hc,eventually_gt_atTop (2*k)]
    with m h hm
  intro P hp h₀ hl
  refine h _ _ _ (realize hp h₀ hl hk hm) _ _ rfl rfl ?_
  rw [positions]
  exact offset_layout h₀ hl

/-- The two-dimensional case, for every symmetric set of offsets. -/
theorem Undirected.directions (hk : 0 < k) {a : ℝ} (ha : 0 < a) (hc : a ≤ 1/2) :
    ∀ᶠ m : ℕ in atTop, ∀ P : Finset (Label m), (∀ j, -j ∈ P ↔ j ∈ P) →
      0 ∉ P → P.card = k → CellDirections (data m k) (color P) 1 0 k a := by
  filter_upwards [final_colors (s := 1) (d := 2) hk k ha hc,eventually_gt_atTop k]
    with m h hm
  intro P hp h₀ hl
  refine h _ _ _ (realize hp h₀ hl hk hm) _ _ rfl rfl ?_
  rw [positions]
  exact offset_layout h₀ hl

end Qatlib.Papers.WongMultimark16.Search.Physical
