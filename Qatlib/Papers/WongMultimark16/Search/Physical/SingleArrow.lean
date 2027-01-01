/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.WongMultimark16.Search.Physical.TableOne
public import Qatlib.Papers.WongMultimark16.Search.Physical.CyclicSearch
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Table 2 transfers between the actual normalized colors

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


/-- On a completely active diagram the unused color is an approximation
to the whole input, with a controlled error. -/
theorem Realized.from_color (h : Realized D r f) {q : ℕ} (hm : q < m)
    (hk : 0 < k) {b c : Fin d} (ha : D.red = {c})
    (hb : D.size b = (m+1)*(m-q))
    (hl : Layout Finset.univ (D.marks f) k) (γ : ℝ) :
    leg (D.marks f) γ (lastTime m k) (D.embed f (ket b)) (D.embed f (ket c)) ≤
      2*(ρ m * Real.sqrt q) + lastError m k γ := by
  have hp : 0 < (Finset.univ : Finset (Label m)).card := by simp [Label]
  have hc : (classes f {b}).card = (m+1)*(m-q) := by rw [h.event_size]; simp [hb]
  have hd := active_distance (B := classes f {b}) (q := q) hp
    (by intro v _; simp [in_rows]) (by rw [hc]; exact Nat.mul_pos (by omega) (by omega))
    (by rw [rows_card,hc,Finset.card_univ]; simp only [Label,Fintype.card_fin,Nat.mul_sub]; omega)
  have he : D.marks f = classes f {c} := by rw [Diagram.marks,ha]
  rw [norm_sub_rev] at hd
  rw [h.basis,h.basis,← he]
  exact propagate (generator_hermitian _ _) _ hd (hl.final_pulse (by omega) hk hp γ)

/-- The blue to red transfer in the exact three-color reduction of
Figures 6a and 7b. -/
theorem Directed.arrow {P : Finset (Label m)} (hp : Separated P) (h₀ : 0 ∉ P)
    (hc : P.card = k) (hk : 0 < k) (hm : 2*k < m) (γ : ℝ) :
    leg (byOffset P) γ (lastTime m k) ((data m k).embed (color P) (ket 1))
      ((data m k).embed (color P) (ket 0)) ≤
      2*(ρ m * Real.sqrt (2*k)) + lastError m k γ := by
  have hl : Layout Finset.univ ((data m k).marks (color P)) k := by
    rw [positions]
    exact offset_layout h₀ hc
  have he := (realize hp h₀ hc hk hm).from_color (b := 1) (c := 0) hm hk rfl rfl hl γ
  rw [positions] at he
  simpa only [Nat.cast_mul,Nat.cast_ofNat] using he

/-- The corresponding arrow for a reversible two-color pattern. -/
theorem Undirected.arrow {P : Finset (Label m)} (hp : ∀ a, -a ∈ P ↔ a ∈ P)
    (h₀ : 0 ∉ P) (hc : P.card = k) (hk : 0 < k) (hm : k < m) (γ : ℝ) :
    leg (byOffset P) γ (lastTime m k) ((data m k).embed (color P) (ket 1))
      ((data m k).embed (color P) (ket 0)) ≤
      2*(ρ m * Real.sqrt k) + lastError m k γ := by
  have hl : Layout Finset.univ ((data m k).marks (color P)) k := by
    rw [positions]
    exact offset_layout h₀ hc
  have he := (realize hp h₀ hc hk hm).from_color (b := 1) (c := 0) hm hk rfl rfl hl γ
  rwa [positions] at he

end Qatlib.Papers.WongMultimark16.Search.Physical
