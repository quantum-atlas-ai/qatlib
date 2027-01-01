/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.WongMultimark16.Search.Physical.OnePath
public import Qatlib.Papers.WongMultimark16.Search.Physical.ChainColors
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Separate physical paths in the two-mark chain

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


/-- The second-stage walk from one blue cell to its marks on a single row. -/
theorem Realized.single_path (h : Realized D r f) {q : ℕ} (hm : q < m)
    {c b : Fin d} (he : D.owner b = D.owner c) (hr : D.height (D.owner c) = 1)
    (hc : D.width c = 1) (hb : D.width b = m-q)
    (ho : ∀ j, D.owner j = D.owner c → (j ∈ D.red ↔ j = c)) (γ : ℝ) :
    leg (D.marks f) γ (lastTime m 1) (D.embed f (ket b)) (D.embed f (ket c)) ≤
      2*(ρ m * Real.sqrt q) + lastError m 1 γ := by
  let S := ({D.owner c} : Finset (Fin s))
  have ha : Layout (activeRows r S) (classes f {c}) 1 := by
    intro i
    rw [h.row_count]
    simp [activeRows,S,Diagram.line,hc]
  rw [h.basis,h.basis]
  refine path_transfer ha hm ?_ (by decide) ?_ (h.subset ?_) ?_ γ
  · rw [h.rows_count]
    simp [S,hr]
  · intro v hv
    rw [in_rows,activeRows,Finset.mem_filter,h.2.2.1] at hv
    rw [Diagram.accepted,classes,Finset.mem_filter,Finset.mem_singleton,
      and_iff_right (Finset.mem_univ v)]
    exact ho _ (Finset.mem_singleton.mp hv.2)
  · simp [S,he]
  · rw [h.event_size]
    simp [Diagram.size,he,hr,hb]

namespace Chain

/-- Blue goes to red and orange goes to magenta under the same full
oracle, without suppressing the other accepting vertex. -/
theorem paths (e : Fin 3 ↪ Label m) (hm : 4 ≤ m) (γ : ℝ) :
    leg (pair e) γ (lastTime m 1) (state e 1) (state e 0) ≤
      2*(ρ m * Real.sqrt 2) + lastError m 1 γ ∧
    leg (pair e) γ (lastTime m 1) (state e 7) (state e 3) ≤
      2*(ρ m * Real.sqrt 2) + lastError m 1 γ := by
  have h := realize e hm
  rw [← positions]
  have ht : 2 < m := by omega
  constructor
  · have he := h.single_path (c := 0) (b := 1) ht rfl rfl rfl rfl
      (by simp only [data]; decide) γ
    simpa only [Nat.cast_ofNat,state] using he
  · have he := h.single_path (c := 3) (b := 7) ht rfl rfl rfl rfl
      (by simp only [data]; decide) γ
    simpa only [Nat.cast_ofNat,state] using he

end Chain

end Qatlib.Papers.WongMultimark16.Search.Physical
