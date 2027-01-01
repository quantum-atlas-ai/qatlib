/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.WongMultimark16.Search.Physical.CyclicSearch
public import Qatlib.Papers.WongMultimark16.Search.Physical.CompleteSearch
public import Qatlib.Papers.WongMultimark16.Search.Physical.FreeInput
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exact dynamics for a reversal-closed marked event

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

/-- The two-dimensional sector of a reversible marking agrees with the
complete graph model in a single row, after the common energy shift. -/
theorem Layout.binary (h : Layout Finset.univ F k) (hm : 0 < m) (hk : 0 < k)
    (hr : reverseSet F = F) (γ : ℝ) :
    Binary (generator F γ) F (start m) (uniform F) (-(m*γ)) (m*γ) (lastCoupling m k) := by
  have hp : 0 < (Finset.univ : Finset (Label m)).card := by simp [Label]
  have he := h.projection hk
  rw [all_rows] at he
  have hv : op (oracle F) (uniform F) = uniform F := by
    rw [uniform,map_smul,included (show F ⊆ F from le_rfl)]
  refine ⟨?_,?_,he,hv,start_norm hm,(h.mark_norms hk hp).1⟩
  · have hs := start_shift F γ
    rw [shifted_eq,he] at hs
    linear_combination (norm := module) hs
  have hs := h.last_marks hm γ
  rw [shifted_eq,hr,all_rows] at hs
  push_cast at hs ⊢
  linear_combination (norm := module) hs

/-- A symmetric set of cyclic offsets gives a reversal-closed event. -/
theorem closed_offsets {P : Finset (Label m)} (hp : ∀ a, -a ∈ P ↔ a ∈ P) :
    reverseSet (byOffset P) = byOffset P := by
  ext1 v
  rw [in_reverse]
  simp [byOffset,reverse_offset,hp]

/-- Exact correspondence between Figure 7a and a two-mark complete graph
of size M, with different absolute energy shifts. -/
theorem sevenA_binary (hm : 3 ≤ m) (γ : ℝ) :
    Binary (generator (figureSevenA m) γ) (figureSevenA m) (start m)
      (uniform (figureSevenA m)) (-(m*γ)) (m*γ) (lastCoupling m 2) := by
  obtain ⟨h₀,hc,hp⟩ := symmetric_size hm
  exact (offset_layout h₀ hc).binary (by omega) (by decide) (closed_offsets hp) γ

/-- The entire marked probability curve at arbitrary positive rate. -/
theorem sevenA_curve (hm : 3 ≤ m) (hg : 0 < γ) (t : ℝ) :
    chance (figureSevenA m) (walk (generator (figureSevenA m) γ) t (start m)) =
      curve m 2 γ t := by
  have hn : 0 < m := by omega
  have hc := (overlap_range (by decide : 0 < 2) (show 2 < m by omega)).1
  rw [(sevenA_binary hm γ).probability (by positivity) hc,curve_eq hn _ hg]

/-- The actual uniform input gives
an exact final transfer at every admissible finite size in Figure 7a. -/
theorem sevenA_exact (hm : 3 ≤ m) :
    walk (generator (figureSevenA m) (1/m)) (lastTime m 2) (start m) =
      (phase (-1) (lastTime m 2)*Complex.I) • uniform (figureSevenA m) ∧
    chance (figureSevenA m)
      (walk (generator (figureSevenA m) (1/m)) (lastTime m 2) (start m)) = 1 := by
  have hn : 0 < m := by omega
  have h := sevenA_binary hm (1/m)
  have hc := (overlap_range (by decide : 0 < 2) (show 2 < m by omega)).1
  have ht := last_clock hn (by decide : 0 < 2)
  rw [mul_one_div_cancel (by positivity : (m:ℝ) ≠ 0)] at h
  exact ⟨h.transfer hc ht,h.success hc ht⟩

end Qatlib.Papers.WongMultimark16.Search.Physical
