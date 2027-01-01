/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.WongMultimark16.Search.Physical.SevenRoots
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Lifting the two exact roots of Figure 7a to vertex amplitudes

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
variable {a b c t σ : ℝ} {j : Fin 2}

namespace Seven

/-- The displayed combination of uniform marked and unmarked amplitudes. -/
def state (m : ℕ) (r : ℝ) :=
  (Undirected.data m 2).embed (Undirected.color (symmetric m)) (column r)

/-- The independent coordinates give a nonzero state for every real ratio. -/
theorem state_ne (hm : 3 ≤ m) (a : ℝ) : state m a ≠ 0 := by
  obtain ⟨h₀,hc,hp⟩ := symmetric_size hm
  have h := Undirected.realize hp h₀ hc (by decide) (by omega)
  have he : column a ≠ 0 := by
    intro hx
    have hh := congrArg (fun z : EuclideanSpace ℂ (Fin 2) => z 1) hx
    simp [column] at hh
  exact norm_pos_iff.mp ((norm_pos_iff.mpr he).trans_eq (h.isometry (column a)).symm)

/-- The color matrix has exactly the same eigenstate equation as its
physical embedding, including the common shift. -/
theorem physical_iff (hm : 3 ≤ m) (γ a b : ℝ) :
    op (generator (figureSevenA m) γ) (state m a) = (b:ℂ) • state m a ↔
    op (matrix m γ) (column a) = (b:ℂ) • column a := by
  obtain ⟨h₀,hc,hp⟩ := symmetric_size hm
  have h := Undirected.realize hp h₀ hc (by decide) (by omega)
  have hi : Function.Injective ((Undirected.data m 2).embed (Undirected.color (symmetric m))) := by
    intro u v e
    have he := h.isometry (u-v)
    rw [map_sub,e,sub_self,norm_zero] at he
    exact sub_eq_zero.mp (norm_eq_zero.mp he.symm)
  rw [state,← (sevenA_reduction hm).2.1,h.search,exact_matrix hm,← map_smul,hi.eq_iff]

/-- Both exact branches in the original graph. -/
theorem physical_roots (hm : 3 ≤ m) (hg : 0 < γ) (he : σ^2 = (gap m 2 γ)^2) :
    state m (ratio m γ σ) ≠ 0 ∧
    op (generator (figureSevenA m) γ) (state m (ratio m γ σ)) =
      (branch m γ σ:ℂ) • state m (ratio m γ σ) ∧
    Level (generator (figureSevenA m) γ) (branch m γ σ) := by
  have ht := (physical_iff hm _ _ _).mpr (roots hm hg he)
  exact ⟨state_ne hm _,ht,to_level (state_ne hm _) ht⟩

/-- The asymptotic balanced sums do not satisfy finite-size
eigenvector identities on the actual graph. -/
theorem physical_unequal (hm : 3 ≤ m) (ha : a^2 = 1) (b : ℝ) :
    op (generator (figureSevenA m) (1/m)) (state m a) ≠ (b:ℂ) • state m a :=
  fun he => unequal hm ha b ((physical_iff hm _ _ _).mp he)

/-- The exact radical of Appendix B.3 is the positive gap. -/
theorem appendix_gap (m : ℕ) (γ : ℝ) :
    gap m 2 γ = Real.sqrt (1 + 8*γ-2*m*γ+(m:ℝ)^2*γ^2) := by
  unfold gap
  congr 1
  push_cast
  ring

end Seven

end Qatlib.Papers.WongMultimark16.Search.Physical
