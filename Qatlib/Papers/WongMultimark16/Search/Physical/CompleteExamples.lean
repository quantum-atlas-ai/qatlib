/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.WongMultimark16.Search.Physical.CompleteSearch
public import Qatlib.Papers.WongMultimark16.Search.Physical.ExplicitRoots
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The marked eigenvector coefficients and the example of Figure 1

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

/-- The complete graph has both displayed eigenvectors in its original
vertex space. Each is nonzero when the two colors are nonempty. -/
theorem vectors (hk : 0 < k) (hc : k < n) (hf : F.card = k) (hg : 0 < γ) :
    let v := fun d => start n + (relative n k γ d:ℂ) • uniform F
    v (gap n k γ) ≠ 0 ∧ v (-gap n k γ) ≠ 0 ∧
    op (search F γ) (v (gap n k γ)) =
      ((γ-(1+n*γ)/2-gap n k γ/2:ℝ):ℂ) • v (gap n k γ) ∧
    op (search F γ) (v (-gap n k γ)) =
      ((γ-(1+n*γ)/2+gap n k γ/2:ℝ):ℂ) • v (-gap n k γ) := by
  have hn := hk.trans hc
  have h := model hn hk hf γ
  obtain ⟨hp,ht⟩ := overlap_range hk hc
  have he : γ-(1+n*γ)/2 = (γ-n*γ)+bias (n*γ) := by unfold bias; ring
  dsimp only
  rw [he]
  exact ⟨h.nonzero hp ht _,h.nonzero hp ht _,h.source_vectors hn hk hg⟩

/-- The first maximum for the numerical values in Figure 1b is exactly 8π. -/
theorem figureOne {G : Finset (Fin 1024)} (h : G.card = 4) :
    chance G (walk (search G (1/1024)) (8*Real.pi) (start 1024)) = 1 := by
  have he := (critical (by decide) (by decide) h).2.2
  rw [last_time_eq] at he
  have ht : Real.pi/2 * Real.sqrt ((1024:ℝ)/4) = 8*Real.pi := by
    rw [show (1024:ℝ)/4 = 16^2 by norm_num,Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 16)]
    ring
  simp only [Nat.cast_ofNat] at he
  rwa [ht] at he

end Complete

end Qatlib.Papers.WongMultimark16.Search.Physical
