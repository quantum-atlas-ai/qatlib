/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.Connectivity14.MainResults.Physical.Geometric
public import Qatlib.Papers.Connectivity14.MainResults.Physical.JoinedCost
public import Qatlib.Papers.Connectivity14.MainResults.Physical.SimplexProgram
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Trial counts and expected physical time for both graph families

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

/-- Independent joined-clique trials need two runs on average in the
limit. The expected total evolution time has square-root growth. -/
theorem joined_mean {f : ℕ → ℝ} (h : Joined.trials f) :
    Tendsto (fun m => trialsNeeded (f m)) atTop (𝓝 2) ∧
    Asymptotics.IsTheta atTop (fun m => expected (f m) (Joined.time m))
      (fun m => Real.sqrt (Fintype.card (Joined.Vertex m))) := by
  have hd := Joined.interval h
  constructor
  · simpa using mean_limit (by norm_num : (0:ℝ) < 1/2) (Joined.limit h) (hd.mono fun _ hh => hh.2)
  have ht := Joined.runtime (by decide : 0 < 1)
  simp only [Nat.cast_one,one_mul] at ht
  exact mean_order hd (fun m => by unfold Joined.time; positivity) ht

/-- The physical marked probability is bounded by one, for any rate. -/
theorem simplex_unit (hm : 0 < m) (u : Simplex.Vertex m) (γ : ℝ) :
    Simplex.success u γ ≤ 1 := by
  have h := PiLp.norm_apply_le (Simplex.output u γ) u
  rw [Simplex.output_norm hm] at h
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq (one_pow 2)

/-- The simplex algorithm needs asymptotically one run, even charging
both stages to every trial. -/
theorem simplex_mean {f g : ℕ → ℝ} (h : Simplex.experiments f g) :
    Tendsto (fun m => trialsNeeded (g m)) atTop (𝓝 1) ∧
    Asymptotics.IsTheta atTop (fun m => expected (g m) (simplexTotalTime m))
      (fun m => nPow34 (Fintype.card (Simplex.Vertex m))) := by
  have hl := (Simplex.converges h).2
  have hu : ∀ᶠ m in atTop, g m ≤ 1 := by
    refine (h.and (eventually_gt_atTop 0)).mono fun m hm => ?_
    obtain ⟨⟨u,γ,_,_,he⟩,hp⟩ := hm
    exact he.le.trans (simplex_unit hp u γ)
  have hd := (hl.eventually_const_lt (by norm_num : (1:ℝ)/4 < 1)).and hu
  constructor
  · simpa using mean_limit one_pos hl hu
  have ht := Simplex.runtime (fun m => gammaC1 m)
  simp only [Simplex.duration] at ht
  exact mean_order (hd.mono fun _ h => ⟨h.1.le,h.2⟩)
    (fun _ => by unfold simplexTotalTime simplexTime1 simplexTime2; positivity) ht

end Qatlib.Papers.Connectivity14.MainResults.Physical
