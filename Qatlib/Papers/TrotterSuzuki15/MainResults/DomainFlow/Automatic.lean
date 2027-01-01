/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow.Stable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Strong graph regularity follows from invariant finite Lie closure
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang Trajectory
open Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology
variable {D : Type} [NormedAddCommGroup D] [InnerProductSpace ℂ D]
local notation "⟪" x ", " y "⟫" => inner ℂ x y

variable {J : Type} [Fintype J] {H : J → Operator D} {g : Flow D}


/-- Weak differentiation and the graph estimate on the generator
input give local Lipschitz control of each observed orbit. -/
theorem Stable.lipschitz (h : Stable g H) (v : D) {K : Set ℝ} (hk : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x y, uIcc x y ⊆ K → ∀ i,
      ‖H i (g.act y v) - H i (g.act x v)‖ ≤ C*dist x y := by
  obtain ⟨C,hc,he⟩ := h.bounded (g.gen v) hk
  refine ⟨C,hc,fun x y hxy i => ?_⟩
  refine weak_arc (z := fun s => H i (g.act s v)) hc fun w => ?_
  refine ⟨fun t => ⟪w, H i (g.act t (g.gen v))⟫,fun t _ =>
    ((h.skew i).weak_derivative g w v t).hasDerivWithinAt,?_⟩
  intro t ht
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (he _ (hxy ht) i)
    (norm_nonneg _))

/-- Strong continuity of every observed orbit follows on the
common invariant domain. -/
theorem Stable.continuous (h : Stable g H) (i : J) (v : D) :
    Continuous (fun s => H i (g.act s v)) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  let K := Icc (x-1) (x+1)
  obtain ⟨C,_,he⟩ := h.lipschitz v (show IsCompact K from isCompact_Icc)
  have hx : x ∈ K := ⟨by linarith,by linarith⟩
  have hK : K ∈ 𝓝 x := Icc_mem_nhds (by linarith) (by linarith)
  rw [ContinuousAt,tendsto_iff_norm_sub_tendsto_zero]
  have hh : Tendsto (fun y => C*dist x y) (𝓝 x) (𝓝 0) := by
    have hc : Continuous (fun y => C*dist x y) := by fun_prop
    simpa only [dist_self,mul_zero] using hc.continuousAt (x := x) |>.tendsto
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
    (Eventually.of_forall fun _ => norm_nonneg _) ?_
  filter_upwards [hK] with y hy
  refine he x y ?_ i
  intro z hz
  rcases mem_uIcc.mp hz with hz|hz
  · exact ⟨hx.1.trans hz.1,hz.2.trans hy.2⟩
  exact ⟨hy.1.trans hz.1,hz.2.trans hx.2⟩

/-- A continuous vector-valued weak derivative is the strong
derivative, using the same domain as its space of test vectors. -/
theorem weak_strong {z d : ℝ → D} (hd : Continuous d)
    (h : ∀ (w : D) t, HasDerivAt (fun s => ⟪w, z s⟫) ⟪w, d t⟫ t) (x : ℝ) :
    HasDerivAt z (d x) x := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero,Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨δ,hδ,he⟩ := Metric.continuousAt_iff.mp (hd.continuousAt (x := x)) c hc
  filter_upwards [Metric.ball_mem_nhds (0:ℝ) hδ] with y hy
  let f := fun t => z t - (t-x) • d x
  have hm : ‖f (x+y) - f x‖ ≤ c*dist x (x+y) := by
    apply weak_arc hc.le
    intro w
    refine ⟨fun t => ⟪w, d t - d x⟫,?_,?_⟩
    · intro t _
      have ha := ((hasDerivAt_id' t).sub_const x).smul_const ⟪w, d x⟫
      simpa only [f,inner_sub_right,inner_smul_right_eq_smul,one_smul]
        using! ((h w t).sub ha).hasDerivWithinAt (s := uIcc x (x+y))
    · intro t ht
      have hdist : dist t x < δ := by
        rw [dist_comm]
        refine (interval_dist ht).trans_lt ?_
        simpa only [Real.dist_eq,sub_zero,show x-(x+y) = -y by ring,abs_neg]
          using Metric.mem_ball.mp hy
      have ha := he hdist
      rw [dist_eq_norm] at ha
      exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ha.le (norm_nonneg _))
  simpa only [f,add_sub_cancel_left,sub_self,zero_smul,sub_zero,sub_right_comm,
      Real.dist_eq,show x-(x+y) = -y by ring,abs_neg,Real.norm_eq_abs]
    using hm

/-- The unbounded strong product rule on a finite Lie family is
automatic from skew symmetry, the algebraic relations and a common
domain invariant under the physical groups. -/
theorem Stable.compatible (h : Stable g H) (i : J) : Compatible g (H i) := by
  intro v t
  rw [g.commutes]
  exact weak_strong (h.continuous i (g.gen v)) (fun w => (h.skew i).weak_derivative g w v) t

end Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow
