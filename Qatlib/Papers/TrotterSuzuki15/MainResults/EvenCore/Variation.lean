/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.EvenCore.Exponential
public import Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow.Moving
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Strong approximation by commuting real-time groups
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.EvenCore

open Filter Set
open scoped Topology ContDiff
variable {d n : ℕ} {R x y : ℝ}
open DomainFlow
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]


/-- A relative curve with uniformly bounded velocity has a
Lipschitz bound from zero, for both signs of time. -/
theorem displacement {F W : ℝ → V} {C : ℝ}
    (h : ∀ u : ℝ, HasDerivAt F (W u) u) (hw : ∀ u, ‖W u‖ = C) (t : ℝ) :
    ‖F t - F 0‖ ≤ |t| * C := by
  have hd (s : ℝ) : HasDerivAt (fun x => F (x*t)) (t • W (s*t)) s := by
    simpa only [Function.comp_def,one_mul] using
      (h (s*t)).scomp s ((hasDerivAt_id' s).mul_const t)
  have hh := norm_image_sub_le_of_norm_deriv_le_segment_01' (C := |t| * C)
    (fun s _ => (hd s).hasDerivWithinAt) (fun s _ => by
      rw [norm_smul,Real.norm_eq_abs,hw])
  rwa [one_mul,zero_mul] at hh

/-- Comparing one bounded-generator flow with a commuting
realization. Only the second trajectory's initial velocity
is needed as data. -/
theorem flow_distance (g : Flow V) (U : ℝ → Gate V) (v w : V)
    (h₀ : U 0 v = v)
    (hd : ∀ t : ℝ, HasDerivAt (fun u => U u v) (U t w) t)
    (hc : ∀ t : ℝ, g.gen (U t v) = U t (g.gen v)) (t : ℝ) :
    dist (U t v) (g.act t v) ≤ |t| * ‖w - g.gen v‖ := by
  have hs (s : ℝ) : HasDerivAt (fun u => g.act (-u) (U u v))
      (g.act (-s) (U s (w - g.gen v))) s := by
    rw [map_sub,← hc]
    exact g.inverse_moving (hd s)
  have hh := displacement hs (C := ‖w - g.gen v‖)
    (fun s => by rw [LinearIsometryEquiv.norm_map,LinearIsometryEquiv.norm_map]) t
  rw [neg_zero,h₀,g.zero,← dist_eq_norm,← (g.act t).dist_map,← g.add,add_neg_cancel,g.zero] at hh
  exact hh

/-- On a dense set, convergence of generators gives pointwise
Cauchy convergence of a commuting sequence of unitary groups. -/
theorem cauchy_at (F : ℕ → Flow V) (v : V)
    (hc : ∀ n m t, (F m).gen ((F n).act t v) = (F n).act t ((F m).gen v))
    (hd : CauchySeq fun n => (F n).gen v) (t : ℝ) :
    CauchySeq (fun n => (F n).act t v) := by
  rw [Metric.cauchySeq_iff] at hd ⊢
  intro ε he
  obtain ⟨N,hN⟩ := hd (ε/(|t|+1)) (by positivity)
  refine ⟨N,fun n hn m hm => ?_⟩
  have hh := flow_distance (F m) (F n).act v ((F n).gen v)
    ((F n).zero v) ((F n).velocity v) (hc n m) t
  have hr := hN n hn m hm
  rw [dist_eq_norm,lt_div_iff₀' (by positivity)] at hr
  exact hh.trans_lt (by linarith [norm_nonneg ((F n).gen v - (F m).gen v)])

end Qatlib.Papers.TrotterSuzuki15.MainResults.EvenCore
