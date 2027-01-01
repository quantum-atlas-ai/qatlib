/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow.Weak
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Weak differentiation of the conjugated generator on bounded arcs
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

/-- A strongly differentiable test vector may vary against a weakly
differentiable vector function on any set where the latter is bounded. -/
theorem weak_pair {F G : ℝ → D} {S : Set ℝ} {C t : ℝ} {u v : D}
    (hf : HasDerivAt F u t)
    (hg : ∀ w : D, HasDerivAt (fun s => ⟪w, G s⟫) ⟪w, v⟫ t)
    (hb : ∀ s ∈ S, ‖G s‖ ≤ C) :
    HasDerivWithinAt (fun s => ⟪F s, G s⟫)
      (⟪u, G t⟫ + ⟪F t, v⟫) S t := by
  let l := 𝓝[S \ {t}] t
  have he : Tendsto (slope F t) l (𝓝 u) :=
    hasDerivWithinAt_iff_tendsto_slope.mp hf.hasDerivWithinAt
  have hz : Tendsto (fun s => ⟪slope F t s - u, G s⟫) l (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hh := (tendsto_iff_norm_sub_tendsto_zero.mp he).mul_const C
    rw [zero_mul] at hh
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
      (Eventually.of_forall fun _ => norm_nonneg _) ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hb s hs.1) (norm_nonneg _))
  have hc : Tendsto (fun s => ⟪u, G s⟫) l (𝓝 ⟪u, G t⟫) :=
    (hg u).continuousAt.continuousWithinAt
  have hw : Tendsto (slope (fun s => ⟪F t, G s⟫) t) l (𝓝 ⟪F t, v⟫) :=
    hasDerivWithinAt_iff_tendsto_slope.mp (hg (F t)).hasDerivWithinAt
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have h := (hz.add hc).add hw
  rw [zero_add] at h
  refine h.congr' (Eventually.of_forall fun s => ?_)
  simp only [slope_def_module,inner_sub_left,inner_smul_left_eq_smul,
    sub_add_cancel,← smul_add,sub_add_sub_cancel]

/-- Weak derivative of the transported observable on any bounded
arc. No continuity of the vector-valued observed orbit is assumed. -/
theorem Skew.pair_derivative {Y : Operator D} (hy : Skew Y) (g : Flow D)
    (w v : D) (t : ℝ) {S : Set ℝ} {C : ℝ} (hb : ∀ s ∈ S, ‖Y (g.act s v)‖ ≤ C) :
    HasDerivWithinAt (fun s => ⟪g.act s w, Y (g.act s v)⟫)
      (-⟪g.act t w, ad g.gen Y (g.act t v)⟫) S t := by
  have h := weak_pair (g.velocity w t) (fun z => hy.weak_derivative g z v t) hb
  rw [← g.commutes,← g.commutes] at h
  change HasDerivWithinAt _ (-⟪g.act t w, g.gen (Y (g.act t v)) -
    Y (g.gen (g.act t v))⟫) _ _
  rw [inner_sub_right,g.skew,neg_sub,sub_neg_eq_add,add_comm]
  exact h

end Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow
