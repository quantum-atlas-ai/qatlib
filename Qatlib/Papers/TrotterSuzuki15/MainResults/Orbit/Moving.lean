/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Orbit.Density
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Translated tests on an arbitrary bounded arc

We study the fixed-state version of the product estimate (5) in [TrotterSuzuki15].
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Orbit

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang Trajectory DomainFlow
open UniformSpace Filter Set
open scoped Topology InnerProductSpace

variable {D : Type} [NormedAddCommGroup D] [InnerProductSpace ℂ D]
variable {J : Type} [Fintype J] {H : J → Operator D} {U : ℝ → Gate (Completion D)}
variable {A B X Y : Operator D} {v w : D} {z : ℝ → D} {t x y a b C M h : ℝ}
local notation "⟪" x ", " y "⟫" => inner ℂ x y

/-- A moving strong test against a bounded weakly differentiable
function, with both derivatives taken relative to the same set. -/
theorem moving {S : Set ℝ} {F G : ℝ → D} {u p : D}
    (hf : HasDerivWithinAt F u S t)
    (hg : ∀ w : D, HasDerivWithinAt (fun s => ⟪w, G s⟫) ⟪w, p⟫ S t)
    (hb : ∀ s ∈ S, ‖G s‖ ≤ M) :
    HasDerivWithinAt (fun s => ⟪F s, G s⟫)
      (⟪u, G t⟫ + ⟪F t, p⟫) S t := by
  let l := 𝓝[S \ {t}] t
  have he := hasDerivWithinAt_iff_tendsto_slope.mp hf
  have hh := (tendsto_iff_norm_sub_tendsto_zero.mp he).mul_const M
  rw [zero_mul] at hh
  have hz : Tendsto (fun s => ⟪slope F t s - u, G s⟫) l (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
      (Eventually.of_forall fun _ => norm_nonneg _) ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hb s hs.1) (norm_nonneg _))
  have hc : Tendsto (fun s => ⟪u, G s⟫) l (𝓝 ⟪u, G t⟫) :=
    (hg u).continuousWithinAt.mono sdiff_subset
  have hw := hasDerivWithinAt_iff_tendsto_slope.mp (hg (F t))
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have h := (hz.add hc).add hw
  rw [zero_add] at h
  refine h.congr' (Eventually.of_forall fun s => ?_)
  simp only [slope_def_module,inner_sub_left,inner_smul_left_eq_smul,
    sub_add_cancel,← smul_add,sub_add_sub_cancel]

/-- Derivatives of the transported pairing depend only on the
commutator, even when the translated test leaves the domain. -/
theorem translated (hU : Generated X U) (hz : Along U v z (uIcc x y))
    (hy : Testable Y) (hm : 0 ≤ M) (hc : 0 ≤ C)
    (ho : ∀ s ∈ uIcc x y, ‖Y (z s)‖ ≤ M)
    (hx : ∀ s ∈ uIcc x y, ‖X (Y (z s))‖ ≤ M)
    (ha : ∀ s ∈ uIcc x y, ‖ad X Y (z s)‖ ≤ C)
    (w : D) (h : ℝ) (ht : t ∈ uIcc x y) :
    HasDerivWithinAt (fun s => ⟪U (h+s) w, (Y (z s) : Completion D)⟫)
      (-⟪U (h+t) w, (ad X Y (z t) : Completion D)⟫) (uIcc x y) t := by
  have hf : HasDerivAt (fun s => U (h+s) (w : Completion D)) (U (h+t) (X w)) t := by
    simpa [Function.comp_def] using!
      (velocity hU w (h+t)).scomp t ((hasDerivAt_id' t).const_add h)
  have hb (s) (hs : s ∈ uIcc x y) : ‖Y (X (z s))‖ ≤ M+C := by
    have he : Y (X (z s)) = X (Y (z s)) - ad X Y (z s) := by
      change _ = _ - (X (Y (z s)) - Y (X (z s)))
      rw [sub_sub_cancel]
    rw [he]
    exact (norm_sub_le _ _).trans (add_le_add (hx s hs) (ha s hs))
  have hg := extend_derivative (add_nonneg hm hc) hb
    (F := fun r => Y (z r)) (fun u _ hs => hy.derivative hU hz hs u) ht
  have hh := moving (M := M) hf.hasDerivWithinAt hg
    (by intro s hs; rw [Completion.norm_coe]; exact ho s hs)
  rw [translated_skew hU] at hh
  change HasDerivWithinAt _ (-⟪_, ((X (Y (z t)) - Y (X (z t)) : D) : Completion D)⟫) _ _
  rw [Completion.coe_sub,inner_sub_right,neg_sub,sub_eq_neg_add]
  exact hh

end Qatlib.Papers.TrotterSuzuki15.MainResults.Orbit
