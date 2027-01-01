/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.PhysicalTime.Sites
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Polylogarithmic precision cannot by itself cover arbitrarily short times
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.PhysicalTime

open Matrix hiding gram
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.BooleanFourier.CubeExpansion
open Qatlib.Concepts.SchattenDiamond.DiamondNorm
open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.GateBound
open Qatlib.Papers.LindbladSim16.MainResults.LocalBound (site)
open Qatlib.Papers.LindbladSim16.MainResults.SignLogic (data)
open Qatlib.Papers.LindbladSim16.MainResults.SpinPauli (Printed)

variable {n d m : ℕ} {W : Type} [Fintype W] [DecidableEq W]

private theorem cheap {x B : ℝ} (hx : 1 < x) (hb : B < x) (d : ℕ) :
    B*(1/x^(d+1))*Real.log ((1/x^(d+1))/(1/x^(d+1)/Real.exp x))^d < 1 := by
  have hp : 0 < x := zero_lt_one.trans hx
  rw [div_div_cancel₀ (by positivity : (1:ℝ)/x^(d+1) ≠ 0),Real.log_exp,pow_succ]
  exact (show B*(1/(x^d*x))*x^d = B/x by field_simp).trans_lt ((div_lt_one hp).mpr hb)

/-- The constant B may be any function of the fixed positive number
of wires and d any logarithmic degree. Even with unit coefficient
scale the multiplicative physical-time bound cannot be uniform down
to arbitrarily small durations on the sole condition of a large t/ε. -/
theorem small (hn : 0 < n) (R B : ℝ) (d : ℕ) {a : ℝ} (ha : 0 < a) :
    let L := input (site (n:=n))
    L.scale = 1 ∧
    ∃ t ε : ℝ, ∃ ht : 0 < t, t < a ∧ 0 < ε ∧ R < Real.log (t/ε) ∧
      1 < Real.log (t/ε) ∧
      ∀ (A : Type) [Fintype A] [DecidableEq A] (g : ℕ) (u : Program (Fin n) A g),
        (g:ℝ) ≤ B*t*Real.log (t/ε)^d →
          ¬ finiteDiamondNorm ((realize u).map - L.spec.flow t ht.le) ≤
            ENNReal.ofReal ε := by
  intro L
  obtain ⟨x,hx⟩ := exists_gt (max (max R B) (max (n+1:ℝ) (1/a)))
  simp only [max_lt_iff] at hx
  obtain ⟨⟨hr,hb⟩,hnx,ha'⟩ := hx
  have hu : 1 < x := by linarith only [Nat.cast_nonneg n (α:=ℝ),hnx]
  have hp := zero_lt_one.trans hu
  have ht : 0 < 1/x^(d+1) := by positivity
  have hs : 1/x^(d+1) ≤ 1/x :=
    one_div_le_one_div_of_le hp (le_self_pow₀ hu.le (by omega))
  refine ⟨input_scale _ hn,1/x^(d+1),1/x^(d+1)/Real.exp x,ht,hs.trans_lt ?_,
    by positivity,?_,?_,?_⟩
  · exact (one_div_lt ha hp).mp ha'
  · rwa [div_div_cancel₀ ht.ne',Real.log_exp]
  · rwa [div_div_cancel₀ ht.ne',Real.log_exp]
  intro A _ _ g u hg he
  have h₁ := ShortScale.required ht.le (by positivity) (ShortScale.gap hn ht (hs.trans
    (div_le_self zero_le_one hu.le)) hnx) u he
  have h₂ : (g:ℝ) < 1 := hg.trans_lt (cheap hu hb d)
  have : g < 1 := by exact_mod_cast h₂
  omega

end Qatlib.Papers.LindbladSim16.MainResults.PhysicalTime
