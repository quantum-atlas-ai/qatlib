/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.ShortScale.Idle
public import Qatlib.Papers.LindbladSim16.MainResults.Native.Extreme

@[expose] public section

/-!
# A lower cut on normalized time cannot be dropped from Remark 3

This only concerns a gate bound uniform in every positive time with a
large ratio. It leaves the usual large-time interpretation open.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.ShortScale

open Matrix hiding gram
open Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder
open Qatlib.Concepts.LindbladFlow.GkslSemigroup
open Qatlib.Concepts.LindbladFlow.GkslSemigroup.LindbladSemigroupCore
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.SchattenDiamond.DiamondNorm
open Qatlib.Concepts.ReferenceError.RefTraceError

open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.Euler
open Qatlib.Papers.LindbladSim16.MainResults.Circuit
open Qatlib.Papers.RepeatedLind23.MainResults.Collision
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.BlockEncoding.Encoding
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Foundations.OperatorErrors.OperatorError


open Qatlib.Foundations.BooleanFourier.CubeExpansion
open Qatlib.Papers.LindbladSim16.MainResults.GateBound
open Qatlib.Papers.LindbladSim16.MainResults.LocalBound

variable {n g : ℕ} {t ε : ℝ} {A : Type} [Fintype A] [DecidableEq A]

theorem gap (hn : 0 < n) (ht : 0 < t) (hu : t ≤ 1) {x : ℝ} (hx : n+1 < x) :
    t / Real.exp x < 1 - Real.exp (-(2*t/(n:ℝ))) := by
  have hn' : 0 < (n:ℝ) := by positivity
  rw [Real.exp_neg,←one_div]
  refine lt_of_lt_of_le ?_ (sub_le_sub_left
    (one_div_le_one_div_of_le (by positivity) (Real.add_one_le_exp (2*t/(n:ℝ)))) 1)
  have hh : (n:ℝ) + 2*t < 2*Real.exp x := by linarith only [hn',hx,hu,Real.add_one_le_exp x]
  field_simp
  nlinarith only [mul_lt_mul_of_pos_left hh ht]

theorem price {x B : ℝ} (hx : 1 < x) (hl : 1 ≤ Real.log x)
    (hb : 0 ≤ B) (hc : B < x) :
    B * Native.factor (1/x^3) (1/x^3 / Real.exp x) < 1 := by
  have hp : 0 < x := zero_lt_one.trans hx
  rw [Native.factor,div_div_cancel₀ (by positivity : (1:ℝ) / x^3 ≠ 0),Real.log_exp]
  calc
    _ ≤ B * (1/x^3 * x^2) := mul_le_mul_of_nonneg_left (div_le_self (by positivity) hl) hb
    _ = B / x := by field_simp
    _ < 1 := (div_lt_one hp).mpr hc

/-- At each fixed positive wire count, even arbitrary dependence B on n
fails if one requires only a large ratio. The normalized time can be
forced below any prescribed positive threshold. -/
theorem ratio_only (hn : 0 < n) (R B : ℝ) (hb : 0 ≤ B) {a : ℝ} (ha : 0 < a) :
    (input (site (n:=n))).scale = 1 ∧
    ∃ t ε : ℝ, ∃ ht : 0 < t, t < a ∧ 0 < ε ∧ R < Real.log (t/ε) ∧
      1 < Real.log (t/ε) ∧
      ∀ (A : Type) [Fintype A] [DecidableEq A] (g : ℕ) (u : Program (Fin n) A g),
        (g:ℝ) ≤ B * Native.factor t ε →
        ∃ X : Joint (dim (Fin n)) (dim (Fin n)), X.traceNorm = 1 ∧
          ε < (tensorLeft ((realize u).map - target n ht.le) X).traceNorm := by
  obtain ⟨x,hx⟩ := exists_gt (max (max R B) (max (n+1:ℝ) (max (Real.exp 1) (1/a))))
  simp only [max_lt_iff] at hx
  obtain ⟨⟨hr,hc⟩,hnx,he,ha'⟩ := hx
  have hu : 1 < x := by linarith only [Nat.cast_nonneg n (α:=ℝ),hnx]
  have hp : 0 < x := zero_lt_one.trans hu
  have hl : 1 ≤ Real.log x := (Real.le_log_iff_exp_le hp).mpr he.le
  have ht : 0 < 1/x^3 := by positivity
  have hs : 1/x^3 ≤ 1/x := one_div_le_one_div_of_le hp (le_self_pow₀ hu.le (by norm_num))
  refine ⟨input_scale _ hn,1/x^3,1/x^3/Real.exp x,ht,hs.trans_lt ?_,by positivity,?_,?_,?_⟩
  · exact (one_div_lt ha hp).mp ha'
  · rwa [div_div_cancel₀ ht.ne',Real.log_exp]
  · rwa [div_div_cancel₀ ht.ne',Real.log_exp]
  intro A _ _ g u hg
  apply normalized_test (by positivity)
  intro h
  have h₁ := required ht.le (by positivity) (gap hn ht (hs.trans
    (div_le_self zero_le_one hu.le)) hnx) u h
  have h₂ : (g:ℝ) < 1 := hg.trans_lt (price hu hl hb hc)
  have : g < 1 := by exact_mod_cast h₂
  omega

end Qatlib.Papers.LindbladSim16.MainResults.ShortScale
