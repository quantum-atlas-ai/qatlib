/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Example.Failure

@[expose] public section

/-!
# Repetition threshold and useful physical time

The first cumulative failure probability of at least one half is a
concrete constant-error stopping rule. All bounds apply to the measured
circuits from page 6 on every initial density operator.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Example

open Matrix
open Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder
open Qatlib.Concepts.LindbladFlow.GkslSemigroup
open Qatlib.Concepts.LindbladFlow.GkslSemigroup.LindbladSemigroupCore
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.SchattenDiamond.DiamondNorm
open Qatlib.Concepts.ReferenceError.RefTraceError

open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.Decomposition
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.BlockEncoding.EncodingCore

variable {δ t : ℝ}

private theorem half_bound {p : ℝ} (hp : 0 ≤ p) (hu : p < 1) {n : ℕ}
    (hn : 1 ≤ n*(1-p)) : p^n ≤ 1/2 := by
  have hb := one_add_mul_le_pow (a := 1-p) (by linarith only [hu]) n
  have hk : 2 ≤ (1+(1-p))^n := by linarith only [hb,hn]
  have ha : p*(1+(1-p)) ≤ 1 := by linarith only [sq_nonneg (1-p)]
  have he : (p*(1+(1-p)))^n ≤ 1 := pow_le_one₀ (mul_nonneg hp (show 0 ≤ 1+(1-p) by linarith only [hu])) ha
  rw [mul_pow] at he
  linarith only [he,mul_le_mul_of_nonneg_left hk (pow_nonneg hp n)]

/-- Compare the first threshold time with the reciprocal failure probability. -/
theorem threshold {p : ℝ} (hp : 0 ≤ p) (hu : p < 1) :
    ∃ n : ℕ, (p^n ≤ 1/2 ∧ ∀ k < n, 1/2 < p^k) ∧
      1/2 ≤ n*(1-p) ∧ n*(1-p) ≤ 2 := by
  classical
  have hx := sub_pos.mpr hu
  let b : ℕ := ⌈1/(1-p)⌉₊
  have hb : p^b ≤ 1/2 := half_bound hp hu
    ((div_le_iff₀ hx).mp (Nat.le_ceil (1/(1-p))))
  have h : ∃ n : ℕ, p^n ≤ 1/2 := ⟨b,hb⟩
  let n := Nat.find h
  have he : p^n ≤ 1/2 := Nat.find_spec h
  refine ⟨n,⟨he,fun k hk => not_le.mp (Nat.find_min h hk)⟩,?_,?_⟩
  · have hk := one_add_mul_le_pow (a := p-1) (by linarith only [hp]) n
    rw [add_sub_cancel] at hk
    linarith only [hk,he]
  · have hnb : (n:ℝ) ≤ b := by exact_mod_cast Nat.find_min' h hb
    have ht := mul_le_mul_of_nonneg_right (hnb.trans
      (Nat.ceil_lt_add_one (show 0 ≤ 1/(1-p) by positivity)).le) hx.le
    rw [add_mul,div_mul_cancel₀ _ hx.ne'] at ht
    linarith only [ht,hp]

/-- The first all-success probability below or equal to one half, shared
across all input density operators. -/
def HalfFailure (K : Fin 2 → Operator 2) (n : ℕ) : Prop :=
  ∀ X : Operator 2, IsDensityOperator X →
    probability K n X ≤ 1/2 ∧ ∀ k < n, 1/2 < probability K k X

/-- The Stinespring method allows Θ(1/√t) repetitions. The useful
duration at the threshold is between √t/4 and 8√t. -/
theorem standard_time (h : 0 < t) (h' : t ≤ 1) :
    ∃ n : ℕ, HalfFailure (standardObserved (decay t)) n ∧
      (1/4 ≤ n*Real.sqrt t ∧ n*Real.sqrt t ≤ 8) ∧
      Real.sqrt t/4 ≤ n*t ∧ n*t ≤ 8*Real.sqrt t := by
  have ha := (failure h.le h').1
  obtain ⟨n,he,hl,hu⟩ := threshold
    (show 0 ≤ conventional (decay t) by rw [conventional]; positivity)
    (by linarith only [ha.1,Real.sqrt_pos.mpr h])
  have hw : 1/4 ≤ n*Real.sqrt t ∧ n*Real.sqrt t ≤ 8 := by
    constructor
    · linarith only [hl,mul_le_mul_of_nonneg_left ha.2 (Nat.cast_nonneg n)]
    · linarith only [hu,mul_le_mul_of_nonneg_left ha.1 (Nat.cast_nonneg n)]
  refine ⟨n,?_,hw,?_,?_⟩
  · intro X hx
    exact ⟨by rw [(probabilities h.le _ hx).1]; exact he.1,
      fun k hk => by rw [(probabilities h.le _ hx).1]; exact he.2 k hk⟩
  · have hs := mul_le_mul_of_nonneg_right hw.1 (Real.sqrt_nonneg t)
    rw [mul_assoc,Real.mul_self_sqrt h.le] at hs
    linarith only [hs]
  · have hs := mul_le_mul_of_nonneg_right hw.2 (Real.sqrt_nonneg t)
    rw [mul_assoc,Real.mul_self_sqrt h.le] at hs
    exact hs

/-- The channel method allows Θ(1/t) repetitions, achieving a duration
between one half and eight even as t approaches zero. -/
theorem channel_time (h : 0 < t) (h' : t ≤ 1) :
    ∃ n : ℕ, HalfFailure (channelObserved (decay t)) n ∧ 1/2 ≤ n*t ∧ n*t ≤ 8 := by
  have ha := (failure h.le h').2
  have hb := decay_pos h
  obtain ⟨n,he,hl,hu⟩ := threshold
    (show 0 ≤ direct (decay t) by rw [direct]; positivity)
    (by linarith only [ha.1,h])
  refine ⟨n,?_,hl.trans (mul_le_mul_of_nonneg_left ha.2 (Nat.cast_nonneg n)),?_⟩
  · intro X hx
    exact ⟨by rw [(probabilities h.le _ hx).2]; exact he.1,
      fun k hk => by rw [(probabilities h.le _ hx).2]; exact he.2 k hk⟩
  · linarith only [hu,mul_le_mul_of_nonneg_left ha.1 (Nat.cast_nonneg n)]

end Qatlib.Papers.LindbladSim16.MainResults.Example
