/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.Transition
public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.OffCritical
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# The two phase-transition branches for d greater than two

The reference is [ChildsGoldstone2004], [arXiv:quant-ph/0306054v2](https://arxiv.org/abs/quant-ph/0306054v2).
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.SpatialSearch03.MainResults.Resolvent

open Finset Matrix
open Qatlib.Foundations.PureStateMath
open ThetaSums
open scoped ComplexConjugate

variable {n d : ℕ} [NeZero n]


/-- Numerators in the uniform-state loss bound, expressed in side
length n. Division by the volume gives n⁻² at d = 3, logarithmic loss
over volume at d = 4 and inverse volume at d > 4. -/
def transitionRate (n d : ℕ) : ℝ :=
  if d = 3 then 217/256 * n
  else if d = 4 then (81/64) * (1 + Real.log n) + 1/256
  else (4 * 3 ^ d + 1) / 256

/-- The finite-size moments obey all three rates in (51) and (58). -/
theorem transition_rate (hd : 3 ≤ d) : latSum2 n d ≤ transitionRate n d := by
  have : NeZero d := ⟨by omega⟩
  unfold transitionRate
  split
  · next h => subst d;exact third_square_bound n
  split
  · next h => subst d;exact latSum2_le_log (NeZero.pos n)
  exact latSum2_le (NeZero.pos n) (by omega)

/-- For any fixed distance from the continuum center the finite center
is eventually within half that distance. -/
theorem center_close (d : ℕ) (hd : 3 ≤ d) {a : ℝ} (ha : 0 < a) :
    ∃ n₀ : ℕ, 1 < n₀ ∧ ∀ n ≥ n₀, ∀ [NeZero n],
      |latSum1 n d - continuum d| ≤ a/2 := by
  obtain ⟨m,hm⟩ := exists_nat_gt (6 * budget d / a)
  refine ⟨max (d+2) m,by omega,?_⟩
  intro n hn inst
  have hs := (div_le_iff₀ ha).mp (hm.le.trans (Nat.cast_le.mpr (show m ≤ n by omega)))
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast (NeZero.pos n)
  have hi := le_self_pow₀ hn' (show d-2 ≠ 0 by omega)
  apply le_of_mul_le_mul_left _ (volume_pos n (d-2))
  linarith [first_moment_error hd (show d+1 < n by omega),
    mul_le_mul_of_nonneg_right hi ha.le]

/-- The two sides of the transition, uniform over positive couplings.
The near-uniform state moves from the least positive level to the ground
level as the coupling crosses I₁,d. -/
theorem continuum_transition (d : ℕ) (hd : 3 ≤ d) {a : ℝ} (ha : 0 < a) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ [NeZero n], ∀ γ : ℝ, 0 < γ →
      (continuum d + a ≤ γ → concentration true n d γ (a/2) (transitionRate n d)) ∧
      (γ + a ≤ continuum d → concentration false n d γ (a/2) (4*transitionRate n d)) := by
  obtain ⟨m,hm,h⟩ := center_close d hd ha
  refine ⟨m,?_⟩
  intro n hn inst γ hg
  obtain ⟨h1,h2⟩ := abs_le.mp (h n hn)
  constructor
  · intro hc
    exact (ground_transition hg (by positivity) (by linarith)).mono (transition_rate hd)
  · intro hc
    exact (excited_transition (hm.trans_le hn) (by omega) hg (by positivity)
      (by linarith)).mono (mul_le_mul_of_nonneg_left (transition_rate hd) (by norm_num))

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
