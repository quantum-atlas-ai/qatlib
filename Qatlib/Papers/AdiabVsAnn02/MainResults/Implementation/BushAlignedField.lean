/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.BushFiniteSpin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Uniform comparison of the quartic and quintic terms after translation

Ground-state and gap estimates for [AdiabVsAnn02],
arXiv:quant-ph/0201031v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation

open Qatlib.Papers.AdiabVsAnn02.MainResults
open Real Finset Filter Critical BushGap Oscillator Hermite
open scoped Topology
variable {n i j k l m p : ℕ} {s a b c h u v x y z α β d r e ε δ σ τ : ℝ}
variable {f g F G : ℕ → ℝ} {q : Bool} {E L μ T K R : ℝ}

namespace Correction

variable {X Y Z S A B : ℕ → ℝ} {I J : ℕ → ℕ} {H G₁ G₂ : ℕ → ℕ → ℝ}
variable {C M : ℝ} {r₁ r₂ : ℕ}

/-- Every fixed power agrees at matched sites up to the mesh, with only
polynomial dependence on position. -/
theorem aligned_power (k : ℕ) :
    Spread 2 (fun n i => aligned n i^k-point n i^k) := by
  induction k with
  | zero =>
    exact aligned_error.sub aligned_error |>.congr
      (Eventually.of_forall fun _ _ _ => by ring)
  | succ k ih =>
    have ht := point_spread.pow k
    rw [Nat.zero_mul] at ht
    refine ((ih.mul aligned_bound).add (aligned_error.mul ht)).congr ?_
    exact Eventually.of_forall fun _ _ _ => by ring

/-- The quartic has the same weighted accuracy as the positions. -/
theorem NearTime.quartic (h : NearTime S) :
    Spread 2 (fun n i => Hermite.quartic (Correction.parameter S n) (aligned n i)-
      Hermite.quartic (Correction.parameter S n) (point n i)) := by
  have ht := ((aligned_power 4).left fourthPower).add (h.parameter.spread.mul (aligned_power 2))
  refine (ht.sub (aligned_error.left Hermite.bias)).congr ?_
  exact Eventually.of_forall fun _ _ _ => by rw [Hermite.quartic,Hermite.quartic];ring

/-- Finite translated diagonal compared to the quartic in physical coordinates. -/
theorem NearTime.bench_field (h : NearTime S) :
    Spread 2 (fun n i => Correction.diagonal (long n) (Correction.parameter S n) (anchor n+i)-
      Hermite.quartic (Correction.parameter S n) (point n i)) := by
  refine (h.quartic.add ((finite_field.left (Hermite.slope width)).lower
    (by decide : 2 ≤ 4))).congr ?_
  exact Eventually.of_forall fun _ _ _ => by rw [aligned,Correction.diagonal];ring

/-- The adjustment polynomial may be evaluated at the shifted position. -/
theorem NearTime.adjustment (h : NearTime S) :
    Spread 2 (fun n i => adjust (detune S n) (aligned n i)-adjust (detune S n) (point n i)) := by
  have ht := h.bounded.spread
  have h₁ := aligned_power 5 |>.left fifthTerm
  have h₂ := ((aligned_power 3).mul ht).left thirdTerm
  have h₃ := (aligned_power 2).left secondTerm
  have h₄ := (aligned_error.mul (ht.pow 2)).left linearTerm
  refine (((h₁.add h₂).add h₃).add h₄).congr ?_
  exact Eventually.of_forall fun _ _ _ => by rw [adjust,adjust];ring

/-- Pointwise comparison of the two *finite* potentials: a common reference,
the signed correction, and an error of mesh order. -/
theorem NearTime.field_compare (h : NearTime S) :
    Spread 2 (fun n i => Oscillator.weight n (S n) reserveAt i-
      (Correction.diagonal (long n) (Correction.parameter S n) (anchor n+i)+
        referenceLevel S reserveAt n)-core n*adjust (detune S n) (aligned n i)) := by
  refine (((h.diagonal reserveAt).sub h.bench_field).sub
    ((core_rate.spread.mul h.adjustment).lower (by decide))).congr ?_
  exact Eventually.of_forall fun _ _ _ => by ring

end Correction

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
