/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.FixedPntSrch05.MainResults.Physical.HistoryDensity
public import Qatlib.Papers.FixedPntSrch05.MainResults.Physical.JointTarget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Density of the reported data and the exact target-state limit

An alternate algorithm for directed quantum search, arXiv:quant-ph/0505007v1.
See also A new algorithm for fixed point quantum search, v3.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.FixedPntSrch05.MainResults.Physical

open Qatlib.Papers.FixedPntSrch05.MainResults
open Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Papers.FixedPntSrch05.MainResults.Physical.Directed
variable {I J : Type} {q j n k : ℕ} {ε r f d : ℝ}
open Qatlib.Foundations.PureStateMath.Reflection
variable [Fintype I] [DecidableEq I] {M : I → Bool} {ψ : QState I}

namespace Ensemble

open PolymorphicPartialTrace Filter Topology

/-- The actual data state after removing the outcome record and the first ancilla. -/
def reported (M : I → Bool) (ψ : QState I) (q : ℕ) :=
  partialTraceLeft (density (select M) (joint (coin (1/2)) ψ) q)

/-- Data conditional on a surviving positive-length history. -/
def residual (M : I → Bool) (ψ : QState I) :=
  partialTraceLeft (outerProduct (post (select M) (joint (coin (1/2)) ψ)))

omit [DecidableEq I] [Fintype I] in
/-- A fixed active ancilla does not affect the data density. -/
theorem remove_active (v : QState I) :
    partialTraceLeft (outerProduct (joint (Ket true) v)) = outerProduct v := by
  ext i j
  simp [outerProduct,joint,Ket]

/-- Exact identity of the data state in either implementation. -/
theorem readout (M : I → Bool) (ψ : QState I) (q : ℕ) :
    let φ := joint (coin (1/2)) ψ
    let v := Deferred.circuit (Deferred.flags q) (select M) φ q *ᵥ
      Deferred.pack (Deferred.flags q).start φ
    partialTraceLeft (partialTraceLeft (outerProduct v)) = reported M ψ q := by
  dsimp only
  rw [traced]
  rfl

/-- The returned state at every positive budget has a two-term mixture
with known weights. This is stronger than a scalar error estimate. -/
theorem resolved (h : Normalized ψ) (hp : 0 < mass M true ψ) (q : ℕ) :
    let s := (1 + mass M false ψ)/2 * (mass M false ψ ^ 2)^q
    reported M ψ (q+1) =
      ((1-s:ℝ) : ℂ) • outerProduct (direction M true ψ) + (s:ℂ) • residual M ψ := by
  have h₁ : 0 < mass (select M) true (joint (coin (1/2)) ψ) := by
    rw [fraction,half_coin.2]
    positivity
  dsimp only
  rw [reported,mixture (normalized half_coin.1 h) h₁ (reject_pos M h),
    partialTraceLeft_add,partialTraceLeft_smul,partialTraceLeft_smul,joint_hit,
    remove_active,verified M h,no_exit M h]
  rfl

/-- For any nonzero initial marked weight the entire reported density,
including its off-diagonal entries, tends to the normalized target projector. -/
theorem converges (h : Normalized ψ) (hp : 0 < mass M true ψ) :
    Tendsto (reported M ψ) atTop (𝓝 (outerProduct (direction M true ψ))) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  simp only [resolved h hp]
  have hu : mass M false ψ < 1 := by rw [missed M h]; linarith
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg _)
    (pow_lt_one₀ (mass_nonneg M false ψ) hu (by decide : 2 ≠ 0))
  have hs := ht.const_mul ((1+mass M false ψ)/2)
  rw [mul_zero] at hs
  have hd := ((hs.const_sub 1).ofReal.smul_const (outerProduct (direction M true ψ))).add
    (hs.ofReal.smul_const (residual M ψ))
  rw [sub_zero,Complex.ofReal_one,one_smul,Complex.ofReal_zero,zero_smul,add_zero] at hd
  exact hd

end Ensemble

end Qatlib.Papers.FixedPntSrch05.MainResults.Physical
