/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ShorFactoring97.OrderRecovery.SourceSampling

@[expose] public section


/-!
# Source-sign and off-grid Shor sampling regressions

These tests pin the positive phase on a singleton oracle fibre, the actual
paper clock N=7, q=64 with order three not dividing the clock, the joint law
and its clock marginal. All counts are explicitly macro counts.
-/

set_option autoImplicit false

namespace QatlibTests.ShorSourceSamplingRegression

open Qatlib.Papers.ShorFactoring97.OrderRecovery
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit

/-- The base two unit used for the source's nondividing clock example. -/
def baseSeven : (ZMod 7)ˣ := ZMod.unitOfCoprime 2 (by decide)

/-- A smaller example whose one-element fibre exposes the Fourier sign. -/
def baseThree : (ZMod 3)ˣ := ZMod.unitOfCoprime 2 (by decide)

/-- The chosen base has order three, as checked by its powers in the kernel. -/
theorem base_order : orderOf baseSeven = 3 := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  apply orderOf_eq_prime_iff.mpr
  constructor
  · apply Units.ext
    decide +kernel
  · intro h
    have hval := congrArg (fun u : (ZMod 7)ˣ => (u : ZMod 7)) h
    norm_num [baseSeven, ZMod.coe_unitOfCoprime] at hval
    exact (by decide : (2 : ZMod 7) ≠ 1) hval

example : 7 ^ 2 ≤ 64 ∧ 64 < 2 * 7 ^ 2 ∧ ¬orderOf baseSeven ∣ 64 := by
  rw [base_order]
  decide

example : IsUnitaryCircuit (sourceCirc 7 64) := source_unitary 7 64 (by decide)

example : QueryCount (sourceCirc 7 64) = 1 ∧ GateCount (sourceCirc 7 64) = 2 :=
  source_counts 7 64

example : Normalized (sourceState 7 64 baseSeven (by decide)) :=
  source_norm 7 64 baseSeven (by decide)

example : sourceState 3 3 baseThree (by decide) (1, 2) =
    (3 : ℂ)⁻¹ * primRoot 3 := by
  rw [source_amp]
  norm_num [sourcePower, baseThree, ZMod.coe_unitOfCoprime, Finset.sum_filter,
    Fin.sum_univ_succ]
  norm_num [show (1 : ZMod 3) ≠ 2 by decide, show (4 : ZMod 3) ≠ 2 by decide]

example (c : Fin 64) (z : ZMod 7) :
    sourceLaw 7 64 baseSeven (by decide) (c, z) = ENNReal.ofReal
      (‖(64 : ℂ)⁻¹ * ∑ a ∈ Finset.univ.filter
          (fun a => sourcePower 7 64 baseSeven a = z),
        primRoot 64 ^ ((c.val : ℤ) * (a.val : ℤ))‖ ^ 2) :=
  source_joint 7 64 baseSeven (by decide) c z

example (c : Fin 64) : (sourceLaw 7 64 baseSeven (by decide)).map Prod.fst c =
    ∑ z : ZMod 7, sourceLaw 7 64 baseSeven (by decide) (c, z) :=
  source_marginal 7 64 baseSeven (by decide) c

end QatlibTests.ShorSourceSamplingRegression
