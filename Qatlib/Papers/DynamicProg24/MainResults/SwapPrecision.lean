/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Dynamics.StateDynamics.CopyEvolution.Discriminate.CopyExponentialPrecision

@[expose] public section

/-!
# Accuracy of a fresh-copy swap memory call

[DynamicProg24], Eq. (S84) and the following paragraph implement a memory
reflection of angle `t` by `m` copies and partial swaps of angle `t/m`.
The bound keeps the spectator register unchanged in the ideal evolution
and covers inputs entangled with that register.
-/

set_option autoImplicit false

open Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.CopyEvolution.Discriminate
open Qatlib.Concepts.FreshCopyExec.QpeConsumers
open scoped ComplexOrder

namespace Qatlib.Papers.DynamicProg24.MainResults

/-- The fresh-copy equal-angle implementation in Eq. (S84) has trace-norm
error at most `8*t²/m` on density inputs, even with an arbitrary finite spectator. -/
theorem swap_word_error {d r : ℕ} (ρ : Operator d) (hρ : IsDensityOperator ρ)
    (t : ℝ) (m : ℕ) (hm : 0 < m)
    (X : Matrix (Fin d × Fin r) (Fin d × Fin r) ℂ)
    (hX : X.PosSemidef) (htrace : X.trace = 1) :
    Matrix.traceNorm (freshCopyReferenceRun ρ (List.replicate m (t / (m : ℝ))) r X -
        TensorGate (HamiltonianEvolution ρ t) (1 : Operator r) * X *
          (TensorGate (HamiltonianEvolution ρ t) (1 : Operator r))ᴴ)
      ≤ 8 * t ^ 2 / (m : ℝ) := by
  have hbound := copy_fresh_actual_global_exponential_error d r ρ t m X hρ hX hm
  rw [psd_traceNorm_eq_trace X hX, htrace, Complex.one_re, mul_one] at hbound
  exact hbound

end Qatlib.Papers.DynamicProg24.MainResults
