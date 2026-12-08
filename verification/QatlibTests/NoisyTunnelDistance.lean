/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.NoisyTunnel22.MainResults.TunnelDistance

import Mathlib.Tactic.Linarith

set_option autoImplicit false
set_option warningAsError true

open Qatlib.Papers.NoisyTunnel22.MainResults

example (b : ℝ) (hl : -1 ≤ b) (hu : b ≤ 1) :
    TrDistance (biasState b hl hu) (biasState (-b) (by linarith) (by linarith)) = |b| :=
  opposite_bias_trace_distance b hl hu

example :
    signedBias 1 1 Real.pi = -Real.exp (-Real.pi) ∧
    TrDistance
      (biasState (signedBias 1 1 Real.pi) bias_at_pi_physical.1 bias_at_pi_physical.2)
      (biasState (-signedBias 1 1 Real.pi) (by linarith [bias_at_pi_physical.2])
        (by linarith [bias_at_pi_physical.1])) = Real.exp (-Real.pi) :=
  ⟨signed_bias_negative_at_pi.1, actual_trace_distance_at_pi⟩

example (a : ℝ → ℝ) (ha0 : a 0 = 0) :
    ¬ ((∀ t, HasDerivAt (signedBias 1 (-Real.sqrt (2 - 1))) (-(2 : ℝ) * a t) t) ∧
      HasDerivAt a (2 * signedBias 1 (-Real.sqrt (2 - 1)) 0 - 2 * a 0) 0) :=
  printed_frequency_fails_reduced_ode a ha0

example (Δ ν : ℝ) (hν : 0 < ν) (hΔ : ν < Δ) :
    let ω := Real.sqrt (Δ ^ 2 - ν ^ 2)
    (∑' n : ℕ, |signedBias ν ω (((n + 1 : ℕ) : ℝ) * Real.pi / ω)|) =
      1 / (Real.exp (Real.pi / Real.sqrt ((Δ / ν) ^ 2 - 1)) - 1) :=
  kubo_peak_sum Δ ν hν hΔ
