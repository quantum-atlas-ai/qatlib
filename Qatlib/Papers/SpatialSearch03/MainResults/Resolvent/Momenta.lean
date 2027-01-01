/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.Resonance
public import Qatlib.Papers.SpatialSearch03.MainResults.SpectralAnalysis.CriticalScaling
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Finite-volume scales and a two-sided resonance window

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


variable {γ B L T x : ℝ}

/-- All nonzero modes; the initial state is treated exactly as a separate pole. -/
def rest (n d : ℕ) [NeZero n] : Finset (V n d) := univ.erase 0

theorem rest_pos {m : V n d} (hm : m ∈ rest n d) : 0 < energy m :=
  energy_pos (mem_erase.mp hm).1

theorem volume_pos (n d : ℕ) [NeZero n] : 0 < (n : ℝ)^d :=
  pow_pos (Nat.cast_pos.mpr (NeZero.pos n)) d

theorem mean_sum (n d : ℕ) [NeZero n] :
    ∑ m ∈ rest n d, (energy m)⁻¹ = (n : ℝ)^d * latSum1 n d := by
  rw [latSum1,mul_inv_cancel_left₀ (volume_pos n d).ne']
  rfl

/-- The unnormalized square-root second moment, on the time scale of the walk. -/
def width (n d : ℕ) [NeZero n] := Real.sqrt ((n : ℝ)^d * latSum2 n d)

theorem width_pos (hn : 1 < n) (hd : 0 < d) : 0 < width n d :=
  Real.sqrt_pos.mpr (mul_pos (volume_pos n d) (latSum2_pos hn hd))

theorem width_sq (n d : ℕ) [NeZero n] :
    width n d ^ 2 = ∑ m ∈ rest n d, (energy m)⁻¹ ^ 2 := by
  rw [width,latSum2,mul_inv_cancel_left₀ (volume_pos n d).ne',
    Real.sq_sqrt (sum_nonneg (fun _ _ => sq_nonneg _))]
  rfl

/-- Window of half-width B times the walk scale divided by the volume. -/
structure Tuned (n d : ℕ) [NeZero n] (γ B : ℝ) : Prop where
  positive : 0 < γ
  window : 0 ≤ B
  scale : 0 < width n d
  detuning : |(n : ℝ)^d * (γ - latSum1 n d)| ≤ B * width n d
  separated : ∀ m ∈ rest n d, 4 * (B+1) ≤ energy m * width n d

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
