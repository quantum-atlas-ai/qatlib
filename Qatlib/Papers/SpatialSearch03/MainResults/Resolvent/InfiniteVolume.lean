/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.BandRange
public import Mathlib.Topology.Separation.Connected
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Normalized continuum first moment and the null zero-frequency point

The reference is [ChildsGoldstone2004], [arXiv:quant-ph/0306054v2](https://arxiv.org/abs/quant-ph/0306054v2).
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.SpatialSearch03.MainResults.Resolvent

open Finset MeasureTheory TopologicalSpace
open ThetaSums
open scoped ComplexConjugate Topology

variable {n d : ℕ}

/-- The continuum first moment I₁,d with normalized angular measure. -/
def continuum (d : ℕ) := ∫ z : Torus d, (band z)⁻¹ ∂angular d

theorem angular_no_atoms (d : ℕ) [NeZero d] : NullSingletonClass (angular d) := by
  have : Nontrivial Circle := by
    refine ⟨1,-1,fun h => ?_⟩
    have he := congrArg (fun z : Circle => (z : ℂ)) h
    norm_num at he
  infer_instance

theorem band_ae_pos (d : ℕ) [NeZero d] : ∀ᵐ z ∂angular d, 0 < band z := by
  have := angular_no_atoms d
  filter_upwards [show ∀ᵐ z ∂angular d, z ≠ 1 from
    ae_iff.mpr (by simp)] with z hz
  exact lt_of_le_of_ne (band_range z).1 (Ne.symm (mt (band_zero z).mp hz))

theorem continuous_band (d : ℕ) : Continuous (band (d := d)) := by
  simpa only [Function.comp_def,Complex.ofReal_re] using
    Complex.continuous_re.comp (limited_band d).continuous

theorem scaled_of_pos [NeZero d] {z : Torus d} (h : 0 < band z) : 0 < scaled z :=
  div_pos h (mul_pos (by norm_num) (Nat.cast_pos.mpr (NeZero.pos d)))

theorem band_scaled [NeZero d] (z : Torus d) : band z = 4 * d * scaled z := by
  have hd : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  rw [scaled,mul_div_cancel₀ _ (by positivity)]

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
