/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.Cosine
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.MeasureTheory.Group.Circle
public import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Normalized torus measure and exact grid averages

The reference is [ChildsGoldstone2004], [arXiv:quant-ph/0306054v2](https://arxiv.org/abs/quant-ph/0306054v2).
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.SpatialSearch03.MainResults.Resolvent

open Finset MeasureTheory TopologicalSpace
open ThetaSums
open scoped ComplexConjugate Topology

variable {n d : ℕ}

/-- Position on the Brillouin torus, in unit-circle coordinates. -/
abbrev Torus (d : ℕ) := Fin d → Circle

/-- Normalized Haar measure, i.e. a uniform angle modulo 2π in each direction. -/
def angular (d : ℕ) : Measure (Torus d) :=
  Measure.haarMeasure (⟨⟨Set.univ,isCompact_univ⟩,by simp⟩ : PositiveCompacts (Torus d))

instance angularHaar (d : ℕ) : (angular d).IsHaarMeasure := by
  unfold angular
  infer_instance

instance angularProbability (d : ℕ) : IsProbabilityMeasure (angular d) :=
  ⟨Measure.haarMeasure_self⟩

/-- Momentum coordinate at the lattice frequency m. -/
def point [NeZero n] (m : V n d) : Torus d := fun j => ZMod.toCircle (m j)

theorem point_add [NeZero n] (m l : V n d) : point (m+l) = point m * point l := by
  funext j
  exact AddChar.map_add_eq_mul _ _ _

theorem point_re [NeZero n] (m : V n d) (j : Fin d) :
    ((point m j : Circle) : ℂ).re = Real.cos (ThetaSums.waveVector n m j) := by
  rw [← step_re,wave_step,ZMod.stdAddChar_apply]
  rfl

def grid (n : ℕ) [NeZero n] (f : Torus d → ℂ) :=
  ((n : ℂ)^d)⁻¹ * ∑ m : V n d, f (point m)

/-- Physical dispersion on the continuous torus. -/
def band (z : Torus d) : ℝ := 2 * ∑ j, (1 - (z j : ℂ).re)

theorem band_point [NeZero n] (m : V n d) :
    band (point m) = ThetaSums.dispersion (ThetaSums.waveVector n m) := by
  simp only [band,point_re,ThetaSums.dispersion]

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
