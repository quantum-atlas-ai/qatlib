/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Oscillator.Attainment
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Scalar variational bounds on finite meshes of the real line
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Oscillator

open Real

open Critical Bifurcation BushGap Finset Filter
open scoped Topology

variable {n i j k m p : ℕ} {s a b h u v x y z α β d r e ε δ : ℝ}
open Coherent Tunneling Matrix
variable {f g c : ℕ → ℝ} {F G : ℕ → ℝ × ℝ} {A B : ℝ × ℝ}
variable {q : Bool} {B₀ E L μ T K R : ℝ}

/-- A finite mesh with both endpoints included. -/
structure Grid where
  /-- Number of intervals. -/
  last : ℕ
  /-- Left endpoint. -/
  start : ℝ
  /-- Common interval length. -/
  step : ℝ
  /-- Intervals have positive length. -/
  positive : 0 < step

/-- Scalar grid coordinates, extended by the same spacing beyond the last point. -/
def Grid.atIndex (D : Grid) (i : ℕ) := D.start+i*D.step

/-- Zero boundary values for the compactly supported linear interpolant. -/
def Dirichlet (m : ℕ) (f : ℕ → ℝ) : Prop := f 0 = 0 ∧ f m = 0

/-- Nodal sum of squares, without the common interval-length multiplier. -/
def mass₁ (m : ℕ) (f : ℕ → ℝ) := ∑ i ∈ range (m+1), f i^2

/-- Squared first differences, before dividing by the mesh. -/
def jumps (m : ℕ) (f : ℕ → ℝ) := ∑ i ∈ range m, (f (i+1)-f i)^2

/-- Diagonal energy with a given sequence of coefficients. -/
def weighted (m : ℕ) (c f : ℕ → ℝ) := ∑ i ∈ range (m+1), c i*f i^2

/-- A conservative lower bound for the mass of the interpolant in nodal units. -/
def capacity (m : ℕ) (f : ℕ → ℝ) := mass₁ m f-jumps m f

/-- The nodal weights dominate the shifted potential throughout each adjacent cell. -/
def Grid.Covers (D : Grid) (α β : ℝ) (c : ℕ → ℝ) : Prop :=
  ∀ i, i ≤ D.last → 1 ≤ c i ∧
    ∀ y, |y-D.atIndex i| ≤ D.step → potential α y+β ≤ c i

/-- Upper energy of a linear interpolant in nodal units. -/
def Grid.cost (D : Grid) (c f : ℕ → ℝ) :=
  weighted D.last c f+kineticRate/D.step^2*jumps D.last f

/-- The two scalar columns bound the Rayleigh quotient for every selected mode. -/
def Grid.Tests (D : Grid) (q : Bool) (c f g : ℕ → ℝ) (μ L : ℝ) : Prop :=
  ∀ a b, Mode q a b → μ ≤ capacity D.last (a • f+b • g) ∧ D.cost c (a • f+b • g) ≤ L*μ

/-- Admissible upper levels from compactly supported piecewise linear test functions.
Only evaluations of the explicit limiting quartic and finite sums enter this set. -/
def candidates (q : Bool) (α β : ℝ) : Set ℝ :=
  {L | ∃ (D : Grid) (c f g : ℕ → ℝ) (μ : ℝ), D.Covers α β c ∧
    Dirichlet D.last f ∧ Dirichlet D.last g ∧ 0 < μ ∧ D.Tests q c f g μ L}

/-- First and second variational levels of the shifted scalar oscillator. -/
def scalar (q : Bool) (α β : ℝ) := sInf (candidates q α β)

/-- Scalar splitting at each fixed detuning, with the same shift on both levels. -/
def splitting (α : ℝ) := scalar true α (shiftBy α)-scalar false α (shiftBy α)

/-- A nodal trial with zero endpoints stays admissible under linear combinations. -/
theorem Dirichlet.combo (hf : Dirichlet m f) (hg : Dirichlet m g) (a b : ℝ) :
    Dirichlet m (a • f+b • g) := by
  simp [Dirichlet,hf.1,hf.2,hg.1,hg.2]

/-- Nodal masses are nonnegative. -/
theorem mass₁_nonneg (m : ℕ) (f : ℕ → ℝ) : 0 ≤ mass₁ m f :=
  sum_nonneg fun _ _ => sq_nonneg _

/-- Nodal kinetic energies are nonnegative. -/
theorem jumps_nonneg (m : ℕ) (f : ℕ → ℝ) : 0 ≤ jumps m f :=
  sum_nonneg fun _ _ => sq_nonneg _

end Qatlib.Papers.AdiabVsAnn02.MainResults.Oscillator
