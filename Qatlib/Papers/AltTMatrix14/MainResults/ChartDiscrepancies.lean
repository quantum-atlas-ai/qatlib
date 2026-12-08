/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Init.Data.Rat.Basic

@[expose] public section

/-!
# Fixed counterexamples for Forms C and D

[Bhandari2014AltTMatrix], Eqs. (9)–(12), (23). On the slice where the imaginary
coordinate is zero, rational arithmetic suffices to evaluate the printed matrices
and their normalized Gram products at the displayed witnesses.
-/

set_option autoImplicit false
set_option warningAsError true

namespace Qatlib.Papers.AltTMatrix14.MainResults

/-- Row-major coordinates of a rational two-by-two matrix. -/
structure ChartMatrix where
  a : Rat
  b : Rat
  c : Rat
  d : Rat
  deriving DecidableEq

/-- The matrix product of the transpose and the matrix on the real slice. -/
def chartGram (t : ChartMatrix) : ChartMatrix :=
  ⟨t.a * t.a + t.c * t.c, t.a * t.b + t.c * t.d,
    t.b * t.a + t.d * t.c, t.b * t.b + t.d * t.d⟩

/-- The trace used to normalize a Gram numerator. -/
def chartTrace (m : ChartMatrix) : Rat := m.a + m.d

/-- Divide each coordinate by the trace of the given numerator. -/
def chartNorm (m : ChartMatrix) : ChartMatrix :=
  let trace := chartTrace m
  ⟨m.a / trace, m.b / trace, m.c / trace, m.d / trace⟩

/-- Equation (9) with its imaginary coordinate set to zero. -/
def chartC (t₁ t₂ t₃ : Rat) : ChartMatrix := ⟨0, t₂, t₃, t₁⟩

/-- The numerator printed in Equation (10) on the real slice. -/
def printedC (t₁ t₂ t₃ : Rat) : ChartMatrix :=
  ⟨t₃ * t₃, t₂ * t₃, t₂ * t₃, t₁ * t₁ + t₂ * t₂⟩

/-- Equation (11) with its imaginary coordinate set to zero. -/
def chartD (t₁ t₂ t₃ : Rat) : ChartMatrix := ⟨t₁, t₃, t₂, 0⟩

/-- The numerator printed in Equation (12) on the real slice. -/
def printedD (t₁ t₂ t₃ : Rat) : ChartMatrix :=
  ⟨t₁ * t₁ + t₂ * t₂, t₂ * t₃, t₂ * t₃, t₃ * t₃⟩

/-- At the fixed Form C witness, the two normalized matrices disagree with trace denominators two. -/
theorem chartC_witness :
    chartNorm (chartGram (chartC 1 0 1)) ≠ chartNorm (printedC 1 0 1) ∧
    chartTrace (chartGram (chartC 1 0 1)) = 2 ∧ chartTrace (printedC 1 0 1) = 2 := by
  decide +kernel

/-- At the fixed Form D witness, the two normalized matrices disagree with trace denominators two. -/
theorem chartD_witness :
    chartNorm (chartGram (chartD 1 0 1)) ≠ chartNorm (printedD 1 0 1) ∧
    chartTrace (chartGram (chartD 1 0 1)) = 2 ∧ chartTrace (printedD 1 0 1) = 2 := by
  decide +kernel

/-- At the Form D pole with nonzero first coordinate, Equation (11) gives the opposite diagonal
from Equation (23). -/
theorem chartD_pole :
    chartTrace (chartGram (chartD 1 0 0)) = 1 ∧
    chartNorm (chartGram (chartD 1 0 0)) = ⟨1, 0, 0, 0⟩ ∧
    chartNorm (chartGram (chartD 1 0 0)) ≠ ⟨0, 0, 0, 1⟩ := by
  decide +kernel

end Qatlib.Papers.AltTMatrix14.MainResults
