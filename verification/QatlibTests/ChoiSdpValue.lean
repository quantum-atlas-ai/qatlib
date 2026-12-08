/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Qatlib.Papers.BddNormSDP12.MainResults.ChoiValueBounds
import Mathlib.Tactic.NormNum

/-! An independent consumer of the Choi approximation for an explicit binary
precision, as used in [Watrous2013], Section 4. -/

@[expose] public section

namespace QatlibTests.ChoiSdpValue

open Qatlib.Concepts.SdpDuality.StrongDuality
open Qatlib.Concepts.SchattenDiamond.DiamondNorm
open Qatlib.Foundations.PureStateMath
open Qatlib.Papers.BddNormSDP12.MainResults

set_option autoImplicit false
set_option warningAsError true

/-- At a requested binary precision, reading the retained rational point's
score gives the finite diamond norm up to the specified dyadic error. -/
theorem value_at_binary_precision {D E : ℕ} (hD : 0 < D)
    (T : Operator D →ₗ[ℂ] Operator E)
    (J : Matrix (Fin E × Fin D) (Fin E × Fin D) GaussianRational)
    (hJ : gaussianRationalMatrix J = MatrixMap.choi_matrix T) (p : ℕ) :
    ∃ α : ℝ, IsGLB (diamondProgram T).dualValues α ∧
      finiteDiamondNorm T = ENNReal.ofReal α ∧
      α ≤ (choiUpperValue J (1 / (2 : ℚ) ^ p) : ℝ) ∧
      (choiUpperValue J (1 / (2 : ℚ) ^ p) : ℝ) ≤ α + (1 / (2 : ℝ) ^ p) := by
  have hpos : 0 < (1 : ℚ) / (2 : ℚ) ^ p :=
    div_pos zero_lt_one (pow_pos (by decide) p)
  obtain ⟨α, hn, _, hd, hlo, hhi⟩ :=
    (choi_value_and_separation_bound hD T J hJ (1 / (2 : ℚ) ^ p) hpos).1
  push_cast at hhi
  exact ⟨α, hd, hn, hlo, hhi⟩

end QatlibTests.ChoiSdpValue
