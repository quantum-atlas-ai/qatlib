/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.JohnsonWalk16.MainResults.Physical.Normalize
public import Qatlib.Papers.JohnsonWalk16.MainResults.Physical.Expansion
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The two-state compression in the exact sign convention

We study the continuous-time search of [Wong2016].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.JohnsonWalk16.MainResults.Physical

open Qatlib.Foundations.WalkReduction


namespace Basis

open Matrix BasisExact CubicSpectrum
variable {n γ lam : ℝ}

open BasisChange

/-- The coordinate labeled r in the second basis. -/
def restColumn : Fin 4 → ℝ := ![0,1,0,0]

/-- Real compression of the two-term approximation onto r and u. -/
def compressed (n : ℝ) (v : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let H := HprimeLead (gammaC n) n
  let u := liftThree v
  !![restColumn ⬝ᵥ (H *ᵥ restColumn),restColumn ⬝ᵥ (H *ᵥ u);
    u ⬝ᵥ (H *ᵥ restColumn),u ⬝ᵥ (H *ᵥ u)]

/-- The compression uses two orthonormal columns. -/
theorem orthonormal {v : Fin 3 → ℝ} (ho : oriented v) :
    restColumn ⬝ᵥ restColumn = 1 ∧ restColumn ⬝ᵥ liftThree v = 0 ∧
    liftThree v ⬝ᵥ liftThree v = 1 := by
  simpa [restColumn,liftThree,dotProduct,Fin.sum_univ_four,sq] using ho.2

/-- The part from the leading block contributes the actual selected eigenvalue. -/
theorem diagonal_leading {v : Fin 3 → ℝ} (hm : mode n lam v) :
    liftThree v ⬝ᵥ (leadingFour (gammaC n) n *ᵥ liftThree v) = lam := by
  have he : leadingFour (gammaC n) n *ᵥ liftThree v = lam • liftThree v :=
    (native_eigenvector_lift v hm.2.1).apply_eq_smul
  rw [he,dotProduct_smul,(orthonormal hm.2.2).2.2,smul_eq_mul,mul_one]

/-- Exact correction to the diagonal in the u direction. -/
def diagonalTerm (n : ℝ) (v : Fin 3 → ℝ) :=
  gammaC n * v 2 / Real.sqrt n * (3*Real.sqrt 3*v 0 - 26*Real.sqrt 2*v 1)

/-- Computing the correction uses both the d₀ to r'' and r' to r'' terms. -/
theorem diagonal_change (n : ℝ) (v : Fin 3 → ℝ) :
    liftThree v ⬝ᵥ (HprimeLead (gammaC n) n *ᵥ liftThree v) -
      liftThree v ⬝ᵥ (leadingFour (gammaC n) n *ᵥ liftThree v) =
      diagonalTerm n v := by
  simp [HprimeLead,leadingFour,liftThree,dotProduct,mulVec,Fin.sum_univ_four,diagonalTerm]
  ring

/-- The restored off-diagonal term in the compressed two-state problem. -/
def transition (n : ℝ) (v : Fin 3 → ℝ) := -gammaC n * small n * v 0

/-- The matrix displayed on p. 13 with exact, explicit remainders. -/
theorem compression {v : Fin 3 → ℝ} (hm : mode n lam v) :
    compressed n v = !![Er (gammaC n) n,transition n v;
                        transition n v,lam + diagonalTerm n v] := by
  have hb := diagonal_change n v
  rw [diagonal_leading hm] at hb
  ext i j
  fin_cases i <;> fin_cases j
  · simp [compressed,Er,HprimeLead,restColumn,dotProduct,mulVec,Fin.sum_univ_four]
  · simp [compressed,transition,small,HprimeLead,restColumn,liftThree,dotProduct,
      mulVec,Fin.sum_univ_four]
  · simp [compressed,transition,small,HprimeLead,restColumn,liftThree,dotProduct,
      mulVec,Fin.sum_univ_four]
    ring
  · change liftThree v ⬝ᵥ (HprimeLead (gammaC n) n *ᵥ liftThree v) = _
    exact (sub_eq_iff_eq_add.mp hb).trans (add_comm _ _)

end Basis

end Qatlib.Papers.JohnsonWalk16.MainResults.Physical
