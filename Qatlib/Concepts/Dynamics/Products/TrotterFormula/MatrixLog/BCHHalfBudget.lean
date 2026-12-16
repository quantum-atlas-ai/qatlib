/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Dynamics.Products.TrotterFormula.MatrixLog.BCHFormal
public import Qatlib.Concepts.Dynamics.Products.TrotterFormula.RecursiveSuzuki.Basic

@[expose] public section

/-!
# Logarithm coefficients of the symmetric half step

The linear coefficient is the sum of the generators. The even coefficients
vanish. For skew-Hermitian inputs every coefficient is skew-Hermitian.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.CommutLCHS26.MainResults.BCHHalfBudget
open Matrix
open scoped BigOperators Classical Matrix.Norms.L2Operator
open Qatlib.Concepts.TrotterFormula.RecursiveSuzuki

variable {I : Type} [Fintype I] [DecidableEq I]

/-- The first logarithm coefficient of the symmetric half step equals the sum of the original
matrices. -/
theorem frozen_half_log_one (xs : List (Matrix I I ℂ)) :
    BCHFormal.logCoefficient
      (SubdivisionPolynomial.wordSeries (recursiveSuzukiGenerators xs 0)) 1 = xs.sum := by
  rw [BCHFormal.logCoefficient_one, SubdivisionPolynomial.wordSeries, PowerSeries.coeff_mk]
  simpa only [Nat.factorial_one, Nat.cast_one, inv_one, pow_one, one_smul] using!
    recursive_suzuki_all_even_order_coefficients I xs 0 1 (by decide)

/-- All even logarithm coefficients of the symmetric half step vanish. -/
theorem frozen_half_log_even (xs : List (Matrix I I ℂ)) (n : ℕ) (hn : Even n) :
    BCHFormal.logCoefficient
      (SubdivisionPolynomial.wordSeries (recursiveSuzukiGenerators xs 0)) n = 0 :=
  BCHFormal.symmetric_logCoefficient_even _ (recursiveSuzukiGenerators_reverse xs 0) n hn

/-- The logarithm coefficients of the symmetric half step are skew Hermitian when the input
matrices are skew Hermitian. -/
theorem frozen_half_log_skew (xs : List (Matrix I I ℂ))
    (hxs : ∀ A ∈ xs, Aᴴ = -A) (n : ℕ) :
    (BCHFormal.logCoefficient
      (SubdivisionPolynomial.wordSeries (recursiveSuzukiGenerators xs 0)) n)ᴴ =
        -BCHFormal.logCoefficient
          (SubdivisionPolynomial.wordSeries (recursiveSuzukiGenerators xs 0)) n :=
  BCHFormal.symmetric_logCoefficient_skew _ (recursiveSuzukiGenerators_reverse xs 0)
    (recursiveSuzukiGenerators_antiHermitian xs 0 hxs) n

/-- For Hermitian input matrices, all logarithm coefficients of the symmetric half step formed
after multiplication by `-Complex.I` are skew Hermitian. -/
theorem unitary_half_log_skew (xs : List (Matrix I I ℂ))
    (hxs : ∀ A ∈ xs, Aᴴ = A) (n : ℕ) :
    (BCHFormal.logCoefficient (SubdivisionPolynomial.wordSeries
      (recursiveSuzukiGenerators (xs.map (fun A => (-Complex.I) • A)) 0)) n)ᴴ =
        -BCHFormal.logCoefficient (SubdivisionPolynomial.wordSeries
          (recursiveSuzukiGenerators (xs.map (fun A => (-Complex.I) • A)) 0)) n := by
  apply frozen_half_log_skew
  intro A hA
  obtain ⟨H, hH, rfl⟩ := List.mem_map.mp hA
  simp [Matrix.conjTranspose_smul, hxs H hH]

end Qatlib.Papers.CommutLCHS26.MainResults.BCHHalfBudget
