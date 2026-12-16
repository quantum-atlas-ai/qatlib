/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Foundations.Math.Algebra.FormalLie.BchSeries.HomogeneousBch
public import Qatlib.Concepts.Dynamics.Products.TrotterFormula.MatrixLog.BCHWordLie

/-!
# The homogeneous Lie expansion of the formal BCH logarithm

For the formal expansion in Appendix A.6 of Jordan, Lee, and Preskill's
*Quantum Algorithms for Quantum Field Theories*, the rational free-word formula
is evaluated in the coefficient algebra. Each degree uses a finite linear
combination of nested commutators of that length. The theorem concerns the
central-parameter completion and assumes no analytic convergence of operators.

[Source, Appendix A.6](https://arxiv.org/abs/1111.3633v2)
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace Qatlib.Papers.QFieldTheory11.Simulation

open Qatlib.Papers.CommutLCHS26.MainResults
open Qatlib.Foundations.FormalLie.BchSeries
open scoped BigOperators MonoidAlgebra

variable {A : Type} [Ring A] [Algebra ℚ A]

/-- The universal degree coefficient in the free rational associative algebra on the alphabet. -/
def universalCoefficient {ι : Type} (xs : List (ℚ × ι)) (n : ℕ) : BCHDynkin.WordAlg ι :=
  BCHWordLog.logCoefficient (BCHWordLie.letterWord xs) n

/-- Every word in the support of a universal degree coefficient has length exactly that degree. -/
theorem universal_coefficient_length {ι : Type} (xs : List (ℚ × ι)) (n : ℕ)
    (w : FreeMonoid ι) (hw : w ∈ (universalCoefficient xs n).support) : w.toList.length = n :=
  BCHWordLie.letterWord_log_support_length xs n w hw

/-- Each positive-degree ordered-product logarithm coefficient is a sum of right-nested
commutators. The rational weights depend on the alphabet word and degree and work for every
evaluation of the generators. -/
theorem coeff_wordBch_eq_bracket_sum {ι : Type} (xs : List (ℚ × ι)) (X : ι → A)
    (n : ℕ) (hn : 0 < n) :
    PowerSeries.coeff n (wordBch (xs.map fun p => p.1 • X p.2)) =
      ∑ w ∈ (universalCoefficient xs n).support,
        ((universalCoefficient xs n).coeff w / (n : ℚ)) •
          BCHDynkin.rightBracket (w.toList.map X) := by
  let ys := xs.map fun p => p.1 • X p.2
  have hm : PowerSeries.map (BCHDynkin.evaluateWords X).toRingHom (BCHWordLie.letterWord xs) =
      BCHWordLie.wordSeries ys := by
    rw [BCHWordLie.letterWord, BCHWordLie.wordSeries_map]
    simp only [ys, List.map_map, Function.comp_def, map_smul, BCHDynkin.evaluateWords_letter]
  have hw : (ys.map generatorExp).prod = BCHWordLie.wordSeries ys := by
    have hg : (generatorExp : A → PowerSeries A) = BCHWordLie.generatorSeries := by
      funext a
      apply PowerSeries.ext
      intro k
      rw [coeff_generatorExp]
      simp only [BCHWordLie.generatorSeries, PowerSeries.coeff_mk]
    rw [hg, BCHWordLie.wordSeries]
  change PowerSeries.coeff n (wordBch ys) = _
  rw [wordBch, hw, coeff_formalLog, ← BCHWordLog.logCoefficient_finite, ← hm,
    BCHWordLog.logCoefficient_map]
  conv_lhs => rw [BCHWordLie.letterWord_log_eq_bracket_sum xs n hn]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro w _
  rw [map_smul, BCHDynkin.evaluateWords_rightBracket, universalCoefficient]

/-- The degree `n` term of binary BCH has the universal commutator formula on two letters. -/
theorem coeff_bch_eq_bracket_sum (X Y : A) (n : ℕ) (hn : 0 < n) :
    PowerSeries.coeff n (bch X Y) =
      ∑ w ∈ (universalCoefficient [(1, false), (1, true)] n).support,
        ((universalCoefficient [(1, false), (1, true)] n).coeff w / (n : ℚ)) •
          BCHDynkin.rightBracket (w.toList.map fun i => if i then Y else X) := by
  simpa [bch] using coeff_wordBch_eq_bracket_sum [(1, false), (1, true)]
    (fun i => if i then Y else X) n hn

end Qatlib.Papers.QFieldTheory11.Simulation
