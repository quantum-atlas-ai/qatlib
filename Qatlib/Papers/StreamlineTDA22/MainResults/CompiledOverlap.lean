/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.StreamlineTDA22.MainResults.OverlapFilter
public import Qatlib.Concepts.Linear.Transforms.QsvtCore.QsVtMain.LengthQSVT
public import Qatlib.Concepts.Linear.Transforms.QsvtCore.QsVtStability.SquareRootQSVTRobustness
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Compiled singular-value filter and its overlap error

For [StreamlineTDA22], Section 5.4, the even endpoint polynomial can be
compiled into a real QSVT word for the overlap matrix. The measured block
is compared to the exact singular-value-one projector and the error from
an approximate encoded overlap is charged separately.
-/

set_option autoImplicit false

open Matrix Polynomial
open Qatlib
open Qatlib.Concepts.BlockEncoding
open Qatlib.Concepts.BlockEncoding.Encoding
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.QsvtCore.QsVtMain
open Qatlib.Concepts.QsvtCore.QsVtStability
open Qatlib.Concepts.RandCompile.ChannelBudget
open Qatlib.Concepts.WalkSearch.Spectral
open scoped Matrix.Norms.L2Operator

namespace Qatlib.Papers.StreamlineTDA22.MainResults

variable {I O : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]

/-- The orthogonal projector onto the right singular space at one. -/
noncomputable def overlapSpaceProj (A : Matrix O I ℂ) : Matrix I I ℂ :=
  rightSingularTransform A (fun x => if x = 1 then 1 else 0)

omit [DecidableEq O] in
/-- The polynomial transform approximates the exact projection in operator
norm when all other singular values are outside the endpoint gap. -/
theorem overlap_filter_error (A : Matrix O I ℂ) {g ε : ℝ}
    (hg₀ : 0 < g) (hg₁ : g < 1) (hε₀ : 0 < ε) (hε₁ : ε < 1)
    (hgap : ∀ i : Fin (Fintype.card I), matrixSingularValues A i = 1 ∨
      matrixSingularValues A i ≤ 1 - g) :
    ‖rightSingularTransform A (fun x => ((overlapPoly g ε).eval x : ℝ)) - overlapSpaceProj A‖ ≤ ε := by
  obtain ⟨hone, _, hsmall, _⟩ := overlap_gap_filter hg₀ hg₁ hε₀ hε₁
  apply rightSingularTransform_error_le A _ _ hε₀.le
  intro i
  rcases hgap i with hi | hi
  · simp [hi, hone, hε₀.le]
  · have hne : matrixSingularValues A i ≠ 1 := by intro h; rw [h] at hi; linarith
    simp only [hne, ite_false, sub_zero, Complex.norm_real, Real.norm_eq_abs]
    exact hsmall _ (by rwa [abs_of_nonneg (matrixSingularValues_nonneg A i)])

/-- QSVT produces a concrete word for the supplied approximate overlap and
its clean corner is within the stated error of the ideal overlap projector.
The degree budget is explicit and the ledger counts primitive invocations
at the projected-unitary interface. -/
theorem compiled_overlap {H : Type} [Fintype H] [DecidableEq H]
    (A B : Matrix O I ℂ) (U : Matrix H H ℂ) (L : Matrix H O ℂ) (R : Matrix H I ℂ)
    (hB : ProjectedUnitaryEncoding B U L R) (hA₀ : ‖A‖ ≤ 1) (hB₀ : ‖B‖ ≤ 1)
    {g ε : ℝ} (hg₀ : 0 < g) (hg₁ : g < 1) (hε₀ : 0 < ε) (hε₁ : ε < 1)
    (hgap : ∀ i : Fin (Fintype.card I), matrixSingularValues A i = 1 ∨
      matrixSingularValues A i ≤ 1 - g) :
    let d := 2 * overlapOrder g ε
    ∃ Φ : List ℝ, Φ.length = d ∧
      (d : ℝ) ≤ 2 * (Real.log (2 / ε) / Real.sqrt g + 1) ∧
      ‖compress (sourceAverageClean R)
          (sourceRealWord U (rangeProjector R) (rangeProjector L) Φ) (sourceAverageClean R) -
        overlapSpaceProj A‖ ≤ ε + 4 * (d : ℝ) * Real.sqrt ‖B - A‖ ∧
      cppCounts (cppCompile (sourceRealFamily Φ)) = (d, d, d, d) := by
  let n := overlapOrder g ε
  let d := 2 * n
  let p := overlapPoly g ε
  have hlog₀ : 0 < Real.log (2 / ε) := Real.log_pos
    ((one_lt_div hε₀).mpr (hε₁.trans (by norm_num)))
  have hn : 0 < n := Nat.ceil_pos.mpr (div_pos hlog₀ (Real.sqrt_pos.mpr hg₀))
  have hd : 0 < d := by dsimp [d]; omega
  have heven : d % 2 = 0 := by dsimp [d]; omega
  have hneg : (-1 : ℝ) ^ d = 1 := by
    simp [d, pow_mul]
  have hnT : 0 < (1 - g)⁻¹ := inv_pos.mpr (sub_pos.mpr hg₁)
  obtain ⟨hp1, hpInt, _, _⟩ := overlap_gap_filter hg₀ hg₁ hε₀ hε₁
  let c := (1 - g)⁻¹
  let T := Chebyshev.T ℝ (2 * (n : ℤ))
  have ht : T.eval c ≠ 0 := by
    intro h
    change p.eval 1 = 1 at hp1
    have he : p.eval 1 = (T.eval c)⁻¹ * T.eval (c * 1) := by simp [p, overlapPoly, T, c, n]
    rw [h, _root_.inv_zero, zero_mul] at he
    linarith
  have hdegree : p.natDegree = d := by
    change (C (T.eval c)⁻¹ * T.comp (C c * X)).natDegree = _
    rw [natDegree_C_mul (inv_ne_zero ht), natDegree_comp, natDegree_C_mul hnT.ne', natDegree_X, mul_one]
    simp [T, d, Chebyshev.natDegree_T, Int.natAbs_mul]
  have hdeg : p.degree ≤ (d : WithBot ℕ) := degree_le_of_natDegree_le hdegree.le
  have hpar : HasRealParity d p := by
    unfold HasRealParity
    apply Polynomial.funext
    intro x
    simpa only [eval_comp, eval_neg, eval_X, eval_mul, eval_C, hneg, one_mul, p] using
      overlap_even g ε x
  have hbounded : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |p.eval x| ≤ 1 :=
    fun _ hx => hpInt _ (abs_le.mpr hx)
  have hdBound : (d : ℝ) ≤ 2 * (Real.log (2 / ε) / Real.sqrt g + 1) := by
    have hceil : (n : ℝ) ≤ Real.log (2 / ε) / Real.sqrt g + 1 :=
      (Nat.ceil_lt_add_one (div_nonneg hlog₀.le (Real.sqrt_nonneg g))).le
    simpa only [d, Nat.cast_mul, Nat.cast_ofNat] using
      mul_le_mul_of_nonneg_left hceil (by norm_num : (0 : ℝ) ≤ 2)
  obtain ⟨Φ, hΦ, _, he, hcount⟩ :=
    source_length_cpp_real_singular_transform H I O B U L R p d hB hd hdeg hpar hbounded
  have hword := he heven
  have hperturb :=
    (real_singular_polynomial_root_robustness I O B A p d hB₀ hA₀ hdeg hpar hbounded).2 heven
  have hgap' := overlap_filter_error A hg₀ hg₁ hε₀ hε₁ hgap
  refine ⟨Φ, hΦ, hdBound, ?_, ?_⟩
  · rw [hword.encoded]
    have htri := dist_triangle
      (rightSingularTransform B (fun x => ((p.eval x : ℝ) : ℂ)))
      (rightSingularTransform A (fun x => ((p.eval x : ℝ) : ℂ)))
      (overlapSpaceProj A)
    simp only [dist_eq_norm] at htri
    exact htri.trans (by simpa only [add_comm] using add_le_add hperturb hgap')
  · have h₁ : 2 * (d / 2) = d := by dsimp [d]; omega
    have h₂ : 2 * ((d + 1) / 2) = d := by dsimp [d]; omega
    simpa only [h₁, h₂] using hcount

end Qatlib.Papers.StreamlineTDA22.MainResults
