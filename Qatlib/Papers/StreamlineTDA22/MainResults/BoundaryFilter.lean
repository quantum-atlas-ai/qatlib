/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.StreamlineTDA22.MainResults.OverlapFilter
public import Qatlib.Concepts.Search.Walks.WalkSearch.Spectral.Approximation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Uniform filters for the boundary kernel and image

[StreamlineTDA22], Appendix C.3 applies a threshold filter that
separates zero from the nonzero singular values of a normalized boundary
matrix. Composing an endpoint filter with `1 - x²` gives the required
even kernel response, with degree proportional to the inverse boundary
gap and a logarithm of the inverse error. Applying the same construction
to the adjoint and taking the complement gives the image response.
-/

set_option autoImplicit false

open Polynomial Matrix
open Qatlib.Concepts.RandCompile.ChannelBudget
open Qatlib.Concepts.WalkSearch.Spectral
open scoped Matrix.Norms.L2Operator

namespace Qatlib.Papers.StreamlineTDA22.MainResults

/-- An even singular-value filter that selects the zero singular subspace. -/
noncomputable def kernelPoly (g ε : ℝ) : Polynomial ℝ :=
  (overlapPoly (g ^ 2) ε).comp (1 - X ^ 2)

private theorem kernel_eval (g ε x : ℝ) :
    (kernelPoly g ε).eval x = (overlapPoly (g ^ 2) ε).eval (1 - x ^ 2) := by
  simp [kernelPoly]

/-- The kernel threshold is even, preserving right singular vectors. -/
theorem kernel_even (g ε x : ℝ) : (kernelPoly g ε).eval (-x) = (kernelPoly g ε).eval x := by
  rw [kernel_eval, kernel_eval, neg_sq]

/-- The boundary kernel polynomial has value one at zero, suppresses
nonzero singular values above the gap and has a uniform inverse-gap degree. -/
theorem kernel_gap_filter {g ε : ℝ} (hg₀ : 0 < g) (hg₁ : g < 1)
    (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    let p := kernelPoly g ε
    p.eval 0 = 1 ∧ (∀ x, |x| ≤ 1 → |p.eval x| ≤ 1) ∧
      (∀ x, g ≤ |x| → |x| ≤ 1 → |p.eval x| ≤ ε) ∧
      (p.natDegree : ℝ) ≤ 4 * (Real.log (2 / ε) / g + 1) := by
  have hg₂ : g ^ 2 < 1 := by nlinarith [mul_pos hg₀ (sub_pos.mpr hg₁)]
  obtain ⟨h1, hunit, hsmall, hd⟩ := overlap_gap_filter (sq_pos_of_pos hg₀) hg₂ hε₀ hε₁
  have hx (x : ℝ) (h : |x| ≤ 1) : x ^ 2 ≤ 1 := by
    simpa using (sq_le_sq.mpr (by simpa using h : |x| ≤ |(1 : ℝ)|))
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [kernel_eval, zero_pow (by decide : (2 : ℕ) ≠ 0), sub_zero] using h1
  · intro x h
    rw [kernel_eval]
    apply hunit
    rw [abs_of_nonneg (sub_nonneg.mpr (hx x h))]
    linarith [sq_nonneg x]
  · intro x hgx hx₁
    rw [kernel_eval]
    apply hsmall
    rw [abs_of_nonneg (sub_nonneg.mpr (hx x hx₁))]
    have hsq : g ^ 2 ≤ x ^ 2 := sq_le_sq.mpr (by simpa [abs_of_pos hg₀] using hgx)
    linarith
  · have hInner : (1 - X ^ 2 : Polynomial ℝ).natDegree ≤ 2 :=
      (natDegree_sub_le _ _).trans (by simp)
    have hcomp : (kernelPoly g ε).natDegree ≤ 2 * (overlapPoly (g ^ 2) ε).natDegree := by
      unfold kernelPoly
      exact natDegree_comp_le.trans (by
        simpa only [Nat.mul_comm] using
          Nat.mul_le_mul_left (overlapPoly (g ^ 2) ε).natDegree hInner)
    rw [Real.sqrt_sq hg₀.le] at hd
    calc
      _ ≤ 2 * ((overlapPoly (g ^ 2) ε).natDegree : ℝ) := by exact_mod_cast hcomp
      _ ≤ 2 * (2 * (Real.log (2 / ε) / g + 1)) := mul_le_mul_of_nonneg_left hd (by norm_num)
      _ = _ := by ring

/-- The exact right nullspace projector, in the right singular basis. -/
noncomputable def boundaryKernelProj {I O : Type} [Fintype I] [DecidableEq I] [Fintype O]
    (A : Matrix O I ℂ) : Matrix I I ℂ :=
  rightSingularTransform A (fun x => if x = 0 then 1 else 0)

/-- For a normalized rectangular boundary, the right-transform error is at
most `ε` in operator norm. Using the adjoint gives the same bound for the
complementary image transform. -/
theorem boundary_kernel_error {I O : Type} [Fintype I] [DecidableEq I] [Fintype O]
    (A : Matrix O I ℂ) {g ε : ℝ} (hg₀ : 0 < g) (hg₁ : g < 1)
    (hε₀ : 0 < ε) (hε₁ : ε < 1)
    (hgap : ∀ i : Fin (Fintype.card I), matrixSingularValues A i = 0 ∨
      g ≤ matrixSingularValues A i ∧ matrixSingularValues A i ≤ 1) :
    ‖rightSingularTransform A (fun x => ((kernelPoly g ε).eval x : ℝ)) - boundaryKernelProj A‖ ≤ ε := by
  obtain ⟨hzero, _, hsmall, _⟩ := kernel_gap_filter hg₀ hg₁ hε₀ hε₁
  apply rightSingularTransform_error_le A _ _ hε₀.le
  intro i
  rcases hgap i with hz | ⟨hg, hmax⟩
  · simp [hz, hzero, hε₀.le]
  · have hne : matrixSingularValues A i ≠ 0 := (hg₀.trans_le hg).ne'
    simp only [hne, ite_false, sub_zero, Complex.norm_real, Real.norm_eq_abs]
    rw [← abs_of_nonneg (matrixSingularValues_nonneg A i)] at hg hmax
    exact hsmall _ hg hmax

end Qatlib.Papers.StreamlineTDA22.MainResults
