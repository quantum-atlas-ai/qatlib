/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.LinearAlgebra.Matrix.Notation
public import Qatlib.Foundations.Information.States.PureStateMath.Qubit
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Qatlib.Papers.Connectivity14.MainResults.TwoLevel

/-!
# Continuous-time search with two arrangements of marked vertices

[WongMultimark2016], Table 1 and Appendices A.1–A.2
([arXiv:1501.07071v3](https://arxiv.org/abs/1501.07071v3)).
The exact reduced Hamiltonians are expressed in the paper's normalized colour-class
coordinates. Their leading first-stage blocks cross at different rates. In the
projected second-stage pair, the gap determines the time of unit marked probability.
The quotient from vertex space and the error between projected and full dynamics
are outside this result.
-/

@[expose] public section

namespace Qatlib.Papers.WongMultimark16

open scoped Matrix

/-- The Appendix A.1 Hamiltonian, in the order (a,b,c,d,e,f,g,h).
The paper uses 2 ≤ k and k+1 < M to keep every class nonempty. -/
noncomputable def sameCliqueHamiltonian (size marks rate : ℝ) : Matrix (Fin 8) (Fin 8) ℝ :=
  let spare := size - marks
  let inside := Real.sqrt (marks * spare)
  let far := Real.sqrt (marks * (spare - 1))
  let bridge := Real.sqrt (spare * (marks - 1))
  let otherMark := Real.sqrt (marks - 1)
  let edge := Real.sqrt spare
  let many := Real.sqrt marks
  let remote := Real.sqrt (spare - 1)
  (-rate) •
    !![marks - 1 + rate⁻¹, inside, 1, 0, 0, 0, 0, 0;
       inside, spare - 1, 0, 0, 1, 0, 0, 0;
       1, 0, 0, edge, 0, 0, 0, otherMark;
       0, 0, edge, spare - 1, 0, 1, 0, bridge;
       0, 1, 0, 0, 0, many, remote, 0;
       0, 0, 0, 1, many, marks - 1, far, 0;
       0, 0, 0, 0, remote, far, spare - 1, 0;
       0, 0, otherMark, bridge, 0, 0, 0, marks - 1]

/-- The Appendix A.2 Hamiltonian, in the order (a,b,e,g).
The paper uses 2 < M to keep every class nonempty. -/
noncomputable def bridgeHamiltonian (size rate : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let inside := Real.sqrt (size - 1)
  let far := Real.sqrt (2 * (size - 2))
  (-rate) •
    !![1 + rate⁻¹, inside, 0, 0;
       inside, size - 2, 1, 0;
       0, 1, 1, far;
       0, 0, far, size - 2]

/-- The first-stage a,b block after removing the common factor -rate.
The weight is k in Appendix A.1 and 1 in Appendix A.2. -/
noncomputable def markedBlock (size weight rate : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![rate⁻¹, Real.sqrt (weight * size); Real.sqrt (weight * size), size]

/-- The top eigenvalue of the first-stage background block with its common factor removed. -/
noncomputable def backgroundEigenvalue (size weight : ℝ) : ℝ :=
  (size + Real.sqrt (size ^ 2 + 4 * (weight + 1) * size)) / 2

/-- The jumping rate at which the first-stage leading blocks cross. -/
noncomputable def firstStageRate (size weight : ℝ) : ℝ :=
  (backgroundEigenvalue size weight - size) / size

/-- The nonzero background branch obeys the same quadratic in both layouts.
In A.1 the e,f couplings into g have squared sum (k+1)M.
In A.2 the single e,g coupling has square 2M. -/
theorem background_eigenvalue_equation (size weight : ℝ)
    (hsize : 0 < size) (hweight : 0 ≤ weight) :
    backgroundEigenvalue size weight * (backgroundEigenvalue size weight - size) =
      (weight + 1) * size := by
  have h := Real.sq_sqrt (show 0 ≤ size ^ 2 + 4 * (weight + 1) * size by positivity)
  unfold backgroundEigenvalue
  nlinarith

/-- The first-stage background branch lies above the unperturbed diagonal entry. -/
theorem size_lt_background_eigenvalue (size weight : ℝ)
    (hsize : 0 < size) (hweight : 0 ≤ weight) :
    size < backgroundEigenvalue size weight := by
  unfold backgroundEigenvalue
  have hs : size < Real.sqrt (size ^ 2 + 4 * (weight + 1) * size) := by
    rw [Real.lt_sqrt (le_of_lt hsize)]
    exact lt_add_of_pos_right _ (by positivity)
  linarith

/-- The leading e,f,g block in Figure 8b, with the common factor removed. -/
noncomputable def sameCliqueBackgroundBlock (size marks : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, 0, Real.sqrt size;
     0, 0, Real.sqrt (marks * size);
     Real.sqrt size, Real.sqrt (marks * size), size]

/-- The leading e,g block in Figure 9b, with the common factor removed. -/
noncomputable def bridgeBackgroundBlock (size : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, Real.sqrt (2 * size); Real.sqrt (2 * size), size]

/-- The background branch comes from a positive-g-coordinate eigenvector of Figure 8b. -/
theorem same_clique_background_eigenvector (size marks : ℝ)
    (hsize : 0 < size) (hmarks : 0 ≤ marks) :
    let root := backgroundEigenvalue size marks
    let v : Fin 3 → ℝ := ![Real.sqrt size, Real.sqrt (marks * size), root]
    sameCliqueBackgroundBlock size marks *ᵥ v = root • v := by
  have hroot := background_eigenvalue_equation size marks hsize hmarks
  have hs := Real.sq_sqrt hsize.le
  have hm := Real.sq_sqrt (mul_nonneg hmarks hsize.le)
  dsimp only
  ext i
  fin_cases i <;>
    simp [sameCliqueBackgroundBlock, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      Pi.smul_apply, smul_eq_mul, ← pow_two, hs, hm] <;> nlinarith

/-- The same background equation gives the e,g eigenvector of Figure 9b with weight one. -/
theorem bridge_background_eigenvector (size : ℝ) (hsize : 0 < size) :
    let root := backgroundEigenvalue size 1
    let v : Fin 2 → ℝ := ![Real.sqrt (2 * size), root]
    bridgeBackgroundBlock size *ᵥ v = root • v := by
  have hroot := background_eigenvalue_equation size 1 hsize zero_le_one
  have hs : (Real.sqrt 2 * Real.sqrt size) ^ 2 = 2 * size := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sq_sqrt (by positivity)]
  dsimp only
  ext i
  fin_cases i <;>
    simp [bridgeBackgroundBlock, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Pi.smul_apply, smul_eq_mul, ← pow_two, hs] <;> nlinarith

/-- The determinant of the leading marked block at the background energy
vanishes exactly at the critical rate in Figures 8b and 9b. -/
theorem first_stage_resonance_iff (size weight rate : ℝ)
    (hsize : 0 < size) (hweight : 0 ≤ weight) (hrate : 0 < rate) :
    (markedBlock size weight rate -
      backgroundEigenvalue size weight • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = 0 ↔
      rate = firstStageRate size weight := by
  have hroot := background_eigenvalue_equation size weight hsize hweight
  have hsq := Real.sq_sqrt (mul_nonneg hweight hsize.le)
  rw [Matrix.det_fin_two]
  simp [markedBlock, Matrix.sub_apply, Matrix.smul_apply, ← pow_two, hsq]
  have hfactor :
      (rate⁻¹ - backgroundEigenvalue size weight) *
        (size - backgroundEigenvalue size weight) - weight * size =
      size - rate⁻¹ * (backgroundEigenvalue size weight - size) := by nlinarith
  rw [hfactor]
  unfold firstStageRate
  constructor
  · intro h
    apply (eq_div_iff hsize.ne').mpr
    have he : size = rate⁻¹ * (backgroundEigenvalue size weight - size) := by linarith
    calc
      rate * size = rate * (rate⁻¹ * (backgroundEigenvalue size weight - size)) :=
        congrArg (rate * ·) he
      _ = backgroundEigenvalue size weight - size := by
        rw [← mul_assoc, mul_inv_cancel₀ hrate.ne', one_mul]
  · intro h
    have he := (eq_div_iff hsize.ne').mp h
    rw [← he, ← mul_assoc, inv_mul_cancel₀ hrate.ne', one_mul, sub_self]

/-- With two marked vertices, the one-clique layout has a strictly larger first-stage
critical rate than the layout using both ends of one bridge. -/
theorem first_stage_rate_bridge_lt_same_clique (size : ℝ) (hsize : 0 < size) :
    firstStageRate size 1 < firstStageRate size 2 := by
  apply div_lt_div_of_pos_right _ hsize
  apply sub_lt_sub_right
  unfold backgroundEigenvalue
  have hrad : size ^ 2 + 4 * (1 + 1) * size < size ^ 2 + 4 * (2 + 1) * size := by linarith
  have h := Real.sqrt_lt_sqrt (by positivity) hrad
  exact div_lt_div_of_pos_right (add_lt_add_right h size) (by norm_num)

/-- The second-stage rate 1/M makes the marked and unmarked diagonal energies equal. -/
theorem second_stage_resonance_iff (size rate : ℝ) (hsize : 0 < size) :
    -rate * size = -1 ↔ rate = size⁻¹ := by
  rw [← one_div]
  constructor
  · intro h
    exact (eq_div_iff hsize.ne').mpr (by linarith)
  · intro h
    have he := (eq_div_iff hsize.ne').mp h
    linarith

/-- The coupled a,b corner of the second-stage projected Hamiltonian.
The other degenerate states are uncoupled to this pair at this order. -/
noncomputable def transferHamiltonian (coupling : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![-1, -(coupling : ℂ); -(coupling : ℂ), -1]

/-- The marked-coordinate probability in the projected second stage is the squared sine
of the product of the coupling and the elapsed time. -/
theorem projected_second_stage_probability (coupling time : ℝ) :
    ‖(Qatlib.Foundations.PureStateMath.HamiltonianEvolution
      (transferHamiltonian coupling) time *ᵥ ![0, 1]) 0‖ ^ 2 =
      Real.sin (coupling * time) ^ 2 := by
  have h := Qatlib.Papers.Connectivity14.MainResults.twoLevel_transition_prob (-1) (-coupling) time
  rw [neg_mul, Real.sin_neg, neg_sq] at h
  simpa only [transferHamiltonian, Qatlib.Papers.Connectivity14.MainResults.twoLevelH,
    Qatlib.Papers.Connectivity14.MainResults.twoKet1, Complex.ofReal_neg, Complex.ofReal_one]
    using h

/-- Table 1's second-stage transfer time gives unit marked probability in the same-clique
k-mark projection. Using marks = 1 gives the bridge layout's coupling and time. -/
theorem second_stage_transfer_time (size marks : ℝ) (hsize : 0 < size) (hmarks : 0 < marks) :
    let coupling := Real.sqrt (marks / size)
    ‖(Qatlib.Foundations.PureStateMath.HamiltonianEvolution
      (transferHamiltonian coupling) (Real.pi / 2 * Real.sqrt (size / marks)) *ᵥ ![0, 1]) 0‖ ^ 2
      = 1 := by
  dsimp
  have hc : 0 < Real.sqrt (marks / size) := Real.sqrt_pos.2 (div_pos hmarks hsize)
  have ht : Real.pi / 2 * Real.sqrt (size / marks) =
      Real.pi / (2 * Real.sqrt (marks / size)) := by
    rw [show size / marks = (marks / size)⁻¹ by exact (inv_div marks size).symm, Real.sqrt_inv]
    ring
  rw [ht, projected_second_stage_probability]
  have harg : Real.sqrt (marks / size) * (Real.pi / (2 * Real.sqrt (marks / size))) =
      Real.pi / 2 := by field_simp
  rw [harg, Real.sin_pi_div_two, one_pow]

end Qatlib.Papers.WongMultimark16
