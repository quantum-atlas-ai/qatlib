/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ImagDBrak24.MainResults.GroundFactor
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# A nonstationary counterexample to the derivative estimate

In Eqs. (188)–(192) of arXiv:2412.04554v2 the last term uses the
undifferentiated characteristic function. We test the resulting
order-one claim throughout the actual Taylor interval for Eq. (165),
with a unitary preparation and nonzero excited-state weight.
The test concerns a proof estimate, without contradicting Theorem 17.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.ImagDBrak24.MainResults.FactorWitness

open Matrix GroundFactor
open scoped Matrix.Norms.L2Operator

/-- Two levels with a unique ground state at energy zero. -/
def levels : Fin 2 → ℝ := ![0,1]

/-- The Hamiltonian has operator norm one and gap one. -/
theorem data : ‖diagHam levels‖ = 1 ∧ DBQITEGround levels 0 1 := by
  have hn : ‖diagHam levels‖ = 1 := by
    rw [diagHam, Matrix.l2_opNorm_diagonal]
    apply le_antisymm
    · rw [pi_norm_le_iff_of_nonneg zero_le_one]
      intro i
      fin_cases i <;> norm_num [levels]
    · simpa [levels] using norm_le_pi_norm (fun i => (levels i:ℂ)) 1
  refine ⟨hn,rfl,zero_lt_one,?_,hn.ge⟩
  intro i hi
  fin_cases i <;> simp_all [levels]

/-- First column of a rotation preparing fidelity 3/4. -/
def start : Fin 2 → ℂ := ![(Real.sqrt (3/4):ℂ),1/2]

/-- The actual warm-start rotation. -/
def rotation : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(Real.sqrt (3/4):ℂ), -(1/2); 1/2, (Real.sqrt (3/4):ℂ)]

/-- The specified preparation is unitary. -/
theorem rotation_unitary : rotation ∈ unitaryGroup (Fin 2) ℂ := by
  have hs : (Real.sqrt (3/4):ℂ) * (Real.sqrt (3/4):ℂ) = 3/4 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  simp at hs
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotation, Matrix.mul_apply, Fin.sum_univ_two, map_ofNat] <;>
    first | ring1 | linear_combination hs

/-- The paper's step in this instance, used at every iteration. -/
def step := dbqiteGapStep levels 1

/-- The actual starting register at level zero of the recursive word. -/
theorem preparation :
    dbqiteRun levels 0 (fun _ => step) ⟨rotation,rotation_unitary⟩ 0 = start := by
  rw [dbqiteRun_zero]
  funext i
  fin_cases i <;> simp [basisVec,rotation,start,Matrix.mulVec,dotProduct]

/-- The input has both spectral components, with infidelity exactly 1/4. -/
theorem populations :
    IsState start ∧ weight start 0 = 3/4 ∧ weight start 1 = 1/4 ∧
    fidelity (basisVec 0) start = 3/4 := by
  have h₀ : weight start 0 = 3/4 := by
    rw [weight, show start 0 = (Real.sqrt (3/4):ℂ) from rfl, Complex.normSq_ofReal]
    exact Real.mul_self_sqrt (by norm_num)
  have h₁ : weight start 1 = 1/4 := by
    norm_num [weight,start,Complex.normSq_eq_norm_sq]
  refine ⟨?_,h₀,h₁,by rw [fidelity_basisVec,h₀]⟩
  change ∑ i, weight start i = 1
  rw [Fin.sum_univ_two, h₀, h₁]
  norm_num

/-- The imaginary part of the true derivative equals cos ξ. -/
theorem slope (ξ : ℝ) : (deriv (g levels start) ξ).im = Real.cos ξ := by
  have h₀ : term 0 1 ξ = Complex.I * Complex.exp ((ξ:ℂ)*Complex.I) := by
    simp [term,mode]
  have h₁ : term 1 1 ξ = Complex.I * Complex.exp (((-ξ:ℝ):ℂ)*Complex.I) := by
    simp [term,mode]
  rw [← iteratedDeriv_one, derivatives, expansion, Fin.sum_univ_two, populations.2.1,
    populations.2.2.1, show levels 0 = 0 from rfl, show levels 1 = 1 from rfl, h₀, h₁]
  simp only [one_ne_zero, ↓reduceIte, zero_add, Complex.add_im, Complex.mul_im,
    Complex.ofReal_im, Complex.ofReal_re, Complex.I_re, Complex.I_im,
    Complex.exp_ofReal_mul_I_re, Real.cos_neg]
  ring

/-- The endpoint ξ=0 gives modulus one instead of the claimed half. -/
theorem endpoint :
    ‖deriv (g levels start) 0‖ = 1 ∧
    2 * (1 - fidelity (basisVec 0) start) = 1/2 := by
  rw [slope_zero _ populations.1, Complex.norm_I, populations.2.2.2]
  norm_num

/-- Eq. (192) at r=1 fails at every point of the interval allowed for the
first step of Theorem 17, including interior Taylor points. -/
theorem equation192_counterexample :
    DBQITEGround levels 0 1 ∧ IsState start ∧ 0 < fidelity (basisVec 0) start ∧
    step = 1/12 ∧
    ∀ ξ ∈ Set.Icc 0 (Real.sqrt step), ξ * ‖diagHam levels‖ ≤ 1 ∧
      2^1 * (1 - fidelity (basisVec 0) start) * ‖diagHam levels‖^(1-1 : ℕ) <
        ‖iteratedDeriv 1 (g levels start) ξ‖ := by
  have h : step = 1/12 := by rw [step,dbqiteGapStep,data.1]; norm_num
  refine ⟨data.2,populations.1,by rw [populations.2.2.2]; norm_num,h,?_⟩
  intro ξ hξ
  have hsq : ξ^2 ≤ 1/12 := by
    rw [← h, ← Real.sq_sqrt (by rw [h]; norm_num : 0 ≤ step)]
    exact pow_le_pow_left₀ hξ.1 hξ.2 _
  refine ⟨by rw [data.1]; nlinarith [hξ.1], ?_⟩
  rw [iteratedDeriv_one, populations.2.2.2, data.1]
  apply lt_of_lt_of_le _ (Complex.abs_im_le_norm _)
  rw [slope]
  exact lt_of_lt_of_le (by norm_num; linarith [Real.one_sub_sq_div_two_le_cos (x := ξ)])
    (le_abs_self _)

end Qatlib.Papers.ImagDBrak24.MainResults.FactorWitness
