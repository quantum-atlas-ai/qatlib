/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.HamLCUSim12.FullSimulation.Theorem13Optimality.SharpSuccess

@[expose] public section

/-!
# A two-branch counterexample to the Figure 3 failure bound

In [ChildsWiebe2012], arXiv:1202.5822v1, Appendix A, Eq. (A6) bounds the
coefficient multiplier. The true success probability also
depends on how the two unitaries act on the input. Equation (A7) omits this dependence.

Use the subtraction variant following Eq. (4) with the same gate `V₂` of
Eq. (2) at both ends of Figure 3. Its selected coefficient products are
`(2/3, -1/3)`. Pair the identity with a diagonal unitary whose two entries
are conjugate phases. For every positive integer `n` the selected unitaries
are linearly independent, and on every unit vector the measured failure
probability is below the proposed lower bound. At `n = 1` the second gate
is `iZ` and the failure probability is `4/9`. The family attains the distance
correction of `nearby_failure_lower_bound` for arbitrarily close branches.

## References

* [Childs and Wiebe, 2012][ChildsWiebe2012], pp. 2 and 15–17.
-/

set_option autoImplicit false

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.CoherentSim.ResetDiscard
open Qatlib.Papers.HamLCUSim12.LCUDeferred
open Qatlib.Papers.HamLCUSim12.Multiproduct.Theorem3Signed
open Matrix
open scoped Matrix.Norms.L2Operator ComplexConjugate

noncomputable section

namespace Qatlib.Papers.HamLCUSim12.FullSimulation.Theorem13Optimality.TwoBranches

/-- The signed weights have total mass one and absolute mass three. -/
def coefficients : Fin 2 → ℝ := ![2, -1]

/-- Opposite phases on the two computational basis vectors. -/
def phase (n : ℕ) (b : Bool) : ℂ := if b then conj (cwZ n) else cwZ n

/-- The two SELECT branches are the identity and the diagonal phase gate. -/
def gates (n : ℕ) (j : Fin 2) : Matrix Bool Bool ℂ :=
  if j = 0 then 1 else Matrix.diagonal (phase n)

/-- The other measured ancilla outcome for the Figure 3 circuit. -/
def failure (n : ℕ) (ψ : QState Bool) : ℝ :=
  MeasureProb (ApplyGate (Fig3Circuit (gates n) (vKappaSource 2) (vKappaSource 2))
    (TensorState (Ket 0) ψ)) ({1} ×ˢ Finset.univ)

/-- The coefficient ratio from Theorem 3 is exactly two. -/
theorem ratio : paperKappa coefficients = 2 := by
  rw [paperKappa, Fin.sum_univ_two, Fin.sum_univ_two]
  norm_num [coefficients]

/-- The gates `A = B = V₂` meet (A3) with `K = 1/3`, saturating (A6). -/
theorem selected_coeff (j : Fin 2) :
    vKappaSource 2 0 j * vKappaSource 2 j 0 = (1/3 : ℂ) * (coefficients j : ℂ) := by
  fin_cases j
  · have h := cwSqrtTwoThirds_sq
    norm_num [vKappaSource, coefficients] at h ⊢
    linear_combination h
  · have h : ((Real.sqrt (3 : ℝ) : ℂ)⁻¹)^2 = (1/3 : ℂ) := by
      have hr : (Real.sqrt (3 : ℝ))⁻¹^2 = 1/3 := by
        rw [inv_pow, Real.sq_sqrt (by norm_num), one_div]
      have hc := congrArg Complex.ofReal hr
      push_cast at hc
      exact hc
    norm_num [vKappaSource, coefficients]
    linear_combination h

private theorem gates_unitary (n : ℕ) (hn : 0 < n) (j : Fin 2) :
    gates n j ∈ Matrix.unitaryGroup Bool ℂ := by
  unfold gates
  split
  · exact Submonoid.one_mem _
  · apply diagonal_mem_unitaryGroup
    have hz : ‖cwZ n‖ = 1 := by nlinarith [cwZ_normSq n hn, norm_nonneg (cwZ n)]
    intro b
    cases b <;> simp [phase, hz]

/-- These two branches are linearly independent over the complex numbers. -/
theorem independent (n : ℕ) (hn : 0 < n) : LinearIndependent ℂ (gates n) := by
  have hne : cwZ n ≠ conj (cwZ n) := by
    intro h
    have he := congrArg Complex.im h
    rw [Complex.conj_im, cwZ_im] at he
    have hp : 0 < 2 * (n : ℝ) / ((n : ℝ)^2 + 1) := by positivity
    linarith
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  rw [Fin.sum_univ_two] at hc
  have h₀ := congrArg (fun M : Matrix Bool Bool ℂ => M false false) hc
  have h₁ := congrArg (fun M : Matrix Bool Bool ℂ => M true true) hc
  simp [gates, phase] at h₀ h₁
  have hz : c 1 * (cwZ n - conj (cwZ n)) = 0 := by linear_combination h₀ - h₁
  have hc₁ := (mul_eq_zero.mp hz).resolve_right (sub_ne_zero.mpr hne)
  fin_cases j
  · simpa [hc₁] using h₀
  · exact hc₁

/-- All four gates and the composed Figure 3 circuit are unitary. -/
theorem inputs (n : ℕ) (hn : 0 < n) :
    (∀ j, gates n j ∈ Matrix.unitaryGroup Bool ℂ) ∧
    vKappaSource 2 ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧
    Fig3Circuit (gates n) (vKappaSource 2) (vKappaSource 2) ∈
      Matrix.unitaryGroup (Fin 2 × Bool) ℂ := by
  have hv := vKappaSource_unitary 2 (by norm_num)
  exact ⟨gates_unitary n hn, hv, fig3CircuitUnitary _ (gates_unitary n hn) _ _ hv hv⟩

private theorem phase_sub (n : ℕ) (b : Bool) (a : ℝ) :
    ‖(a : ℂ) - phase n b‖ = ‖(a : ℂ) - cwZ n‖ := by
  cases b
  · rfl
  · change ‖(a : ℂ) - conj (cwZ n)‖ = _
    rw [← Complex.conj_ofReal a, ← map_sub, Complex.norm_conj, Complex.conj_ofReal]

private theorem phase_norm_sq (n : ℕ) (a : ℝ) :
    ‖(a : ℂ) - cwZ n‖ ^ 2 = (a - 1)^2 + 4 * a / ((n : ℝ)^2 + 1) := by
  rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.ofReal_re, Complex.ofReal_im, cwZ_re, cwZ_im]
  have hd : (n : ℝ)^2 + 1 ≠ 0 := by positivity
  field_simp
  ring

/-- The squared operator distance between the two branches is `4/(n²+1)`. -/
theorem distance (n : ℕ) :
    ‖gates n 0 - gates n 1‖^2 = 4 / ((n : ℝ)^2 + 1) := by
  have hnorm : ‖fun b => (1 : ℂ) - phase n b‖ = ‖(1 : ℂ) - cwZ n‖ := by
    apply le_antisymm
    · apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
      intro b
      simpa only [Complex.ofReal_one] using (phase_sub n b 1).le
    · exact norm_le_pi_norm (fun b => (1 : ℂ) - phase n b) false
  change ‖(1 : Matrix Bool Bool ℂ) - Matrix.diagonal (phase n)‖ ^ 2 = _
  rw [← Matrix.diagonal_one, Matrix.diagonal_sub, Matrix.l2_opNorm_diagonal, hnorm]
  simpa using phase_norm_sq n 1

private theorem signed_coordinate (n : ℕ) (ψ : QState Bool) (b : Bool) :
    ((∑ j, (coefficients j : ℂ) • gates n j) *ᵥ ψ) b = (2 - phase n b) * ψ b := by
  rw [Fin.sum_univ_two]
  norm_num [coefficients, gates, Matrix.add_mulVec, Matrix.smul_mulVec,
    Matrix.mulVec_diagonal]
  ring

/-- Figure 3 measures both ancilla outcomes with input-independent probabilities. -/
theorem probabilities (n : ℕ) (hn : 0 < n) (ψ : QState Bool) (hψ : Normalized ψ) :
    Fig3SuccessProb (gates n) (vKappaSource 2) (vKappaSource 2) 0 ψ =
      ((n : ℝ)^2 + 9) / (9 * ((n : ℝ)^2 + 1)) ∧
    failure n ψ = 8 * (n : ℝ)^2 / (9 * ((n : ℝ)^2 + 1)) := by
  have htotal : Fig3SuccessProb (gates n) (vKappaSource 2) (vKappaSource 2) 0 ψ +
      failure n ψ = 1 := by
    have h := bornProb_sum_eq_one (normalized_applyGate (inputs n hn).2.2
      (normalized_tensorState (normalized_ket 0) hψ))
    rw [Fintype.sum_prod_type, Fin.sum_univ_two] at h
    simpa only [Fig3SuccessProb, failure, MeasureProb, Finset.sum_product,
      Finset.sum_singleton] using h
  have hs : Fig3SuccessProb (gates n) (vKappaSource 2) (vKappaSource 2) 0 ψ =
      ((n : ℝ)^2 + 9) / (9 * ((n : ℝ)^2 + 1)) := by
    rw [fig3SuccessProb_of_coeff _ _ _ (fun j => (coefficients j : ℂ)) 0 (1/3)
      selected_coeff ψ]
    have hphase (b : Bool) : ‖(2 : ℂ) - phase n b‖ = ‖(2 : ℂ) - cwZ n‖ := by
      simpa using phase_sub n b 2
    simp_rw [signed_coordinate, norm_mul, mul_pow, hphase]
    rw [← Finset.mul_sum, show ∑ b, ‖ψ b‖ ^ 2 = 1 from hψ]
    have hz := phase_norm_sq n 2
    norm_num at hz ⊢
    rw [hz]
    field_simp
    ring
  refine ⟨hs, ?_⟩
  rw [hs] at htotal
  have hd : (n : ℝ)^2 + 1 ≠ 0 := by positivity
  field_simp at htotal ⊢
  linarith

/-- The measured failure probability attains the distance-dependent lower
bound for the actual branch separation and the coefficient ratio of Theorem 3. -/
theorem failure_eq_distance (n : ℕ) (hn : 0 < n) (ψ : QState Bool) (hψ : Normalized ψ) :
    let κ := paperKappa coefficients
    failure n ψ = 4 * κ / (κ + 1)^2 * (1 - ‖gates n 0 - gates n 1‖^2 / 4) := by
  dsimp only
  rw [ratio, distance, (probabilities n hn ψ hψ).2]
  field_simp
  ring

/-- Both inequalities in (A7)–(A8) and the claimed lower bound in
Theorem 13 fail for every normalized input in this family. -/
theorem theorem13_counterexample (n : ℕ) (hn : 0 < n) (ψ : QState Bool) (hψ : Normalized ψ) :
    let κ := paperKappa coefficients
    ((κ - 1) / (κ + 1))^2 <
      Fig3SuccessProb (gates n) (vKappaSource 2) (vKappaSource 2) 0 ψ ∧
    failure n ψ < 4 * κ / (κ + 1)^2 := by
  obtain ⟨hs, hf⟩ := probabilities n hn ψ hψ
  dsimp only
  rw [ratio, hs, hf]
  constructor <;> field_simp <;> linarith

/-- At `n = 1` the selected gates are `I` and `iZ`, with success probability
`5/9` and failure probability `4/9` for every normalized input. -/
theorem pauli_example (ψ : QState Bool) (hψ : Normalized ψ) :
    gates 1 0 = 1 ∧ gates 1 1 = Complex.I • PauliZ ∧
    Fig3SuccessProb (gates 1) (vKappaSource 2) (vKappaSource 2) 0 ψ = 5/9 ∧
    failure 1 ψ = 4/9 := by
  refine ⟨rfl, ?_, ?_⟩
  · have hz : cwZ 1 = Complex.I := by norm_num [cwZ]
    ext b c
    cases b <;> cases c <;> simp [gates, phase, hz, PauliZ]
  · have h := probabilities 1 (by decide) ψ hψ
    norm_num at h
    exact h

/-- The two ancillary rotations meet the coefficientwise admissibility condition
for the designated outcome of Figure 3. -/
theorem admissible : Admissible 0 coefficients (vKappaSource 2) (vKappaSource 2) := by
  have hv := vKappaSource_unitary 2 (by norm_num)
  refine ⟨hv, hv, 1/3, by norm_num, fun j => ?_⟩
  rw [selected_coeff]
  norm_num

/-- The zero-outcome amplitudes implement exactly one third of the target
signed sum on every input. -/
theorem selected_block (n : ℕ) (ψ : QState Bool) (b : Bool) :
    (Fig3Circuit (gates n) (vKappaSource 2) (vKappaSource 2) *ᵥ
      TensorState (Ket 0) ψ) (0, b) =
    (1/3 : ℂ) * ((∑ j, (coefficients j : ℂ) • gates n j) *ᵥ ψ) b := by
  rw [fig3Fiber, Fin.sum_univ_two, Fin.sum_univ_two, selected_coeff, selected_coeff]
  simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- The strict violation occurs at arbitrarily small positive operator distance
between linearly independent branches, uniformly over all normalized inputs. -/
theorem arbitrarily_close (δ : ℝ) (hδ : 0 < δ) :
    ∃ n : ℕ, 0 < n ∧ LinearIndependent ℂ (gates n) ∧
      ‖gates n 0 - gates n 1‖ < δ ∧
      ∀ ψ : QState Bool, Normalized ψ →
        failure n ψ < 4 * paperKappa coefficients / (paperKappa coefficients + 1)^2 := by
  obtain ⟨n, hn⟩ := exists_nat_gt (2 / δ)
  have hnp : 0 < (n : ℝ) := lt_trans (by positivity) hn
  have hn' : 0 < n := by exact_mod_cast hnp
  refine ⟨n, hn', independent n hn', ?_, fun ψ hψ => (theorem13_counterexample n hn' ψ hψ).2⟩
  have h2 : 2 < (n : ℝ) * δ := (div_lt_iff₀ hδ).mp hn
  have h4 : 4 < ((n : ℝ) * δ)^2 := by nlinarith
  rw [mul_pow] at h4
  have hd : ‖gates n 0 - gates n 1‖ ^ 2 < δ^2 := by
    rw [distance, div_lt_iff₀ (by positivity)]
    nlinarith [sq_nonneg δ]
  nlinarith [norm_nonneg (gates n 0 - gates n 1)]

end Qatlib.Papers.HamLCUSim12.FullSimulation.Theorem13Optimality.TwoBranches
