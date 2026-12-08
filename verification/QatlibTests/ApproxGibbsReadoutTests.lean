module

import Qatlib.Concepts.MatrixWeights.ApproxGibbs.ConditionalReadout

/-!
# Approximate Gibbs readout on a qubit

Computational-basis preparation on a mixed qubit has two positive-mass branches. A noisy
two-outcome POVM then distinguishes the branches, and its mean differs from the target
loss on the first branch. The regret test uses one round with that biased readout.
-/

set_option autoImplicit false
set_option warningAsError true

open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.InstrumentCore.Measurement (Projector)
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.SdpDuality.ConeSeparation (payoffObservable)
open Qatlib.Concepts.MatrixWeights.WeightsCore (mmwState mmwWeight)
open Qatlib.Concepts.MixedFidelity.FidelityMetric (traceDistance)
open Qatlib.Concepts.MatrixWeights.ApproxGibbs
open scoped BigOperators ComplexOrder Matrix.Norms.L2Operator

namespace QatlibTests.ApproxGibbsReadoutTests

noncomputable section

/-- A diagonal qubit matrix specified by two real entries. -/
def diag (x : Fin 2 → ℝ) : Operator 2 := Matrix.diagonal fun i => (x i : ℂ)

/-- The maximally mixed qubit. -/
def mixed : Operator 2 := diag fun _ => 1 / 2

/-- The pure computational-basis density matrix at coordinate `j`. -/
def basisDensity (j : Fin 2) : Operator 2 := diag fun i => if i = j then 1 else 0

/-- A diagonal Hermitian contraction with two distinct eigenvalues. -/
def loss : Operator 2 := diag fun i => if i = 0 then 1 / 2 else 0

/-- Any real diagonal defines a Hermitian qubit matrix. -/
theorem diag_hermitian (x : Fin 2 → ℝ) : (diag x).IsHermitian := by
  unfold diag
  exact Matrix.isHermitian_diagonal_iff.mpr (fun i => by simp [isSelfAdjoint_iff])

/-- The effect for a recorded basis label has eigenvalue three quarters on the matching
coordinate and one quarter on the other. -/
def readoutEffect (o : Fin 2) : HermitianMat (Fin 2) ℂ :=
  ⟨diag (fun i => if i = o then 3 / 4 else 1 / 4), diag_hermitian _⟩

/-- The two noisy basis effects form a normalized POVM. -/
def noisyReadout : POVM (Fin 2) (Fin 2) where
  mats := readoutEffect
  nonneg o := HermitianMat.zero_le_iff.mpr (Matrix.PosSemidef.diagonal (fun i => by
    change 0 ≤ (((if i = o then 3 / 4 else 1 / 4) : ℝ) : ℂ)
    split <;> norm_num [Complex.nonneg_iff]))
  normalized := by
    rw [Fin.sum_univ_two]
    apply HermitianMat.ext
    rw [HermitianMat.mat_add, HermitianMat.mat_one]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [readoutEffect, diag, Matrix.diagonal_apply,
      Matrix.one_apply]

/-- The score is the indicator of outcome zero. -/
def score (o : Fin 2) : ℝ := if o = 0 then 1 else 0

/-- The preparation input has nonnegative spectrum and trace one. -/
theorem mixed_density : IsDensityOperator mixed := by
  constructor
  · exact Matrix.PosSemidef.diagonal (by intro i; norm_num [Complex.nonneg_iff])
  · norm_num [mixed, diag, Matrix.trace_diagonal, Fin.sum_univ_two]

/-- Each of the two preparation branches has probability one half. -/
theorem branch_prob (j : Fin 2) :
    instrumentProb projectiveInstrument mixed j = 1 / 2 := by
  rw [instrumentProb_projective]
  norm_num [mixed, diag]

/-- Conditioning on branch `j` prepares its pure basis density matrix. -/
theorem branch_state (j : Fin 2) (hp : 0 < instrumentProb projectiveInstrument mixed j) :
    projectiveInstrument.conditionalState mixed j hp = basisDensity j := by
  unfold Instrument.conditionalState
  rw [branch_prob]
  change ((1 / 2 : ℝ) : ℂ)⁻¹ • conjBranch (Projector ({j} : Finset (Fin 2))) mixed = _
  rw [conjBranch_projector_apply]
  apply Matrix.ext
  intro a b
  by_cases hab : a = b
  · subst b
    by_cases haj : a = j <;> norm_num [mixed, basisDensity, diag, haj]
  · simp [basisDensity, diag, hab]

/-- The real trace of a product of two real diagonal matrices is the dot product of their
diagonals. -/
theorem diag_payoff (x y : Fin 2 → ℝ) :
    tracePayoff (diag x) (diag y) = ∑ i, x i * y i := by
  simp [tracePayoff, diag, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]

/-- For the indicator score, the measurement observable is the first POVM effect. -/
theorem noisy_observable :
    payoffObservable noisyReadout score = diag (fun i => if i = 0 then 3 / 4 else 1 / 4) := by
  rw [payoffObservable, Fin.sum_univ_two]
  norm_num [score, noisyReadout, readoutEffect]

/-- The same noisy POVM has distinct conditional means on the two positive-mass branches. -/
theorem distinct_conditional_means :
    conditionalPayoff projectiveInstrument (fun _ => noisyReadout) mixed (fun _ => score) 0 =
      3 / 4 ∧
    conditionalPayoff projectiveInstrument (fun _ => noisyReadout) mixed (fun _ => score) 1 =
      1 / 4 := by
  have h (j : Fin 2) :
      conditionalPayoff projectiveInstrument (fun _ => noisyReadout) mixed (fun _ => score) j =
        if j = 0 then 3 / 4 else 1 / 4 := by
    rw [conditionalPayoff_eq_tracePayoff _ _ _ mixed_density _ j (by rw [branch_prob]; norm_num),
      branch_state, noisy_observable, basisDensity, diag_payoff]
    fin_cases j <;> norm_num [Fin.sum_univ_two]
  exact ⟨by simpa using h 0, by simpa using h 1⟩

/-- The target loss is one half on branch zero and one quarter on the unconditioned input. -/
theorem target_payoffs :
    tracePayoff loss (basisDensity 0) = 1 / 2 ∧ tracePayoff loss mixed = 1 / 4 := by
  constructor <;> norm_num [loss, basisDensity, mixed, diag_payoff, Fin.sum_univ_two]

/-- The selected prepared state differs from the initial exact Gibbs state by a positive
trace distance. -/
theorem preparation_error_positive : 0 < traceDistance (basisDensity 0) mixed := by
  have hb := abs_tracePayoff_sub_le loss (basisDensity 0) mixed
  rw [target_payoffs.1, target_payoffs.2] at hb
  by_contra! h
  have hn : 0 ≤ 2 * ‖loss‖ := by positivity
  have := hb.trans (mul_nonpos_of_nonneg_of_nonpos hn h)
  norm_num at this

/-- One round consumes the conditional regret theorem with a genuine preparation difference
and a recording error of one quarter. -/
theorem one_round_readout_regret :
    conditionalPayoff projectiveInstrument (fun _ => noisyReadout) mixed (fun _ => score) 0 -
        tracePayoff loss mixed ≤
      (1 / 2 : ℝ) + Real.log 2 / (1 / 2) +
        (2 * ‖loss‖ * traceDistance (basisDensity 0) mixed + 1 / 4) := by
  have hnorm : ‖loss‖ ≤ 1 := by
    rw [loss, diag, Matrix.l2_opNorm_diagonal,
      pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)]
    intro i
    fin_cases i <;> norm_num [Complex.norm_real]
  have hcal : ‖payoffObservable noisyReadout score - loss‖ ≤ 1 / 4 := by
    rw [noisy_observable, loss, diag, diag, Matrix.diagonal_sub, Matrix.l2_opNorm_diagonal,
      pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]
    intro i
    fin_cases i <;> norm_num [← Complex.ofReal_sub, Complex.norm_real]
  have hinit : mmwState 2 (fun _ => loss) (1 / 2) 0 = mixed := by
    norm_num [mmwState, mmwWeight, Matrix.trace_one, mixed, diag, Matrix.smul_one_eq_diagonal]
  have h := conditional_readout_regret (T := 1) (fun _ => loss) (1 / 2) mixed
    (fun _ => projectiveInstrument) (fun _ _ => noisyReadout) (fun _ => mixed)
    (fun _ _ => score) (fun _ => (0 : Fin 2)) (fun _ => traceDistance (basisDensity 0) mixed)
    (fun _ => 1 / 4) (by decide) (by norm_num) (by norm_num)
    (fun _ _ => ⟨diag_hermitian _, hnorm⟩)
    mixed_density (fun _ _ => mixed_density)
    (fun t ht => by
      have ht' : t = 0 := by omega
      subst t
      refine ⟨by rw [branch_prob]; norm_num, ?_⟩
      rw [branch_state, hinit]) (fun _ _ => hcal)
  simpa using h

#print axioms abs_tracePayoff_sub_le
#print axioms approximate_gibbs_regret
#print axioms conditionalPayoff_eq_tracePayoff
#print axioms zero_mass_weighted_payoff
#print axioms abs_conditionalPayoff_sub_tracePayoff_le
#print axioms conditional_readout_regret
#print axioms one_round_readout_regret

end

end QatlibTests.ApproxGibbsReadoutTests
