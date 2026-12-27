/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.HamLCUSim12.FullSimulation.SuccessfulPath
public import Qatlib.Papers.HamLCUSim12.FullSimulation.PathParameters
public import Qatlib.Concepts.Search.Amplitude.MonteCarloMean.FinDistBounds.Estimator
public import Qatlib.Foundations.Information.States.PureStateMath.Reflection.ReflectionLaws
public import QuantumInfo.ForMathlib.MatrixNorm.TraceNorm

@[expose] public section

/-!
# The successful trajectory at the segment count of Lemma 11

The fixed qubit input has zero total Hamiltonian. For a normalized qubit,
the trace distance to the initial zero state equals the modulus of the
other amplitude. This allows error to be tested directly on the output of
the postselected circuit in [ChildsWiebe2012].

For every sufficiently large segment count, the all-zero measurement path
already exceeds both the output tolerance and the allowed probability of
such an error. This path stops at the requested number of successes. Its
probability gives a lower bound even after conditioning on no addition error.
The conclusion concerns individual terminal states of this protocol. An
output averaged over measurement records is a separate quantity.

## References

* [Childs and Wiebe, 2012][ChildsWiebe2012], arXiv:1202.5822v1, Lemma 11, p. 12.
-/

open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Concepts.BlockEncoding.Postselection
open Qatlib.Papers.HamLCUSim12.SeventhOrder
open Matrix

noncomputable section

namespace Qatlib.Papers.HamLCUSim12.FullSimulation.SuccessfulPath

/-- The trace distance from a pure qubit to the zero basis state is the
modulus of the transition amplitude. -/
theorem trace_distance_zero (ψ : QState (Fin 2)) (hψ : Normalized ψ) :
    (outerProduct ψ - outerProduct (Ket 0)).traceNorm / 2 = ‖ψ 1‖ := by
  let P := outerProduct ψ
  let Q := outerProduct (Ket (0 : Fin 2))
  let D := (‖ψ 1‖ : ℂ) • (1 : Operator 2)
  have p := isOrthogonalProjector_outerProduct hψ
  have q := isOrthogonalProjector_outerProduct (normalized_ket (0 : Fin 2))
  have hp : Pᴴ = P := p.2
  have hq : Qᴴ = Q := q.2
  have hp' : P * P = P := p.1
  have hq' : Q * Q = Q := q.1
  have hs : ‖ψ 0‖ ^ 2 + ‖ψ 1‖ ^ 2 = 1 := by simpa [Normalized, Fin.sum_univ_two] using hψ
  have h₀ : (‖ψ 0‖ : ℂ) ^ 2 + (‖ψ 1‖ : ℂ) ^ 2 = 1 := by exact_mod_cast hs
  have he : (P - Q)ᴴ * (P - Q) = Dᴴ * D := by
    rw [conjTranspose_sub, hp, hq, sub_mul, mul_sub, mul_sub, hp', hq']
    unfold D
    rw [conjTranspose_smul, conjTranspose_one, Complex.star_def, Complex.conj_ofReal,
      Matrix.smul_mul, Matrix.mul_smul, one_mul, smul_smul, ← sq]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [P, Q, Matrix.mul_apply, outerProduct_apply, Qatlib.Foundations.PureStateMath.Ket,
        Complex.mul_conj, Complex.normSq_eq_norm_sq]
    linear_combination -h₀
  have hn : (P - Q).traceNorm = D.traceNorm := by
    unfold Matrix.traceNorm
    rw [he]
  change (P - Q).traceNorm / 2 = _
  rw [hn, show D = (‖ψ 1‖ : ℂ) • (1 : Operator 2) from rfl, Matrix.traceNorm_smul]
  simp [Matrix.traceNorm, Complex.norm_real]

open Qatlib.Concepts.MonteCarloMean.FinDistBounds

/-- For a finite law, conditioning on an event containing an inaccurate
path gives conditional error probability at least the path's original mass.
The inequality permits finer records within the path. -/
theorem condition_on_superset {Ω : Type*} [Fintype Ω] (p : FinDist Ω)
    (path kept bad : Finset Ω) (hpk : path ⊆ kept) (hpb : path ⊆ bad) (hbk : bad ⊆ kept)
    {b : ℝ} (hb : 0 ≤ b) (hm : b < ∑ ω ∈ path, p.prob ω) :
    0 < (∑ ω ∈ kept, p.prob ω) ∧
      b < (∑ ω ∈ bad, p.prob ω) / (∑ ω ∈ kept, p.prob ω) ∧
      (∑ ω ∈ bad, p.prob ω) / (∑ ω ∈ kept, p.prob ω) ≤ 1 := by
  have mono {s t : Finset Ω} (h : s ⊆ t) : (∑ ω ∈ s, p.prob ω) ≤ ∑ ω ∈ t, p.prob ω :=
    Finset.sum_le_sum_of_subset_of_nonneg h fun ω _ _ => p.nonneg ω
  have h₁ := (hb.trans_lt hm).trans_le (mono hpk)
  have h₂ := (mono (Finset.subset_univ kept)).trans_eq p.sum_one
  refine ⟨h₁, (lt_div_iff₀ h₁).mpr ?_, (div_le_one h₁).mpr (mono hbk)⟩
  exact (mul_le_of_le_one_right hb h₂).trans_lt (hm.trans_le (mono hpb))

open Qatlib.Papers.HamLCUSim12.Multiproduct
open Qatlib.Papers.HamLCUSim12.MultiproductFormula
open Qatlib.Papers.HamLCUSim12.PathParameters
open Qatlib.Papers.HamLCUSim12.LCUDeferred
open scoped Matrix.Norms.L2Operator

/-- The original three-term choice has exact evolution equal to the identity.
The coefficients obey the cap, and `γ = log 8` realizes the terminal node and
meets the threshold of Corollary 7 at `δ = 1/2`. -/
theorem fixed_instance :
    hamiltonians.length = 3 ∧ (∀ A ∈ hamiltonians, A.IsHermitian ∧ ‖A‖ ≤ 4) ∧
    hamiltonians.sum = 0 ∧ NormedSpace.exp ((1 : ℝ) • generators.sum) = 1 ∧
    (∀ j, |mCoeff 2 512 j| ≤ 2) ∧
    (multiproductSteps 2 512 (Fin.last 2) : ℝ) = Real.exp (Real.log 8 * (2 + 1)) ∧
    Real.exp (Real.log 8 * (2 + 1)) = 512 ∧
    1 + Real.log etaMaximum / 2 +
      1 / (2 * 2 : ℝ) * Real.log ((2 * 2 : ℝ) ^ (5 / 2 : ℝ) / (1 / 2)) ≤ Real.log 8 := by
  have h : 4 ≤ (512 : ℕ) := by decide
  refine ⟨input_constraints.1, fun A ha => ⟨input_constraints.2.1 _ ha, norm_bound _ ha⟩,
    input_constraints.2.2, ?_, weight_cap h, ?_, terminal_node, gamma_threshold⟩
  · rw [generators, ← List.smul_sum, input_constraints.2.2, smul_zero, smul_zero,
      NormedSpace.exp_zero]
  · simpa only [Nat.cast_ofNat, gamma_eq] using (node_conditions h).2.2.2

/-- The branch with all ancillas measured zero, stopping at `r` successes.
There are `r` subtractions and zero recovery operations on this branch. -/
def zeroPath (r : ℕ) : ℝ × QState (Fin 2) :=
  (stagedStep 2 (mCoeff 2 512) (gates (1 / (r : ℝ))))^[r] (1, Ket 0)

/-- Measuring the addition flags first, then accepting a zero subtraction
bit, gives the all-zero branch at each step. -/
theorem zeroPath_eq (r : ℕ) :
    zeroPath r = run 2 (mCoeff 2 512) (gates (1 / (r : ℝ))) (Ket 0) r :=
  staged_run _ _ _ _ _

/-- The tolerance that makes (64) an equality at the fixed input. -/
def tolerance (r : ℕ) : ℝ := 5 * 40 ^ 9 / (r : ℝ) ^ 8

/-- For every sufficiently large integer `r`, the admissible tolerance of
Lemma 11 meets the printed segment rule at equality. The all-zero branch has
probability above the permitted failure probability. Its terminal error
exceeds that same tolerance in trace distance and in vector norm even after
any global rephasing. No estimate on a failed recovery is used. -/
theorem inaccurate_trajectory :
    ∃ r₀ : ℕ, 10 ^ 24 ≤ r₀ ∧ ∀ r : ℕ, r₀ ≤ r →
      let ε := tolerance r
      let path := zeroPath r
      0 < ε ∧ ε ≤ 3 * 4 * 1 / 2 ^ (4 * 2) ∧
      (2 * 3 * (5 / 3) ^ (2 - 1) * 4 * 1 : ℝ) ^ (1 + 1 / (4 * 2) : ℝ) /
        (ε / 5) ^ (1 / (4 * 2) : ℝ) = (r : ℝ) ∧
      5 * (r : ℝ) * (2 * 3 * (5 / 3) ^ (2 - 1) * 4 * 1 / (r : ℝ)) ^ (4 * 2 + 1) = ε ∧
      Real.exp (-(r : ℝ) / 13) < path.1 ∧ path.1 ≤ 1 ∧ Normalized path.2 ∧
      ε < (outerProduct path.2 - outerProduct (Ket 0)).traceNorm / 2 ∧
      ∀ z : ℂ, ε < ‖stateVector path.2 - stateVector (z • Ket 0)‖ := by
  obtain ⟨n, hn⟩ := repeated_transition (N := 512) (by decide) (5 * 40 ^ 9) (by norm_num)
  refine ⟨max (10 ^ 24) n, le_max_left _ _, fun r hr => ?_⟩
  obtain ⟨hr₁, hr₂⟩ := max_le_iff.mp hr
  obtain ⟨hε, hε', _, h₆₄, h₆₆⟩ := lemma11_parameters r hr₁
  have hr' : 104 ≤ r := le_trans (by norm_num : 104 ≤ (10 : ℕ) ^ 24) hr₁
  obtain ⟨h₁, h₂⟩ := hn r hr₂
  obtain ⟨hp, hψ, hbad, hvec⟩ := path_violation (1/r) r hr' _ hε.le h₁ h₂
  have hu := (circuit_unitary (1 / (r : ℝ))).2
  have hm := (run_valid 2 (mCoeff 2 512) _ hu (Ket 0) (normalized_ket 0) r).1.2
  dsimp only
  rw [zeroPath_eq]
  refine ⟨hε, hε', h₆₄, h₆₆, hp, hm, hψ, ?_, hvec⟩
  rw [trace_distance_zero _ hψ]
  exact hbad

/-- Any finite completion of the experiment containing the all-zero record
with its Born mass and its actual terminal state inherits the violation when
conditioned on a set of histories containing that record. In particular,
histories with no addition error contain it. The other branches may have
arbitrary outputs. This is a statement about sampled terminal states. -/
theorem conditioned_trajectory :
    ∃ r₀ : ℕ, 10 ^ 24 ≤ r₀ ∧ ∀ r : ℕ, r₀ ≤ r →
      ∀ (Ω : Type) [Fintype Ω] (p : FinDist Ω) (y : Ω → QState (Fin 2))
        (path kept : Finset Ω), path ⊆ kept →
        (∑ ω ∈ path, p.prob ω) = (zeroPath r).1 →
        (∀ ω ∈ path, y ω = (zeroPath r).2) →
        let bad := kept.filter (fun ω => tolerance r <
          (outerProduct (y ω) - outerProduct (Ket 0)).traceNorm / 2)
        0 < (∑ ω ∈ kept, p.prob ω) ∧
        Real.exp (-(r : ℝ) / 13) < (∑ ω ∈ bad, p.prob ω) / (∑ ω ∈ kept, p.prob ω) ∧
        (∑ ω ∈ bad, p.prob ω) / (∑ ω ∈ kept, p.prob ω) ≤ 1 := by
  obtain ⟨n, hn, h⟩ := inaccurate_trajectory
  refine ⟨n, hn, fun r hr Ω _ p y path kept hpk hm hy => ?_⟩
  obtain ⟨_, _, _, _, hprob, _, _, hbad, _⟩ := h r hr
  intro bad
  have hpb : path ⊆ bad := by
    intro ω hω
    exact Finset.mem_filter.mpr ⟨hpk hω, by rw [hy ω hω]; exact hbad⟩
  exact condition_on_superset p path kept bad hpk hpb (Finset.filter_subset _ _)
    (Real.exp_pos _).le (hprob.trans_eq hm.symm)

/-! ## Arbitrary finite continuations after the first failed attempt -/

namespace FirstFailure

open Qatlib.Papers.HamLCUSim12.Multiproduct.Theorem3Signed

/-- The joint weight and conditional state after `m` successes, using the
fixed segment duration `1/r` throughout the prefix. -/
def prior (r m : ℕ) : ℝ × QState (Fin 2) :=
  run 2 (mCoeff 2 512) (gates (1 / (r : ℝ))) (Ket 0) m

/-- After the prefix, `false` denotes addition failure. The outcome `true`
means the additions passed and the subtraction failed on this attempt. -/
def failureAt (r m : ℕ) (b : Bool) : ℝ :=
  if b then Readout.jointProbability 2 (mCoeff 2 512) (gates (1 / (r : ℝ))) (prior r m).2
  else Readout.additionFailure 2 (mCoeff 2 512) (gates (1 / (r : ℝ))) (prior r m).2

/-- Every prefix has nonnegative mass and every positive-mass prefix
has a normalized system state. -/
theorem valid (r m : ℕ) :
    0 ≤ (prior r m).1 ∧ (0 < (prior r m).1 → Normalized (prior r m).2) := by
  have h := run_valid 2 (mCoeff 2 512) (gates (1 / (r : ℝ)))
    (circuit_unitary _).2 (Ket 0) (normalized_ket 0) m
  exact ⟨h.1.1, h.2.1⟩

/-- The decrease in prefix weight is the total mass of histories whose
first failure occurs on the next attempt, split by the two readout events. -/
theorem decrement (r m : ℕ) :
    (prior r m).1 * failureAt r m true + (prior r m).1 * failureAt r m false =
      (prior r m).1 - (prior r (m + 1)).1 := by
  let t := 1 / (r : ℝ)
  let φ := cwOutputCorrected 2 (mCoeff 2 512) (gates t) (prior r m).2
  have hsucc : (prior r (m + 1)).1 =
      (prior r m).1 * ∑ x, ‖φ (cwZero 2, x)‖^2 := by
    simp only [prior, run, readout, MeasureProb, Finset.sum_product, Finset.sum_singleton]
    rfl
  rw [hsucc]
  rcases (valid r m).1.eq_or_lt with hz | hp
  · rw [← hz, zero_mul, zero_mul, zero_mul]
    ring
  obtain ⟨_, hc, hpos, hneg⟩ := weight_data
  have hf : failureAt r m false + failureAt r m true =
      1 - ∑ x, ‖φ (cwZero 2, x)‖^2 := by
    exact (Readout.failure_split 2 (mCoeff 2 512) (gates t) (prior r m).2).symm.trans
      (cwFailureProbCorrected_complement 2 (mCoeff 2 512) (gates t) (circuit_unitary t).1
        hc hpos hneg _ ((valid r m).2 hp))
  rw [← mul_add, add_comm (failureAt r m true), hf]
  ring

variable {Ω : Type} [Fintype Ω] {r : ℕ}

/-- A record stores the first failure time, its kind and a sample from
the subsequent execution law. The outcome `none` means the first `r`
attempts all succeeded. -/
def mass (laws : Fin r → Bool → FinDist Ω) : Option (Fin r × Bool × Ω) → ℝ
  | none => (prior r r).1
  | some (i, b, x) => (prior r i).1 * failureAt r i b * (laws i b).prob x

/-- Every record has nonnegative mass for any finite continuation laws. -/
theorem mass_nonneg (laws : Fin r → Bool → FinDist Ω) (x : Option (Fin r × Bool × Ω)) :
    0 ≤ mass laws x := by
  rcases x with _ | ⟨i, b, x⟩
  · exact (valid r r).1
  have h : 0 ≤ failureAt r i b := by
    unfold failureAt
    split
    · unfold Readout.jointProbability
      exact measureProb_nonneg _ _
    · unfold Readout.additionFailure
      exact measureProb_nonneg _ _
  exact mul_nonneg (mul_nonneg (valid r i).1 h) ((laws i b).nonneg x)

/-- Telescoping over the first failure times gives total mass one,
including the path without a failed attempt. -/
theorem total (laws : Fin r → Bool → FinDist Ω) : ∑ y, mass laws y = 1 := by
  have hsum (i : Fin r) (b : Bool) : (∑ x, mass laws (some (i, b, x))) =
      (prior r i).1 * failureAt r i b := by
    simp only [mass, ← Finset.mul_sum, (laws i b).sum_one, mul_one]
  have hi (i : Fin r) : (∑ p : Bool × Ω, mass laws (some (i, p))) =
      (prior r i).1 - (prior r (i.val + 1)).1 := by
    rw [Fintype.sum_prod_type, Fintype.sum_bool, hsum, hsum, decrement]
  rw [Fintype.sum_option, Fintype.sum_prod_type]
  simp_rw [hi]
  rw [Fin.sum_univ_eq_sum_range (fun m => (prior r m).1 - (prior r (m + 1)).1),
    Finset.sum_range_sub' (fun m => (prior r m).1), mass]
  change (prior r r).1 + (1 - (prior r r).1) = 1
  ring

/-- The distribution of records for the chosen continuation at each first failure. -/
def completed (laws : Fin r → Bool → FinDist Ω) : FinDist (Option (Fin r × Bool × Ω)) :=
  ⟨mass laws, mass_nonneg laws, total laws⟩

/-- A failed addition precludes the conditioning event. After a first
subtraction failure, accept precisely when the continuation says so. -/
def kept (noFurtherAdditionError : Fin r → Ω → Bool) : Finset (Option (Fin r × Bool × Ω)) :=
  Finset.univ.filter fun p => (match p with
    | none => true
    | some (i, b, x) => b && noFurtherAdditionError i x) = true

/-- Retain the measured terminal state on the all-zero path. Allow any
output on the other paths. -/
def finalState (y : Fin r → Bool → Ω → QState (Fin 2)) :
    Option (Fin r × Bool × Ω) → QState (Fin 2)
  | none => (zeroPath r).2
  | some (i, b, x) => y i b x

/-- For every finite continuation after a first failure, the probability
of an inaccurate sampled output conditioned on no addition error exceeds
the failure allowance in Lemma 11. The output and any further addition
errors may depend on the first failure and the continuation record. -/
theorem sampled_violation :
    ∃ r₀ : ℕ, 10 ^ 24 ≤ r₀ ∧ ∀ r : ℕ, r₀ ≤ r →
      ∀ (Ω : Type) [Fintype Ω] (laws : Fin r → Bool → FinDist Ω)
        (noFurtherAdditionError : Fin r → Ω → Bool) (y : Fin r → Bool → Ω → QState (Fin 2)),
      let p := completed laws
      let E := kept noFurtherAdditionError
      let B := E.filter fun ω => tolerance r <
        (outerProduct (finalState y ω) - outerProduct (Ket 0)).traceNorm / 2
      0 < (∑ ω ∈ E, p.prob ω) ∧ Real.exp (-(r : ℝ) / 13) <
        (∑ ω ∈ B, p.prob ω) / (∑ ω ∈ E, p.prob ω) ∧
        (∑ ω ∈ B, p.prob ω) / (∑ ω ∈ E, p.prob ω) ≤ 1 := by
  obtain ⟨n, hn, h⟩ := conditioned_trajectory
  refine ⟨n, hn, ?_⟩
  intro r hr Ω _ laws noAdd y
  classical
  apply h r hr _ (completed laws) (finalState y) {none} (kept noAdd)
  · simp [kept]
  · rw [Finset.sum_singleton, zeroPath_eq]
    rfl
  · intro ω hω
    rw [Finset.mem_singleton.mp hω]
    rfl

end FirstFailure

end Qatlib.Papers.HamLCUSim12.FullSimulation.SuccessfulPath
