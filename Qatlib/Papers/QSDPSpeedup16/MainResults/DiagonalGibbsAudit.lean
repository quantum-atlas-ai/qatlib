/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Optimization.Semidefinite.SdpDuality.ConeSeparation.SdpRunMacros
public import Qatlib.Concepts.Optimization.Semidefinite.SdpDuality.ConeSeparation.MeasurementStatistics
public import Qatlib.Concepts.Information.Channels.ChannelTheory.Naimark.UnitaryReadout
public import Qatlib.Concepts.Search.Amplitude.MonteCarloMean.FinDistBounds.OneShotChebyshev

@[expose] public section

/-!
# Joint diagonal Gibbs audit of SDP round responses

Source: Brandão and Svore, arXiv:1609.05537v5, Algorithm 3 and Lemmas 12–13.
For diagonal observables, one computational-basis observation of a Gibbs
iterate gives the value of every diagonal observable on that label. For a
fixed proposed response history, the same fresh observations estimate the
weighted payoff used to accept each response. This gives a joint
probability guarantee for the round contracts and a preparation count.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

noncomputable section

open Matrix
open scoped BigOperators Classical
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.MatrixWeights.WeightsCore
open Qatlib.Concepts.SdpDuality.ConeSeparation
open Qatlib.Concepts.ChannelTheory.Naimark.UnitaryReadout
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.ProbabilityCore.Concentration
open Qatlib.Concepts.ProbabilityCore.Concentration.ProbabilityInterfaces

namespace Qatlib.Papers.QSDPSpeedup16.MainResults

variable {D m T N : ℕ}

/-- The observable whose real eigenvalues are the supplied basis values. -/
def diagonalObservable (a : Fin D → ℝ) : Operator D :=
  Matrix.diagonal fun x => (a x : ℂ)

private theorem diagonal_observable_hermitian (a : Fin D → ℝ) : (diagonalObservable a).IsHermitian :=
  Matrix.isHermitian_diagonal_iff.mpr (by intro x; simp [IsSelfAdjoint])

/-- The Gibbs iterate on the actual SDP payoff history before the indicated round. -/
def diagonalRoundState (a : Fin m → Fin D → ℝ) (c : Fin D → ℝ)
    (y : ℕ → Fin m → ℝ) (α η : ℝ) (t : ℕ) : Operator D :=
  mmwState D (sdpDualPayoff D m (fun i => diagonalObservable (a i)) (diagonalObservable c) α y) η t

/-- Normalization of the actual Gibbs history gives a density operator at every round. -/
theorem diagonal_round_density (a : Fin m → Fin D → ℝ) (c : Fin D → ℝ)
    (y : ℕ → Fin m → ℝ) (α η : ℝ) (hD : 0 < D) (t : ℕ) :
    IsDensityOperator (diagonalRoundState a c y α η t) := by
  unfold diagonalRoundState
  refine (matrix_mw_actual_gibbs_iterates_density D _ η t hD ?_).2
  intro s
  have hsum : (∑ i, y s i • diagonalObservable (a i)).IsHermitian :=
    isSelfAdjoint_sum _ fun i _ => (diagonal_observable_hermitian (a i)).smul (by simp [IsSelfAdjoint])
  exact ((hsum.sub (diagonal_observable_hermitian c)).add
    ((Matrix.isHermitian_one : (1 : Operator D).IsHermitian).smul
      (by simp [IsSelfAdjoint]))).smul (by simp [IsSelfAdjoint])

private theorem basis_law_probability (ρ : Operator D) (hρ : IsDensityOperator ρ) (x : Fin D) :
    (povmLaw (basisPOVM (Fin D)) ρ hρ).prob x = (ρ x x).re := by
  rw [povmLaw_prob]
  change (Matrix.trace ((MState.pure (_root_.Ket.basis x)).m * ρ)).re = _
  simp [Matrix.trace, Matrix.mul_apply, MState.pure_apply, _root_.Ket.basis, _root_.Ket.coe_fun_eq]

/-- A basis shot on a density operator estimates every real diagonal observable without bias. -/
theorem basis_diagonal_expectation (ρ : Operator D) (hρ : IsDensityOperator ρ) (f : Fin D → ℝ) :
    (povmLaw (basisPOVM (Fin D)) ρ hρ).expect f =
      (Matrix.trace (diagonalObservable f * ρ)).re := by
  simp only [FinDist.expect, basis_law_probability, diagonalObservable, Matrix.trace,
    Matrix.diag_apply, Matrix.diagonal_mul, Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]
  exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)

/-- One observed label suffices to evaluate the weighted payoff for the proposed response. -/
def diagonalPayoff (a : Fin m → Fin D → ℝ) (c : Fin D → ℝ)
    (z : Fin m → ℝ) (x : Fin D) : ℝ :=
  (∑ i, z i * a i x) - c x

/-- The scalar Gibbs exponent of a basis label for the actual SDP history. -/
def diagonalGibbsExponent (a : Fin m → Fin D → ℝ) (c : Fin D → ℝ)
    (y : ℕ → Fin m → ℝ) (α η : ℝ) (t : ℕ) (x : Fin D) : ℝ :=
  -η * ∑ s ∈ Finset.range t, (4 * α)⁻¹ * (diagonalPayoff a c (y s) x + 2 * α)

private theorem diagonal_sdp_payoff (a : Fin m → Fin D → ℝ) (c : Fin D → ℝ)
    (y : ℕ → Fin m → ℝ) (α : ℝ) (s : ℕ) :
    sdpDualPayoff D m (fun i => diagonalObservable (a i)) (diagonalObservable c) α y s =
      diagonalObservable (fun x => (4 * α)⁻¹ * (diagonalPayoff a c (y s) x + 2 * α)) := by
  ext x z
  by_cases hx : x = z
  · subst z
    simp [sdpDualPayoff, diagonalObservable, diagonalPayoff, Matrix.sum_apply, Complex.real_smul]
    ring
  · simp [sdpDualPayoff, diagonalObservable, Matrix.diagonal_apply_ne _ hx, Matrix.sum_apply,
      Matrix.one_apply_ne hx]

/-- The actual Gibbs shot has the normalized scalar exponential law on basis labels. -/
theorem diagonal_gibbs_shot_probability (a : Fin m → Fin D → ℝ) (c : Fin D → ℝ)
    (y : ℕ → Fin m → ℝ) (α η : ℝ) (hD : 0 < D) (t : ℕ) (x : Fin D) :
    (povmLaw (basisPOVM (Fin D)) (diagonalRoundState a c y α η t)
      (diagonal_round_density a c y α η hD t)).prob x =
      Real.exp (diagonalGibbsExponent a c y α η t x) /
        (∑ z, Real.exp (diagonalGibbsExponent a c y α η t z)) := by
  have hdiag :
      -η • (∑ s ∈ Finset.range t,
        sdpDualPayoff D m (fun i => diagonalObservable (a i)) (diagonalObservable c) α y s) =
      diagonalObservable (diagonalGibbsExponent a c y α η t) := by
    simp_rw [diagonal_sdp_payoff]
    ext i j
    by_cases hi : i = j
    · subst j
      simp [diagonalGibbsExponent, diagonalObservable, Matrix.sum_apply, Complex.real_smul]
    · simp [diagonalObservable, Matrix.diagonal_apply_ne _ hi, Matrix.sum_apply]
  rw [basis_law_probability, diagonalRoundState, mmwState, mmwWeight, hdiag]
  simp only [diagonalObservable, Matrix.exp_diagonal, Pi.exp_def, ← Complex.exp_eq_exp_ℂ,
    ← Complex.ofReal_exp, Matrix.trace_diagonal, ← Complex.ofReal_sum, Complex.ofReal_re,
    Matrix.smul_apply, Matrix.diagonal_apply_eq, ← Complex.ofReal_inv, smul_eq_mul,
    ← Complex.ofReal_mul, div_eq_inv_mul]

private theorem diagonal_payoff_expectation (ρ : Operator D) (hρ : IsDensityOperator ρ)
    (a : Fin m → Fin D → ℝ) (c : Fin D → ℝ) (z : Fin m → ℝ) :
    (povmLaw (basisPOVM (Fin D)) ρ hρ).expect (diagonalPayoff a c z) =
      (∑ i, z i * (Matrix.trace (diagonalObservable (a i) * ρ)).re) -
        (Matrix.trace (diagonalObservable c * ρ)).re := by
  simp only [← basis_diagonal_expectation ρ hρ]
  simp only [FinDist.expect, diagonalPayoff, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin D))) (t := (Finset.univ : Finset (Fin m)))]
  apply congrArg (fun v => v - ∑ x, (povmLaw (basisPOVM (Fin D)) ρ hρ).prob x * c x)
  refine Finset.sum_congr rfl fun i _ => ?_
  exact Finset.sum_congr rfl (fun _ _ => by ring)

/-- Fresh independent records for the indicated fixed Gibbs history, using N copies per round. -/
def diagonalAuditLaw (a : Fin m → Fin D → ℝ) (c : Fin D → ℝ)
    (y : ℕ → Fin m → ℝ) (α η : ℝ) (hD : 0 < D) (T N : ℕ) :
    FinDist (Fin T → Fin N → Fin D) :=
  independent fun t : Fin T => independent fun _ : Fin N =>
    povmLaw (basisPOVM (Fin D)) (diagonalRoundState a c y α η t)
      (diagonal_round_density a c y α η hD t)

/-- The arithmetic mean of a payoff evaluated on the round's measured labels. -/
def diagonalPayoffEstimate (f : Fin D → ℝ) (record : Fin N → Fin D) : ℝ :=
  weightedSum (fun _ : Fin N => (N : ℝ)⁻¹) (fun _ => f) record

private theorem estimator_hoeffding (p : FinDist (Fin D)) (f : Fin D → ℝ)
    (N : ℕ) (hN : 0 < N) (B u : ℝ) (hB : 0 < B) (hu : 0 < u) (hf : ∀ x, |f x| ≤ B) :
    eventMass (independent (fun _ : Fin N => p))
      (fun record => u < |diagonalPayoffEstimate f record - p.expect f|) ≤
        2 * Real.exp (-(N : ℝ) * u^2 / (2 * B^2)) := by
  let w : Fin N → ℝ := fun _ => (N : ℝ)⁻¹
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have hmean : (independent (fun _ : Fin N => p)).expect
      (weightedSum w (fun _ => f)) = p.expect f := by
    rw [ProbabilityInterfaces.independent_weighted_expectation]
    simp only [w, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have hden : (∑ j : Fin N, (w j)^2 * (B - (-B))^2) = 4 * B^2 / (N : ℝ) := by
    simp only [w, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
    ring
  have h := independent_weighted_hoeffding (fun _ : Fin N => p) w (fun _ => f)
    (fun _ => -B) (fun _ => B) u (fun _ => by linarith)
    (fun _ x => abs_le.mp (hf x)) hu (by rw [hden]; positivity)
  rw [hmean, hden] at h
  have hexp : -2 * u^2 / (4 * B^2 / (N : ℝ)) = -(N : ℝ) * u^2 / (2 * B^2) := by
    field_simp
    ring
  rw [hexp] at h
  exact (eventMass_mono _ _ _ (fun _ hr => hr.le)).trans h

private theorem event_mass_expect_indicator {X : Type} [Fintype X]
    (p : FinDist X) (E : X → Prop) :
    eventMass p E = p.expect (fun x => if E x then 1 else 0) := by
  simp only [eventMass, FinDist.expect, Finset.sum_filter, mul_ite, mul_one, mul_zero]

private theorem independent_event_coord {X J : Type} [Fintype X] [DecidableEq X]
    [Fintype J] [DecidableEq J] (p : J → FinDist X) (j : J) (E : X → Prop) :
    eventMass (independent p) (fun ω => E (ω j)) = eventMass (p j) E := by
  simp only [event_mass_expect_indicator]
  exact independent_expect_coord p j (fun x => if E x then 1 else 0)

private theorem event_mass_finite_union {X J : Type} [Fintype X] [DecidableEq J]
    (p : FinDist X) (E : J → X → Prop) (S : Finset J) :
    eventMass p (fun ω => ∃ j ∈ S, E j ω) ≤ ∑ j ∈ S, eventMass p (E j) := by
  induction S using Finset.induction_on with
  | empty => simp [eventMass]
  | insert j S hj ih =>
    classical
    have he : (fun ω => ∃ i ∈ insert j S, E i ω) =
        fun ω => E j ω ∨ (∃ i ∈ S, E i ω) := by
      funext ω
      apply propext
      constructor
      · rintro ⟨i, hi, hE⟩
        rcases Finset.mem_insert.mp hi with rfl | hi
        · exact Or.inl hE
        · exact Or.inr ⟨i, hi, hE⟩
      · rintro (hE | ⟨i, hi, hE⟩)
        · exact ⟨j, Finset.mem_insert_self _ _, hE⟩
        · exact ⟨i, Finset.mem_insert_of_mem hi, hE⟩
    rw [Finset.sum_insert hj]
    convert (eventMass_or_le p (E j) (fun ω => ∃ i ∈ S, E i ω)).trans
      (add_le_add_right ih (eventMass p (E j))) using 1
    simp only [he]

/-- The exact payoff tested by the SDP round oracle, evaluated on its current Gibbs state. -/
def diagonalExactPayoff (a : Fin m → Fin D → ℝ) (c : Fin D → ℝ) (y : ℕ → Fin m → ℝ)
    (α η : ℝ) (t : ℕ) : ℝ :=
  let ρ := diagonalRoundState a c y α η t
  (∑ i, y t i * (Matrix.trace (diagonalObservable (a i) * ρ)).re) -
    (Matrix.trace (diagonalObservable c * ρ)).re

/-- Joint finite-horizon round verification for diagonal SDP inputs and a fixed proposed
history. On one event of the stated mass, every acceptance at the sample threshold is sound,
and every response with nonnegative exact payoff is accepted. -/
theorem diagonal_audit_round_contracts (a : Fin m → Fin D → ℝ) (c : Fin D → ℝ)
    (b : Fin m → ℝ) (y : ℕ → Fin m → ℝ) (α η ε : ℝ) (hD : 0 < D) (hN : 0 < N)
    (hα : 0 < α) (hε : 0 < ε) (ha : ∀ i x, |a i x| ≤ 1) (hc : ∀ x, |c x| ≤ 1)
    (hb : ∀ i, 1 ≤ b i)
    (hy : ∀ t : Fin T, (∀ i, 0 ≤ y t i) ∧ ∑ i, b i * y t i ≤ α) :
    let p := diagonalAuditLaw a c y α η hD T N
    let B := α + 1
    let u := α * ε
    1 - (T : ℝ) * (2 * Real.exp (-(N : ℝ) * u^2 / (2 * B^2))) ≤
      eventMass p (fun ω => ∀ t : Fin T,
        let estimate := diagonalPayoffEstimate (diagonalPayoff a c (y t)) (ω t)
        (-u ≤ estimate → SdpRoundOracleContract D m (fun i => diagonalObservable (a i))
          (diagonalObservable c) b α ε η y t) ∧
        (0 ≤ diagonalExactPayoff a c y α η t → -u ≤ estimate)) := by
  dsimp only
  let p := diagonalAuditLaw a c y α η hD T N
  let u := α * ε
  let B := α + 1
  let q := 2 * Real.exp (-(N : ℝ) * u^2 / (2 * B^2))
  let err (t : Fin T) (ω : Fin T → Fin N → Fin D) :=
    u < |diagonalPayoffEstimate (diagonalPayoff a c (y t)) (ω t) - diagonalExactPayoff a c y α η t|
  have hsingle (t : Fin T) : eventMass p (err t) ≤ q := by
    let ρ := diagonalRoundState a c y α η t
    let hρ := diagonal_round_density a c y α η hD t
    let r := povmLaw (basisPOVM (Fin D)) ρ hρ
    let f := diagonalPayoff a c (y t)
    have hmean : r.expect f = diagonalExactPayoff a c y α η t :=
      diagonal_payoff_expectation ρ hρ a c (y t)
    have hB (x : Fin D) : |f x| ≤ B := by
      have hyb : (∑ i, y t i) ≤ α :=
        (Finset.sum_le_sum (fun i _ =>
          show y t i ≤ b i * y t i from le_mul_of_one_le_left ((hy t).1 i) (hb i))).trans (hy t).2
      calc
        _ ≤ |∑ i, y t i * a i x| + |c x| := abs_sub _ _
        _ ≤ (∑ i, |y t i * a i x|) + 1 :=
          add_le_add (Finset.abs_sum_le_sum_abs _ _) (hc x)
        _ ≤ _ := by
          apply add_le_add_left _ 1
          apply le_trans _ hyb
          apply Finset.sum_le_sum
          intro i _
          rw [abs_mul, abs_of_nonneg ((hy t).1 i)]
          exact mul_le_of_le_one_right ((hy t).1 i) (ha i x)
    have hcoord := independent_event_coord
      (fun j : Fin T => independent fun _ : Fin N =>
        povmLaw (basisPOVM (Fin D)) (diagonalRoundState a c y α η j)
          (diagonal_round_density a c y α η hD j)) t
      (fun rec => u < |diagonalPayoffEstimate f rec - diagonalExactPayoff a c y α η t|)
    change eventMass p (err t) = eventMass (independent (fun _ : Fin N => r))
      (fun rec => u < |diagonalPayoffEstimate f rec - diagonalExactPayoff a c y α η t|) at hcoord
    rw [hcoord, ← hmean]
    exact estimator_hoeffding r f N hN B u (by dsimp [B]; linarith) (mul_pos hα hε) hB
  have hbad : eventMass p (fun ω => ∃ t : Fin T, err t ω) ≤ (T : ℝ) * q := by
    have h := (event_mass_finite_union p err (Finset.univ : Finset (Fin T))).trans
      (Finset.sum_le_sum (fun t _ => hsingle t))
    simpa only [Finset.mem_univ, true_and, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] using h
  have hcomp := eventMass_compl p (fun ω => ∃ t : Fin T, err t ω)
  have hgood : 1 - (T : ℝ) * q ≤ eventMass p (fun ω => ¬ ∃ t : Fin T, err t ω) := by linarith
  refine hgood.trans (eventMass_mono _ _ _ ?_)
  intro ω hω t
  have hnot : ¬ err t ω := fun ht => hω ⟨t, ht⟩
  have ht := abs_le.mp (le_of_not_gt hnot)
  constructor
  · intro haccept
    refine ⟨(hy t).1, (hy t).2, ?_⟩
    unfold diagonalExactPayoff diagonalRoundState at ht
    linarith [ht.2]
  · intro hmargin
    linarith [ht.1]

/-- A sample count satisfying this inequality makes the finite-round failure budget at most ξ. -/
theorem diagonal_audit_failure_le (T N : ℕ) (B u ξ : ℝ)
    (hT : 0 < T) (hB : 0 < B) (hξ : 0 < ξ)
    (hsamples : 2 * B^2 * Real.log (2 * (T : ℝ) / ξ) ≤ (N : ℝ) * u^2) :
    (T : ℝ) * (2 * Real.exp (-(N : ℝ) * u^2 / (2 * B^2))) ≤ ξ := by
  have hTr : (0 : ℝ) < T := by exact_mod_cast hT
  have hexp : -(N : ℝ) * u^2 / (2 * B^2) ≤ -Real.log (2 * (T : ℝ) / ξ) := by
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * B^2)).2
    linarith
  calc
    _ ≤ (T : ℝ) * (2 * Real.exp (-Real.log (2 * (T : ℝ) / ξ))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) (by norm_num))
        hTr.le
    _ = _ := by
      rw [Real.exp_neg, Real.exp_log (by positivity : (0 : ℝ) < 2 * (T : ℝ) / ξ)]
      field_simp

/-- One shot for each round and copy index, in round-major order. -/
def diagonalAuditShots (T N : ℕ) : List (Fin T × Fin N) :=
  (List.ofFn fun t => List.ofFn fun i => (t, i)).flatten

/-- The audit uses T·N Gibbs preparations and the same number of basis measurements, one of
each per shot. -/
theorem diagonal_audit_shot_count (T N : ℕ) : (diagonalAuditShots T N).length = T * N := by
  simp [diagonalAuditShots, List.length_flatten, List.map_ofFn, List.sum_ofFn]

end Qatlib.Papers.QSDPSpeedup16.MainResults
