/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdversarySrch07.AdversarySdp.OddCertificate
public import Qatlib.Papers.AdversarySrch07.AdversarySdp.SingletonValue
public import Qatlib.Papers.AdversarySrch07.AdversarySdp.ToeplitzPairing
public import Qatlib.Foundations.Optimization.Semidefinite.SdpDuality.ConeSeparation.TraceContraction

@[expose] public section

/-!
# Ordered-search primal and dual objective bounds

[ChildsLee2008], §§4–5, gives two semidefinite programs for real symmetric Toeplitz
weights. For nonnegative weights every feasible positive semidefinite dual matrix
bounds the primal objective by its trace. For signed weights the dual uses the
difference of two positive semidefinite matrices and charges the sum of their traces.
-/

set_option autoImplicit false

open scoped BigOperators Matrix.Norms.L2Operator
open Matrix
open Qatlib.Papers.AdversarySrch07.AdversarySdp
open Qatlib.Papers.AdversarySrch07.MainResults
open Qatlib.Papers.AdversarySrch07.MainResults.OptimalBound
open Qatlib.Papers.AdversarySrch07.MainResults.XiSequence
open Qatlib.Foundations.SdpDuality.ConeSeparation

namespace Qatlib.Papers.AdversarySrch07.AdversarySdp

/-- Feasibility in (P). Only the weights with indices between one and the input size
occur in the Toeplitz matrix or the objective. -/
def PrimalFeasible (n : ℕ) (γ : ℕ → ℝ) : Prop :=
  (∀ i, 0 < i → i ≤ n → 0 ≤ γ i) ∧ ‖toeplitz n γ‖ ≤ 1

/-- Feasibility in (D), including the zeroth upper diagonal. -/
def DualFeasible {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  P.PosSemidef ∧ ∀ i < n, 1 ≤ diagSum P i

/-- The matrix associated to arbitrary real Toeplitz weights is Hermitian. -/
theorem toeplitz_hermitian (n : ℕ) (γ : ℕ → ℝ) : (toeplitz n γ).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  simp only [toeplitz, star_trivial]
  rw [show ((i.val : ℤ) - (j.val : ℤ)) = -(((j.val : ℤ) - (i.val : ℤ))) by ring,
    Int.natAbs_neg]

/-- Every feasible dual point for (D) bounds the objective of every feasible
nonnegative point for (P), including weights that vanish. -/
theorem nonnegative_weak_duality {n : ℕ} (hn : 0 < n) {γ : ℕ → ℝ}
    (hγ : PrimalFeasible n γ) {P : Matrix (Fin n) (Fin n) ℝ} (hP : DualFeasible P) :
    objective n γ ≤ P.trace := by
  have hdiag : γ n ≤ γ n * diagSum P 0 := by
    simpa using mul_le_mul_of_nonneg_left (hP.2 0 hn) (hγ.1 n hn le_rfl)
  have hsum : ∑ i ∈ Finset.range (n - 1), γ (i + 1) ≤
      ∑ i ∈ Finset.range (n - 1), γ (i + 1) * diagSum P (n - (i + 1)) := by
    apply Finset.sum_le_sum
    intro i hi
    have hi' := Finset.mem_range.mp hi
    simpa using mul_le_mul_of_nonneg_left (hP.2 (n - (i + 1)) (by omega))
      (hγ.1 (i + 1) (by omega) (by omega))
  calc
    objective n γ ≤ (toeplitz n γ * P).trace := by
      rw [trace_toeplitz_pairing n hn γ P hP.1.1.isSymm, objective]
      linarith
    _ ≤ |(toeplitz n γ * P).trace| := le_abs_self _
    _ ≤ P.trace := abs_trace_mul_le_of_opNorm_le_one _ _ (toeplitz_hermitian n γ) hγ.2 hP.1

/-- For signed weights, a positive semidefinite pair whose difference has all upper
diagonal sums equal to one bounds the objective in (P±). -/
theorem signed_weak_duality {n : ℕ} (hn : 0 < n) {γ : ℕ → ℝ}
    (hγ : ‖toeplitz n γ‖ ≤ 1) {P Q : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosSemidef) (hQ : Q.PosSemidef) (hd : ∀ i < n, diagSum (P - Q) i = 1) :
    objective n γ ≤ (P + Q).trace := by
  have heq : (toeplitz n γ * (P - Q)).trace = objective n γ := by
    rw [trace_toeplitz_pairing n hn γ (P - Q) (hP.1.isSymm.sub hQ.1.isSymm),
      hd 0 hn, mul_one, objective]
    congr 2
    apply Finset.sum_congr rfl
    intro i hi
    rw [hd (n - (i + 1)) (by omega), mul_one]
  have hp := (abs_le.mp (abs_trace_mul_le_of_opNorm_le_one _ _ (toeplitz_hermitian n γ) hγ hP)).2
  have hq := (abs_le.mp (abs_trace_mul_le_of_opNorm_le_one _ _ (toeplitz_hermitian n γ) hγ hQ)).1
  rw [Matrix.mul_sub, Matrix.trace_sub] at heq
  rw [Matrix.trace_add]
  linarith

/-- The attainable objectives of the nonnegative primal at size `n`. -/
def primalValues (n : ℕ) : Set ℝ :=
  {z | ∃ γ, PrimalFeasible n γ ∧ objective n γ = z}

/-- The attainable traces of feasible positive semidefinite dual points at size `n`. -/
def dualValues (n : ℕ) : Set ℝ :=
  {z | ∃ P : Matrix (Fin n) (Fin n) ℝ, DualFeasible P ∧ P.trace = z}

private theorem optimal_of_matching {n : ℕ} (hn : 0 < n) {γ : ℕ → ℝ}
    {P : Matrix (Fin n) (Fin n) ℝ} (hp : PrimalFeasible n γ) (hd : DualFeasible P)
    (matchValue : P.trace = objective n γ) :
    IsGreatest (primalValues n) (objective n γ) ∧ IsLeast (dualValues n) (objective n γ) := by
  constructor
  · refine ⟨⟨γ, hp, rfl⟩, ?_⟩
    rintro _ ⟨γ', hp', rfl⟩
    exact (nonnegative_weak_duality hn hp' hd).trans_eq matchValue
  · refine ⟨⟨P, hd, matchValue⟩, ?_⟩
    rintro _ ⟨P', hd', rfl⟩
    exact nonnegative_weak_duality hn hp hd'

/-- For even size the optimal primal and dual values of the concrete programs of §4
are both twice the sum of the first `m` squared coefficients. -/
theorem optimal_value_even (m : ℕ) (hm : 0 < m) :
    let value := 2 * ∑ i ∈ Finset.range m, xi i ^ 2
    IsGreatest (primalValues (2*m)) value ∧ IsLeast (dualValues (2*m)) value := by
  obtain ⟨hγ, hnorm, hpsd, hdiag, ht, _⟩ := sdp_certificate_even m hm
  have opt := optimal_of_matching (by omega : 0 < 2*m) (γ := gammaEven m)
    (P := outerVec (uEven m)) ⟨fun i _ _ => hγ i, hnorm⟩ ⟨hpsd, hdiag⟩ ht
  simpa only [objective_gammaEven, AM_zero] using opt

/-- For odd size greater than one the two concrete programs attain the even-size
value plus the square of the middle coefficient. -/
private theorem optimal_value_odd_of_pos (m : ℕ) (hm : 0 < m) :
    let value := 2 * (∑ i ∈ Finset.range m, xi i ^ 2) + xi m ^ 2
    IsGreatest (primalValues (2*m+1)) value ∧ IsLeast (dualValues (2*m+1)) value := by
  obtain ⟨hγ, hnorm, hpsd, hdiag, ht, _⟩ := source_theorem_one_odd_certificate m hm
  have opt := optimal_of_matching (by omega : 0 < 2*m+1) (γ := gammaOdd m)
    (P := outerVec (uOdd m)) ⟨fun i _ _ => hγ i, hnorm⟩ ⟨hpsd, hdiag⟩ ht
  have value : objective (2*m+1) (gammaOdd m) =
      2 * (∑ i ∈ Finset.range m, xi i ^ 2) + xi m ^ 2 := by
    rw [objective_gammaOdd m hm, AM_zero, AM_zero, Finset.sum_range_succ]
    ring
  simpa only [value] using opt

/-- The odd-size programs attain the value in Theorem 1 for every natural `m`,
using a separate primal witness at size one. -/
theorem optimal_value_odd (m : ℕ) :
    let value := 2 * (∑ i ∈ Finset.range m, xi i ^ 2) + xi m ^ 2
    IsGreatest (primalValues (2*m+1)) value ∧ IsLeast (dualValues (2*m+1)) value := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · obtain ⟨hγ, hn, hg⟩ := singleton_primal_certificate
    obtain ⟨hp, hd, ht⟩ := singleton_dual_certificate
    have opt := optimal_of_matching (by decide : 0 < 1) (γ := singletonPrimalWeights)
      (P := 1) ⟨hγ, hn⟩ ⟨hp, hd⟩ (ht.trans hg.symm)
    simpa only [Nat.mul_zero, Nat.zero_add, singleton_odd_value_formula, hg] using opt
  · exact optimal_value_odd_of_pos m hm

end Qatlib.Papers.AdversarySrch07.AdversarySdp
