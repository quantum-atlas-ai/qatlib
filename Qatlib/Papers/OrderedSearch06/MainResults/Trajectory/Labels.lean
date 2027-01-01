/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.OrderedSearch06.MainResults.Trajectory.Signs

@[expose] public section

/-!
# Realizing equation (12) as literal state equality from the prescribed SDP
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.OrderedSearch06.MainResults.Trajectory

open Qatlib.Papers.OrderedSearch06.SdpForm
open Qatlib.Concepts.OrderedOracle.TiSdpBridge
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QueryWordCore.QueryMachinery
open Qatlib.Concepts.QueryComplexity.DegreeMethod
open Finset

variable {n k : ℕ} {ι : Type*}

open General
open Qatlib.Papers.OrderedSearch25.MainResults

/-- Fix the input-independent phases of the k intervening gates so the
source query gives the chosen readout vector. -/
def gates (p : ℕ → Fin n → ℂ) (t : ℕ) :=
  -paperTransitionFamily n p t

variable [NeZero n] {A : ℕ → Matrix (Fin n) (Fin n) ℂ}

/-- The gates associated with a factorization remain unitary and
commute with translation after the sign change. -/
theorem gates_valid (h : SolvesPaperSDP n k A) {p : ℕ → Fin n → ℂ}
    (hc : ∀ t ≤ k, ∀ d : ℤ, genTrace (gramOuter (p t)) d = genTrace (A t) d)
    (t : ℕ) (ht : t ∈ Icc 1 k) :
    gates p t ∈ Matrix.unitaryGroup (Fin (2*n)) ℂ ∧
      tiTranslation n * gates p t = gates p t * tiTranslation n := by
  have hu := ti_transition_unitary n t (p (t-1)) (p t)
    (fun z hz => (match_norm h hc t ht z hz).symm)
  unfold gates paperTransitionFamily
  constructor
  · rw [Matrix.mem_unitaryGroup_iff] at hu ⊢
    rw [star_neg,neg_mul_neg,hu]
  · rw [Matrix.mul_neg,Matrix.neg_mul,ti_transition_commutes]

/-- The complete normalized state for a promised threshold is exactly
the signed two-point label. No phase is quotiented out. -/
theorem state (h : SolvesPaperSDP n k A) {p : ℕ → Fin n → ℂ}
    (h₀ : p 0 = tiDirichletVec n) (hk : p k = Ket 0)
    (hc : ∀ t ≤ k, ∀ d : ℤ, genTrace (gramOuter (p t)) d = genTrace (A t) d)
    (j : Fin n) :
    Run (paperOracle j) (tiInvariantQueryWord n k (gates p)) (Uniform (Fin (2*n))) =
      tiPolynomialReadoutVector n k j := by
  unfold gates
  rw [oracle_sign,compensate,invariantWord_eq_queryWord,
    ti_polynomial_run_all n k p h₀ (match_norm h hc),hk]
  exact translate k j

/-- Every feasible point gives one set of k commuting unitary updates.
Its actual output amplitudes use the phase convention of (6) and (12)
for every promised threshold, including at odd k. -/
theorem literal (h : PaperSDP n k) :
    ∃ U : ℕ → Matrix (Fin (2*n)) (Fin (2*n)) ℂ,
      (∀ t ∈ Icc 1 k, U t ∈ Matrix.unitaryGroup (Fin (2*n)) ℂ ∧
        tiTranslation n * U t = U t * tiTranslation n) ∧
      QueryCount (tiInvariantQueryWord n k U) = k ∧ GateCount (tiInvariantQueryWord n k U) = k ∧
      ∀ j : Fin n, ∀ i : Fin (2*n),
        Run (paperOracle j) (tiInvariantQueryWord n k U) (Uniform (Fin (2*n))) i =
          if i.val = j.val then (Real.sqrt 2 : ℂ)⁻¹ else
          if i.val = j.val+n then (Real.sqrt 2 : ℂ)⁻¹ * (-1:ℂ)^k else 0 := by
  obtain ⟨M,hM⟩ := h
  obtain ⟨p,h₀,hk,hc⟩ := factors hM
  obtain ⟨hq,hg⟩ := ti_invariant_word_counts n k (gates p)
  exact ⟨gates p,gates_valid hM hc,hq,hg,fun j i =>
    (congrFun (state hM h₀ hk hc j) i).trans (readout_vector_coordinates n k j i)⟩

end Qatlib.Papers.OrderedSearch06.MainResults.Trajectory
