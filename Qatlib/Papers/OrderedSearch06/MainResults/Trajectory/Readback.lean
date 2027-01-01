/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.OrderedSearch06.MainResults.Trajectory.Matching

import Qatlib.Concepts.Query.Oracles.OrderedOracle.TiSdpBridge.TiPolynomialActualAlgorithmTransport

@[expose] public section

/-!
# Every intermediate Laurent coefficient of a realized ordered-search SDP
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.OrderedSearch06.MainResults.Trajectory

open Qatlib.Papers.OrderedSearch06.LaurentDefs
open Qatlib.Concepts.OrderedOracle.TiSdpBridge

open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QueryWordCore.QueryMachinery
open Qatlib.Concepts.QueryComplexity.DegreeMethod

variable {n k : ℕ}

open Qatlib.Papers.OrderedSearch06.SdpForm

variable [NeZero n] {A : ℕ → Matrix (Fin n) (Fin n) ℂ}

/-- The state after exactly `t` applications of the comparison query
for the unshifted input, with the preparation gate explicitly applied. -/
def prefixState (p : ℕ → Fin n → ℂ) (t : ℕ) : QState (Fin (2*n)) :=
  Run (PhaseOracle (ospBit n 0)) (tiPolynomialPreparedWord n t p) (Ket 0)

/-- The word defined by the factors of a given SDP solution recovers
every nonnegative Laurent coefficient by the first-half formula (25).
The minus sign in the raw diagonal is removed by symmetry of the data. -/
theorem prefix_coeff (h : SolvesPaperSDP n k A) {p : ℕ → Fin n → ℂ}
    (h₀ : p 0 = tiDirichletVec n)
    (hc : ∀ t ≤ k, ∀ i : ℤ, genTrace (gramOuter (p t)) i = genTrace (A t) i)
    (t : ℕ) (ht : t ≤ k) (d : ℕ) :
    correlation (n := n) (prefixState p t) d = genTrace (A t) (d : ℤ) := by
  have hm (s : ℕ) (hs : s ∈ Finset.Icc 1 t) (z : ℂ) (hz : z ^ n = (-1 : ℂ)^s) :
      ‖tiPolyEval (p s) z‖ = ‖tiPolyEval (p (s-1)) z‖ := by
    exact match_norm h hc s (Finset.mem_Icc.mpr
      ⟨(Finset.mem_Icc.mp hs).1, (Finset.mem_Icc.mp hs).2.trans ht⟩) z hz
  rw [prefixState,ti_polynomial_prepared_run,ti_polynomial_run_zero n t p h₀ hm,
    correlation_trace,hc t ht,genTrace_neg_eq_of_transpose_eq _ (h.2.1 t).1]

/-- For every solution of the prescribed SDP there is a single legal
circuit attaining exact readout for every shift, with the specified costs.
All its query prefixes reproduce the diagonal data of this very solution. -/
theorem realize (h : SolvesPaperSDP n k A) :
    ∃ p : ℕ → Fin n → ℂ,
      IsUnitaryCircuit (tiPolynomialPreparedWord n k p) ∧
      QueryCount (tiPolynomialPreparedWord n k p) = k ∧
      GateCount (tiPolynomialPreparedWord n k p) = k+1 ∧
      (∀ U : Matrix (Fin (2*n)) (Fin (2*n)) ℂ,
        Step.gate U ∈ tiPolynomialQueryWord n k p → tiTranslation n * U = U * tiTranslation n) ∧
      (∀ j : Fin (2*n),
        MeasureProb (Run (PhaseOracle (ospBit n j)) (tiPolynomialPreparedWord n k p) (Ket 0))
          (tiFoldedEvent n (ospFun n j)) = 1) ∧
      ∀ t ≤ k, ∀ d : ℕ, correlation (n := n) (prefixState p t) d = genTrace (A t) (d : ℤ) := by
  obtain ⟨p,h₀,hk,hc⟩ := factors h
  have hnorm (t : ℕ) (ht : t ∈ Finset.Icc 0 k) : ∑ i, Complex.normSq (p t i) = 1 :=
    normalized_factor (hc t (Finset.mem_Icc.mp ht).2) (h.2.2.2.1 t ht)
  obtain ⟨_,hu,_,_,hq,hg,hs,_,_,_,hr⟩ :=
    tiPolynomialActualAlgorithm n k p h₀ hnorm (match_norm h hc)
  refine ⟨p,hu,hq,hg,hs,?_,prefix_coeff h h₀ hc⟩
  intro j
  obtain ⟨_,_,_,_,_,_,hm⟩ := hr j
  simpa only [hk,ite_true,Complex.normSq_one] using hm

end Qatlib.Papers.OrderedSearch06.MainResults.Trajectory
