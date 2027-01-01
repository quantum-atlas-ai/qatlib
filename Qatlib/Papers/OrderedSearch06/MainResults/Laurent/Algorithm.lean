/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.OrderedSearch06.MainResults.Laurent.Lift
public import Qatlib.Papers.OrderedSearch06.MainResults.Trajectory.Readback

@[expose] public section

/-!
# Exact query words realizing the input Laurent polynomials at every stage
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.OrderedSearch06.MainResults.Laurent

open Qatlib.Papers.OrderedSearch06.LaurentDefs
open Qatlib.Concepts.OrderedOracle.TiSdpBridge

variable {n : ℕ}

open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QueryWordCore.QueryMachinery
open Qatlib.Concepts.QueryComplexity.DegreeMethod
open Qatlib.Papers.OrderedSearch06.MainResults.Trajectory

variable {k : ℕ} [NeZero n]

/-- Simultaneous realization of (20)–(26). For each supplied sequence
one choice of translation-invariant gates works for all shifts. On the
zero input its intermediate states have the supplied coefficients (25).
The preparation of the uniform state adds one register gate. -/
theorem Printed.algorithm {q : ℕ → ℤ → ℂ} (h : Printed n k q) :
    ∃ p : ℕ → Fin n → ℂ,
      IsUnitaryCircuit (tiPolynomialPreparedWord n k p) ∧
      QueryCount (tiPolynomialPreparedWord n k p) = k ∧
      GateCount (tiPolynomialPreparedWord n k p) = k+1 ∧
      (∀ U : Matrix (Fin (2*n)) (Fin (2*n)) ℂ,
        Step.gate U ∈ tiPolynomialQueryWord n k p → tiTranslation n * U = U * tiTranslation n) ∧
      (∀ j : Fin (2*n),
        MeasureProb (Run (PhaseOracle (ospBit n j)) (tiPolynomialPreparedWord n k p) (Ket 0))
          (tiFoldedEvent n (ospFun n j)) = 1) ∧
      ∀ t ≤ k, ∀ d : ℕ, d < n → correlation (n := n) (prefixState p t) d = q t (d : ℤ) := by
  obtain ⟨M,hM,hc⟩ := h.matrices
  obtain ⟨p,hu,hq,hg,hs,hr,ht⟩ := realize hM
  refine ⟨p,hu,hq,hg,hs,hr,fun t hu d hd => ?_⟩
  exact (ht t hu d).trans (hc t hu _ (by simpa))

end Qatlib.Papers.OrderedSearch06.MainResults.Laurent
