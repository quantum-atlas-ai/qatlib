/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Optimization.Semidefinite.SdpMmwSolver.SdpContract.SdpRunDecisionContractStat
public import Qatlib.Concepts.Optimization.Semidefinite.SdpMmwSolver.SdpContract.SdpDualSampleOutputQuan
public import Qatlib.Concepts.Optimization.Semidefinite.SdpMmwSolver.BranchProofs.SdpLargerTriggerRunQuan
public import Qatlib.Concepts.Optimization.Semidefinite.SdpMmwSolver.BranchProofs.SdpDualCertificateMacroQuan
public import Qatlib.Concepts.Optimization.Semidefinite.SdpMmwSolver.SdpContract.SdpWeakDuality

@[expose] public section

/-!
# Primal and dual outcomes of the SDP run

`sdpRunDecisionContract` combines the two solver outcomes under the normalized input and
parameter hypotheses. A failed round gives a primal witness with objective at least (1 − δ)α;
successful contracts at every round give a sampled dual certificate and an upper bound (1 + δ)α
on every primal feasible objective.

For the mathematical background, see [BrandaoSvore2017].

## Main statements

* `sdpRunDecisionContract`: Under the stated solver hypotheses, a failed round yields the
  specified primal witness, while successful oracle contracts at every round yield a sampled
  dual feasible certificate of cost at most (1 + δ)α and the corresponding primal upper bound.
  See [BrandaoSvore2017].

## References

* [Brandao and Svore, 2017][BrandaoSvore2017]
-/

set_option backward.isDefEq.respectTransparency false

set_option autoImplicit false
noncomputable section
open Qatlib.Concepts.SdpDuality.ConeSeparation
open Qatlib.Concepts.SdpMmwSolver.BranchProofs

namespace Qatlib.Concepts.SdpMmwSolver.SdpContract
open Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator ComplexOrder

/-- Under the stated solver hypotheses, a failed round yields the specified primal witness,
while successful oracle contracts at every round yield a sampled dual feasible certificate
of cost at most (1 + δ)α and the corresponding primal upper bound. See [BrandaoSvore2017]. -/
theorem sdpRunDecisionContract : SdpRunDecisionContract := by
  intro D m A Cv b y j₀ α R δ ε η hD hα hα1 hR hδ hδ1 hε hη hsmall hεcap hA hCv hb hA0 hb0
  constructor
  · rintro ⟨t₀,_ht,hprior,hfail⟩
    exact sdpLargerTriggerRun D m A Cv b y j₀ α R δ ε η t₀
      hD hα hR hδ hδ1 hε hεcap (fun i => (hA i).1) hCv.1 hb hA0 hb0 hprior hfail
  · intro hround
    have hcert := sdpDualCertificateMacro D m A Cv b y j₀ α R δ ε η
      hD hα hα1 hR hδ hε hη hsmall hA hCv hb hA0 hb0 hround
    have hsample := sdpDualSampleOutput D m y j₀ α R δ η hα hR hδ
      (fun t i => (hround t).1 i)
    refine ⟨hsample.1,hsample.2.1,hsample.2.2.1,hsample.2.2.2.1,hcert.2.1,hcert.2.2,?_⟩
    intro X hX hconstraints
    exact (sdp_weak_duality_trace_bound D m A Cv b
      (sdpDualCertificate m δ α R j₀ y (sdpDualCertRounds D R δ η)) X
      hcert.1 hcert.2.2 hX hconstraints).trans hcert.2.1

end Qatlib.Concepts.SdpMmwSolver.SdpContract
