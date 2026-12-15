/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Query.LowerBounds.QueryComplexity.DecisionTrees.SensitivityDominanceCorollaryStat
public import Qatlib.Concepts.Query.LowerBounds.QueryComplexity.DecisionTrees.SensitivityCertificateTree
public import Qatlib.Concepts.Query.LowerBounds.QueryComplexity.DecisionTrees.Lemma52CertificateBlockSensitivityBeal
public import Qatlib.Concepts.Query.LowerBounds.QueryComplexity.DecisionTrees.Lemma53DetCertificateBlockBeal
public import Qatlib.Concepts.Query.LowerBounds.QueryComplexity.DegreeMethod.SensitivityDefinitions

@[expose] public section

/-!
# Deterministic query complexity from block sensitivity

This module proves `sensitivityDominanceCorollary` by combining the certificate tree query
budget with the certificate complexity bounds. The resulting inequality D(f) ≤ bs(f)³ holds for
every total Boolean function, following the deterministic query argument in [BealsEtAl2001].

## Main statements

* `sensitivityDominanceCorollary`: bound deterministic query complexity by the cube of block
  sensitivity.

## References

* [Beals et al., 2001][BealsEtAl2001]
-/

set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.QueryComplexity.DegreeMethod

set_option autoImplicit false
noncomputable section
namespace Qatlib.Concepts.QueryComplexity.DecisionTrees
open Qatlib
open scoped Classical

/-- The deterministic query complexity of every total Boolean function is at most the cube of
its block sensitivity, by combining the certificate tree bound with the certificate
inequalities of [BealsEtAl2001]. -/
theorem sensitivityDominanceCorollary : SensitivityDominanceCorollary := by
  intro N f
  obtain ⟨t, ht, hb⟩ := lemma53DeterministicCertificateBlock N f
  have hD : deterministicQueryComplexity f ≤ t.MaxQueries := by
    apply Nat.sInf_le
    exact Set.mem_range.mpr ⟨⟨t, ht⟩, rfl⟩
  have hC := lemma52CertificateBlockSensitivity N f
  calc
    deterministicQueryComplexity f ≤ t.MaxQueries := hD
    _ ≤ oneCertificateComplexity f * blockSensitivity f := hb
    _ ≤ blockSensitivity f ^ 2 * blockSensitivity f :=
      Nat.mul_le_mul_right _ (hC.1.trans hC.2)
    _ = blockSensitivity f ^ 3 := by ring

end Qatlib.Concepts.QueryComplexity.DecisionTrees
