/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.CutContraction.LocalWeights
public import Qatlib.Papers.QImagTime19.MainResults.CutContraction.PathPair

@[expose] public section

/-!
# Exact contraction of unnormalized observables

The local filters are supplied in physical coordinates as in
arXiv:1901.07653v3, pp. 7–8. The relation to the full-register
product is proved by discarding precisely the forbidden paths.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.CutContraction

open Finset Matrix LocalSupport LocalFilter
open scoped ComplexConjugate

variable {N L : ℕ} {S : Fin L → Finset (Fin N)}

open Resource.DenseElimination

variable (F : Filters S) {U : ℕ → Matrix (Bits N) (Bits N) ℂ}
  (hU : ∀ j : Fin L, U j.val = lift (splitSites (S j)) (F j))
  (u : Fin N → Bool → ℂ) (O : Fin N → Matrix Bool Bool ℂ)

include hU

/-- A local entry at compressed labels agrees with the corresponding
full-register matrix element because every other wire is unchanged. -/
theorem lifted_entry (j : Fin L) (x : Assignment (Code S)) :
    U j.val (unfoldPath x j.succ) (unfoldPath x j.castSucc) = entry F j x := by
  rw [hU, splitSites_apply]
  split
  · rfl
  next h => exact (h (funext fun i => valid_path x j i.val i.property)).elim

/-- A path's unnormalized amplitude is the product of its initial
single-site amplitudes and its ordered local filter coefficients. -/
theorem packed_weight (x : Assignment (Code S)) :
    weight U (productInput u) (unfoldPath x) =
      (∏ i, u i (x i).1) * ∏ j, entry F j x := by
  unfold weight
  simp only [lifted_entry F hU]
  rfl

/-- The full doubled path weight is exactly the product used by the
computed site and gate factors. -/
theorem packed_term (x : Assignment (Labels S)) :
    (∏ i, (siteWeight u O i (x i)).value) * ∏ j, (gateWeight F j x).value =
      pairTerm U (productInput u) L (observable O) (paths x) := by
  simp only [pairTerm, paths, packed_weight F hU, observable, Matrix.of_apply,
    siteWeight, gateWeight, map_mul, map_prod, prod_mul_distrib, unfoldPath]
  ring

/-- Summing over the short codes alone gives every nonzero pair of paths
exactly once. This establishes the matrix semantics of the returned scalar. -/
theorem evaluate_value (h : ∀ j, (S j).Nonempty) :
    (evaluate h u O F).value = pairSum U (productInput u) L (observable O) := by
  rw [evaluate, network, contract_value (factor_local _ _ _ (gate_local F)), factor_partition]
  apply Fintype.sum_of_injective (paths (S := S)) paths_injective _ _ _ (packed_term F hU u O)
  intro p hp
  have hs (j : Fin L) : Supported (S j) (U j.val) := ⟨F j, hU j⟩
  by_cases h₁ : weight U (productInput u) p.1 = 0
  · simp [pairTerm, h₁]
  by_cases h₂ : weight U (productInput u) p.2 = 0
  · simp [pairTerm, h₂]
  exact (hp (paths_range (weight_valid hs h₁) (weight_valid hs h₂))).elim

end Qatlib.Papers.QImagTime19.MainResults.CutContraction
