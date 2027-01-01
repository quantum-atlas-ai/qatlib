/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.SourceModel

@[expose] public section

set_option backward.isDefEq.respectTransparency false

/-!
# Rayleigh infima for the QLanczos comparison

The basic inequalities here require a nonzero comparison vector in
the supplied trial space. They allow equality. They do not identify
a higher root or require the trial columns to be independent.

For [QImagTime19], p. 5, `QLanczosBound.Minimum.least_root` identifies
the physical minimum even if the Gram matrix is singular.
`QLanczosBound.RitzLevels` treats ordered roots and residuals.
`QLanczosBound.OmittedLast` explains why retaining the last state
matters for the energy comparison.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults

open Matrix
open scoped BigOperators ComplexOrder Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The Hamiltonian `H` as a continuous linear operator on the state space,
used to form Rayleigh quotients. -/
def hamCLM (H : Matrix ι ι ℂ) : State ι →L[ℂ] State ι :=
  (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)) H

/-- The infimum of the real Rayleigh quotient over nonzero
vectors of S. Identifying it with the smallest eigenvalue of
the compression requires a Hermitian Hamiltonian and a nonzero
trial space. -/
def subspaceGroundEnergy (T : State ι →L[ℂ] State ι) (S : Submodule ℂ (State ι)) : ℝ :=
  ⨅ x : {x : State ι // x ∈ S ∧ x ≠ 0}, T.rayleighQuotient (x : State ι)

omit [Fintype ι] [DecidableEq ι] in
/-- The Rayleigh quotient over any set of nonzero vectors is bounded below by
`-‖T‖`, since `|⟨T x, x⟩| / ‖x‖² ≤ ‖T‖` for every `x`. -/
theorem bddBelow_subspace_rayleigh {ι : Type*}
    [_q37inst0 : Fintype ι]
    [_q37inst1 : DecidableEq ι]
    (T : State ι →L[ℂ] State ι)
    (S : Submodule ℂ (State ι)) :
    BddBelow (Set.range fun x : {x : State ι // x ∈ S ∧ x ≠ 0} =>
      T.rayleighQuotient (x : State ι)) := by
  refine ⟨-‖T‖, ?_⟩
  rintro _ ⟨x, rfl⟩
  exact (neg_le_neg (T.rayleighQuotient_le_norm (x : State ι))).trans (neg_abs_le _)

/-- **Variational principle on a subspace.**  The infimum of the Rayleigh
quotient over the nonzero vectors of a subspace `S` is at most the Rayleigh
quotient of any nonzero vector of `S`. -/
theorem subspaceGroundEnergy_le_rayleigh (T : State ι →L[ℂ] State ι)
    (S : Submodule ℂ (State ι)) {ψ : State ι} (hψS : ψ ∈ S) (hψ : ψ ≠ 0) :
    subspaceGroundEnergy T S ≤ T.rayleighQuotient ψ := by
  unfold subspaceGroundEnergy
  exact ciInf_le (bddBelow_subspace_rayleigh T S) ⟨ψ, hψS, hψ⟩

/-- A nonzero final vector in S gives an upper bound on the
variational infimum. The inequality can be an equality. -/
theorem qlanczos_ground_energy_le_last_vector (H : Matrix ι ι ℂ)
    (S : Submodule ℂ (State ι)) {Φ : State ι} (hΦS : Φ ∈ S) (hΦ : Φ ≠ 0) :
    subspaceGroundEnergy (hamCLM H) S ≤ (hamCLM H).rayleighQuotient Φ :=
  subspaceGroundEnergy_le_rayleigh _ S hΦS hΦ

/-- Apply the comparison to the final vector of a supplied
sequence of updates, assuming that it is retained and nonzero. -/
theorem qlanczos_ground_energy_le_imaginary_time_vector
    {m : ℕ} [NeZero m] (H : Matrix ι ι ℂ) (U : ℕ → Matrix ι ι ℂ) (n : ℕ)
    (S : Submodule ℂ (State ι)) (ψ0 : State ι)
    (hΦS : qiteSeq U ψ0 (n * m) ∈ S) (hΦ : qiteSeq U ψ0 (n * m) ≠ 0) :
    subspaceGroundEnergy (hamCLM H) S ≤ (hamCLM H).rayleighQuotient (qiteSeq U ψ0 (n * m)) :=
  qlanczos_ground_energy_le_last_vector H S hΦS hΦ

/-- The same comparison on a smaller trial space. Identifying
its minimum with an excited level additionally requires excluding
the lower modes. -/
theorem qlanczos_excited_energy_le_of_subspace (H : Matrix ι ι ℂ)
    (S S' : Submodule ℂ (State ι)) (_hSS' : S' ≤ S) {Φ : State ι}
    (hΦS' : Φ ∈ S') (hΦ : Φ ≠ 0) :
    subspaceGroundEnergy (hamCLM H) S' ≤ (hamCLM H).rayleighQuotient Φ :=
  subspaceGroundEnergy_le_rayleigh _ S' hΦS' hΦ

end Qatlib.Papers.QImagTime19.MainResults
