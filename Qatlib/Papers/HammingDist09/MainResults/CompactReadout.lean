/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.HammingDist09.MainResults.AlgorithmA
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.Data.Matrix.Block
import Qatlib.Foundations.Operator.Matrices.MatrixGeometry.State
import Qatlib.Foundations.Operator.Matrices.MatrixGeometry.UnitaryCompact


/-!
# Attainment of the uniform-prior readout optimum

The strategy domain for each permutation rule is compact. The finite union
of its continuous images attains a maximum when the response dimension is positive.
-/

@[expose] public section

set_option autoImplicit false

open Matrix
open scoped BigOperators ComplexOrder
open Qatlib.Papers.HammingDist09.MainResults
open Qatlib.Foundations.PureStateMath (Normalized Ket normalized_ket)

namespace Qatlib.Papers.HammingDist09.MainResults

/-- The Hamming weight as a label in the finite set of distance shells. -/
def hammingShell {n : ℕ} (x : Word n) : Fin (n + 1) :=
  ⟨wt x, Nat.lt_succ_of_le (wt_le x)⟩

/-- The source query matrix in [MeyerPommersheim2009], Eq. (5.2). Its column at
`a` is the equal-superposition query for the hidden word `a` and response `ψ`. -/
noncomputable def permutationQueryMatrix {n r : ℕ}
    (σ : Fin (n + 1) → Equiv.Perm (Fin r)) (ψ : Fin r → ℂ) :
    Matrix (Word n × Fin r) (Word n) ℂ :=
  Matrix.of fun xb a => walshScale n * ψ ((σ (hammingShell (a + xb.1))).symm xb.2)

/-- The uniform-prior success of the final unitary and data-label readout in
[MeyerPommersheim2009], Eq. (2.1) and Eq. (5.3). -/
noncomputable def permutationReadoutSuccess {n r : ℕ}
    (σ : Fin (n + 1) → Equiv.Perm (Fin r)) (ψ : Fin r → ℂ)
    (U : Matrix (Word n × Fin r) (Word n × Fin r) ℂ) : ℝ :=
  (1 / (2 : ℝ) ^ n) * ∑ p : Word n × Fin r,
    ‖(U * permutationQueryMatrix σ ψ) p p.1‖ ^ 2

/-- The set of attainable probabilities of the normalized model in Eq. (5.3). -/
def permutationReadoutValues (n r : ℕ) : Set ℝ :=
  {p | ∃ (σ : Fin (n + 1) → Equiv.Perm (Fin r)) (ψ : Fin r → ℂ)
    (U : Matrix (Word n × Fin r) (Word n × Fin r) ℂ),
    Normalized ψ ∧ U ∈ Matrix.unitaryGroup _ _ ∧ permutationReadoutSuccess σ ψ U = p}

/-- The optimal value of the source strategy set. -/
noncomputable def permutationReadoutOptimum (n r : ℕ) : ℝ :=
  sSup (permutationReadoutValues n r)

/-- The set of normalized responses is compact in the product topology. -/
private theorem normalized_permutation_response_isCompact (r : ℕ) :
    IsCompact {ψ : Fin r → ℂ | Normalized ψ} := by
  let D : Set (Fin r → ℂ) := Set.pi Set.univ (fun _ => Metric.closedBall 0 1)
  have hD : IsCompact D := isCompact_univ_pi (fun _ => isCompact_closedBall _ _)
  apply hD.of_isClosed_subset
  · apply isClosed_eq
    · change Continuous (fun ψ : Fin r → ℂ => ∑ b, ‖ψ b‖ ^ 2)
      fun_prop
    · exact continuous_const
  · intro ψ hψ b _
    change ∑ i, ‖ψ i‖ ^ 2 = 1 at hψ
    have hb : ‖ψ b‖ ^ 2 ≤ 1 :=
      (Finset.single_le_sum (fun i _ => sq_nonneg (‖ψ i‖)) (Finset.mem_univ b)).trans_eq hψ
    rw [Metric.mem_closedBall, dist_zero_right]
    nlinarith [norm_nonneg (ψ b)]

/-- The probability is continuous in the response and final unitary for a given permutation rule. -/
private theorem permutation_readout_continuous {n r : ℕ}
    (σ : Fin (n + 1) → Equiv.Perm (Fin r)) :
    Continuous (fun p : (Fin r → ℂ) × Matrix (Word n × Fin r) (Word n × Fin r) ℂ =>
      permutationReadoutSuccess σ p.1 p.2) := by
  simp only [permutationReadoutSuccess, Matrix.mul_apply, permutationQueryMatrix, Matrix.of_apply]
  fun_prop

/-- Every positive response dimension has an optimizer in the source strategy set. -/
theorem permutation_readout_optimum_attained (n r : ℕ) [NeZero r] :
    permutationReadoutOptimum n r ∈ permutationReadoutValues n r := by
  let D : Set ((Fin r → ℂ) × Matrix (Word n × Fin r) (Word n × Fin r) ℂ) :=
    {ψ | Normalized ψ} ×ˢ Matrix.unitaryGroup (Word n × Fin r) ℂ
  have hD : IsCompact D := (normalized_permutation_response_isCompact r).prod
    (Qatlib.Papers.Trainability23.HaarAverages.isCompact_unitaryGroup _)
  have hset : permutationReadoutValues n r =
      ⋃ σ : Fin (n + 1) → Equiv.Perm (Fin r),
        (fun p => permutationReadoutSuccess σ p.1 p.2) '' D := by
    ext z
    simp only [permutationReadoutValues, D, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_image,
      Prod.exists, Set.mem_prod]
    simp_rw [and_assoc]
    rfl
  have hc : IsCompact (permutationReadoutValues n r) := by
    rw [hset]
    exact isCompact_iUnion (fun σ => hD.image (permutation_readout_continuous σ))
  have nonempty : (permutationReadoutValues n r).Nonempty :=
    ⟨_, fun _ => Equiv.refl _, Ket 0, 1, normalized_ket _, Submonoid.one_mem _, rfl⟩
  obtain ⟨p, hp, hmax⟩ := hc.exists_isMaxOn nonempty
    continuous_id.continuousOn
  have he : permutationReadoutOptimum n r = p := le_antisymm
    (csSup_le nonempty fun q hq => hmax hq)
    (le_csSup hc.bddAbove hp)
  rwa [he]

end Qatlib.Papers.HammingDist09.MainResults
