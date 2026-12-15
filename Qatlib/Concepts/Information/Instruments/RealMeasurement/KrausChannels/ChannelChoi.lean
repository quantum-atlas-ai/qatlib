/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Information.Instruments.RealMeasurement.KrausChannels.ChannelCompletelyPositive
public import Qatlib.Concepts.Information.Instruments.RealMeasurement.KrausChannels.QuantumChannelKraus
public import Qatlib.Concepts.Information.Instruments.RealMeasurement.BornRules.PovmAxioms
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Choi matrices of real qubit Kraus families

The Choi matrix is a sum of outer products of vectorized real 2 × 2 Kraus
matrices. Its trace is the sum of the squares of the entries. Scaling by
one half gives trace one for a complete family.
-/

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

open scoped BigOperators

namespace Qatlib.Concepts.RealMeasurement
namespace ChannelChoi

open ChannelCompletelyPositive
open QuantumChannelKraus
open PovmAxioms
open ProjectiveMeasurementAxioms
open DensityMatrixEnsemble

/-- Flatten a `2 × 2` matrix as `(i,j) ↦ 2*i+j` on `Fin 4`, using
`finProdFinEquiv`. -/
def vec (M : Matrix (Fin 2) (Fin 2) ℝ) : Fin 4 → ℝ :=
  fun k =>
    let p := finProdFinEquiv.symm k
    M p.1 p.2

/-- Rank-one outer product `v vᵀ` of a four-vector. -/
def outer (v : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  fun i j => v i * v j

/-- The unnormalized Choi matrix of a finite real one-qubit Kraus family. -/
noncomputable def choi {k : Nat}
    (A : Fin k → Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  ∑ i, outer (vec (A i))

/-- The vectorized matrix entry uses the two components of its flattened index. -/
lemma vec_apply (M : Matrix (Fin 2) (Fin 2) ℝ) (a b : Fin 2) :
    vec M (finProdFinEquiv (a, b)) = M a b := by
  simp [vec]

/-- The squared norm of a vectorized real qubit matrix is the sum of its squared entries. -/
lemma sum_vec_sq (M : Matrix (Fin 2) (Fin 2) ℝ) :
    (∑ k : Fin 4, vec M k * vec M k) =
      ∑ a : Fin 2, ∑ b : Fin 2, M a b * M a b := by
  simpa [vec, Fintype.sum_prod_type] using
    (Equiv.sum_comp (finProdFinEquiv (m := 2) (n := 2))
      (fun k : Fin 4 => vec M k * vec M k)).symm

/-- The trace of a real rank-one outer matrix is the squared norm of its vector. -/
lemma outer_trace (v : Fin 4 → ℝ) :
    (outer v).trace = ∑ k : Fin 4, v k * v k := by
  simp [outer, Matrix.trace]

/-- A real rank-one outer matrix has nonnegative quadratic forms. -/
lemma outer_isPSD (v : Fin 4 → ℝ) : IsPSD (outer v) := by
  intro x
  have houter : ChannelChoi.outer v = DensityMatrixEnsemble.outer v := by
    ext i j
    rfl
  rw [houter, DensityMatrixEnsemble.outer_qinner]
  exact sq_nonneg _

/-- The Choi matrix of a finite real one-qubit Kraus family is PSD. -/
theorem choi_isPSD {k : Nat}
    (A : Fin k → Matrix (Fin 2) (Fin 2) ℝ) : IsPSD (choi A) := by
  unfold choi
  apply isPSD_sum
  intro i
  exact outer_isPSD (vec (A i))

/-- Exact trace of the unnormalized Choi matrix. -/
theorem choi_trace {k : Nat}
    (A : Fin k → Matrix (Fin 2) (Fin 2) ℝ) :
    (choi A).trace =
      ∑ i : Fin k, ∑ a : Fin 2, ∑ b : Fin 2,
        (A i) a b * (A i) a b := by
  unfold choi
  rw [Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [outer_trace, sum_vec_sq]

/-- The normalized Choi matrix `(1/2) • choi A`, normalized to unit trace for
a one-qubit Kraus set. -/
noncomputable def choiNormalized {k : Nat}
    (A : Fin k → Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  (1 / 2 : ℝ) • choi A

/-- The Gram trace equals the sum of the squared matrix entries. -/
lemma trace_transpose_mul (M : Matrix (Fin 2) (Fin 2) ℝ) :
    (M.transpose * M).trace = ∑ a : Fin 2, ∑ b : Fin 2,
      M a b * M a b := by
  rw [Matrix.trace]
  change (∑ i : Fin 2, ∑ j : Fin 2, M j i * M j i) =
    ∑ a : Fin 2, ∑ b : Fin 2, M a b * M a b
  rw [Finset.sum_comm]

/-- For a one-qubit Kraus set, the normalized Choi matrix has trace one. -/
theorem choiNormalized_trace_one {k : Nat}
    (A : Fin k → Matrix (Fin 2) (Fin 2) ℝ) (hA : IsKrausSet A) :
    (choiNormalized A).trace = 1 := by
  unfold choiNormalized
  rw [Matrix.trace_smul, choi_trace]
  have h := congrArg Matrix.trace hA
  rw [Matrix.trace_sum, Matrix.trace_one] at h
  simp_rw [trace_transpose_mul] at h
  rw [h]
  norm_num

end ChannelChoi
end Qatlib.Concepts.RealMeasurement
