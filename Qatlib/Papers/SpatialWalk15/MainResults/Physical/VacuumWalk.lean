/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.Vacuum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Physical transport of an arbitrary encoded qubit

We study the Hamiltonian and search guarantees of [ChakrabortyEtAl2016].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.SpatialWalk15.MainResults.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
open MeasureTheory SimpleGraph
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {n k r m : ℕ} {p : unitInterval}
variable {H A B : Matrix V V ℂ} {M : Matrix V V ℝ} {s w x y z u v : EuclideanSpace ℂ V}
variable {a b c d t ε δ η σ : ℝ}

/-- At zero vacuum energy the vacuum is an exact stationary state. -/
theorem vacuum_fixed (H : Matrix V V ℂ) (t : ℝ) :
    walk (extension H) t (ket none) = ket none := by
  have he : op (extension H) (ket none) = ((0:ℝ):ℂ) • ket none := by
    rw [vacuum_zero,Complex.ofReal_zero,zero_smul]
  rw [eigen he]
  simp [phase]

/-- The exponential respects the enlarged single-excitation sector,
as verified on a complete eigenbasis. -/
theorem excitation_walk (hh : H.IsHermitian) (x : EuclideanSpace ℂ V) (t : ℝ) :
    walk (extension H) t (excitation V x) = excitation V (walk H t x) := by
  rw [← hh.eigenvectorBasis.sum_repr x,map_sum,map_sum,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  have he : op (extension H) (excitation V (hh.eigenvectorBasis i)) =
      (hh.eigenvalues i:ℂ) • excitation V (hh.eigenvectorBasis i) := by
    rw [excitation_action,basis_level hh,map_smul]
  simp only [map_smul,eigen he,eigen (basis_level hh i)]

/-- Input α|vac⟩+β|i⟩ in the zero- and one-excitation sectors. -/
def encoded (i : V) (α β : ℂ) : EuclideanSpace ℂ (Option V) :=
  α • ket none + β • ket (some i)

/-- Full state for an arbitrary input superposition. -/
theorem encoded_evolution (hh : H.IsHermitian) (i : V) (α β : ℂ) (t : ℝ) :
    walk (extension H) t (encoded i α β) =
      α • ket none + β • excitation V (walk H t (ket i)) := by
  rw [encoded,map_add,map_smul,map_smul,vacuum_fixed,← excitation_ket,excitation_walk hh]

/-- Encoded inner product, including its relative phase. -/
theorem encoded_inner (i : V) (α β γ δ : ℂ) :
    ⟪encoded i α β,encoded i γ δ⟫_ℂ = star α*γ + star β*δ := by
  simp [encoded,read_ket,ket_at,ket_norm,mul_comm]

/-- A normalized input qubit is a unit vector in the enlarged space. -/
theorem encoded_unit {α β : ℂ} (i : V) (hu : ‖α‖^2+‖β‖^2 = 1) :
    ‖encoded i α β‖ = 1 := by
  have he := encoded_inner i α β α β
  rw [inner_self_eq_norm_sq_to_K,Complex.star_def,mul_comm _ α,mul_comm _ β,
    Complex.mul_conj,Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq,
    ← Complex.ofReal_add,hu,Complex.ofReal_one] at he
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [one_pow]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_pow,Complex.ofReal_one]
  exact he

/-- Approximation error with the output phase explicitly retained.
Precompensating β by its inverse removes this phase. -/
theorem encoded_error (hh : H.IsHermitian) (i j : V) (α β q : ℂ)
    (he : ‖walk H t (ket i)-q • ket j‖ ≤ η) :
    ‖walk (extension H) t (encoded i α β) - encoded j α (β*q)‖ ≤ ‖β‖*η := by
  rw [encoded_evolution hh,encoded,mul_smul,add_sub_add_left_eq_sub,← smul_sub,
    ← excitation_ket,← map_smul,← map_sub,norm_smul,excitation_norm]
  exact mul_le_mul_of_nonneg_left he (norm_nonneg _)

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
