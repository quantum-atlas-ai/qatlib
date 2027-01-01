/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.Star.Banks
public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.IncidenceCount
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Extensive normalization and the strength of the central site

We use the normalized local Hamiltonian assumption in Lemma 3 of [ProdFormSpec21].
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.Star

open Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.TrotterFormula.LieStrang
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder InnerProductSpace

open PhaseCircuit

variable {D r n m k L : ℕ} {t δ a b c d h E F x y : ℝ}
variable {σ : Fin D ≃ (Fin (r+r+1) → Bool)} {j : Fin (r+r+1)}
variable {i l : Fin r} {u v z : Fin D}
variable {P Q A B : Matrix (Fin D) (Fin D) ℂ}
variable {f g : Fin D → ℂ}

/-- With one unit-norm occurrence on each edge the central strength is 2r.
The formula holds on every sublist with its own length. -/
theorem central_strength (σ : Fin D ≃ (Fin (r+r+1) → Bool)) (ps : List (Bool × Fin r)) :
    strength (term σ) sites 0 ps = ps.length := by
  induction ps with
  | nil => simp [strength]
  | cons p ps ih =>
    rw [strength, ih, List.length_cons, Nat.cast_succ]
    simp [contribution, sites, term_norm, add_comm]

/-- The local root mean square cannot stay bounded with the number of sites. -/
theorem squared_cost (σ : Fin D ≃ (Fin (r+r+1) → Bool)) :
    (2*(r:ℝ))^2 ≤ ∑ j, (strength (term σ) sites j (rows r).flatten)^2 := by
  have h := Finset.single_le_sum (f := fun j =>
    (strength (term σ) sites j (rows r).flatten)^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ 0)
  rwa [central_strength, (no_repeats r).2.1, Nat.cast_mul, Nat.cast_ofNat] at h

/-- The operator norm of the true sum is at most the number of terms. -/
theorem extensive (σ : Fin D ≃ (Fin (r+r+1) → Bool)) : ‖total σ‖ ≤ 2*(r:ℝ) := by
  have hx (ps : List (Bool × Fin r)) : ‖(ps.map (term σ)).sum‖ ≤ ps.length := by
    induction ps with
    | nil => simp
    | cons p ps ih =>
      rw [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_succ, add_comm (ps.length:ℝ)]
      refine (norm_add_le _ _).trans ?_
      rw [term_norm]
      exact add_le_add le_rfl ih
  rw [← assembled]
  simpa only [(no_repeats r).2.1, Nat.cast_mul, Nat.cast_ofNat] using hx (rows r).flatten

/-- Both matrices in the prescribed product are Hermitian. -/
theorem layers_hermitian (σ : Fin D ≃ (Fin (r+r+1) → Bool)) :
    HermitianLayers (labelledLayers (term σ) (rows r)) :=
  labelled_hermitian (fun p _ => hermitian σ p)

/-- The full star Hamiltonian is Hermitian. -/
theorem hermitian_total (σ : Fin D ≃ (Fin (r+r+1) → Bool)) :
    (total σ).IsHermitian := by
  rw [← assembled, ← labelled_sum]
  exact (layers_hermitian σ).total

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.Star
