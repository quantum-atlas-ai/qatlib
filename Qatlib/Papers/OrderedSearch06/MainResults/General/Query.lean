/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.OrderedSearch06.MainResults.General.Polynomial
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# One comparison joins the two alternating frequency grids
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.OrderedSearch06.MainResults.General

open Qatlib.Papers.OrderedSearch06.SdpForm
open Qatlib.Concepts.OrderedOracle.TiSdpBridge
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QueryWordCore.QueryMachinery
open Qatlib.Concepts.QueryComplexity.DegreeMethod
open Finset

variable {n k : ℕ} {ι : Type*}

variable [DecidableEq ι]

/-- Comparison phase with any address map. A fixed unit phase on each
basis vector permits both halves of the doubled comparison oracle. -/
def oracle (a : ι → Fin n) (s : ι → ℂ) (j : Fin n) : Matrix ι ι ℂ :=
  Matrix.diagonal (fun i => s i * sign (a i) j)

/-- The unit phases include the ordinary and negated query conventions. -/
theorem phase_star {u : ℂ} (hu : ‖u‖ = 1) : star u * u = 1 := by
  rw [mul_comm,Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,hu]
  norm_num

variable [Fintype ι]

/-- Unitarity follows independently on each workspace coordinate. -/
theorem oracle_unitary (a : ι → Fin n) {s : ι → ℂ} (hs : ∀ i, ‖s i‖ = 1) (j : Fin n) :
    oracle a s j ∈ Matrix.unitaryGroup ι ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, oracle, Matrix.star_eq_conjTranspose,
    Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext i
  rw [mul_comm]
  exact phase_star (by simp [hs,sign_norm] : ‖s i * sign (a i) j‖ = 1)

/-- Advancing the parity of the relative frame cancels the queried sign exactly.
The remaining phase depends only on the workspace coordinate. -/
theorem row_query (a : ι → Fin n) (s : ι → ℂ) (F : Fin n → QState ι)
    (t : ℕ) (i : ι) (r : Fin n) :
    row a (fun j => ApplyGate (oracle a s j) (F j)) (t+1) i r =
      s i * row a F t i r := by
  unfold row oracle
  simp only [applyGate_diagonal,pow_succ]
  unfold sign
  split <;> ring

/-- Before and after a comparison the same polynomial represents the
family on the respective parity grids. -/
theorem poly_query (a : ι → Fin n) {s : ι → ℂ} (hs : ∀ i, ‖s i‖ = 1)
    (F : Fin n → QState ι) (t : ℕ) :
    poly a (fun j => ApplyGate (oracle a s j) (F j)) (t+1) = poly a F t := by
  have he (i : ι) :
      gramOuter (row a (fun j => ApplyGate (oracle a s j) (F j)) (t+1) i) =
        gramOuter (row a F t i) := by
    ext r v
    simp only [gramOuter,Matrix.of_apply,row_query,star_mul]
    rw [mul_assoc,← mul_assoc (star (s i)),phase_star (hs i),one_mul]
  funext l
  simp only [poly,aggregate,he]

end Qatlib.Papers.OrderedSearch06.MainResults.General
