/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.RayProbability
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A complete graph as an exact test of the approximation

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

variable {G : SimpleGraph V} [DecidableRel G.Adj]

variable {l i j : V} {D : Finset V}

/-- Complete adjacency equals n times the uniform projector minus
identity. No diagonal self-loop is present. -/
theorem complete_raw (V : Type) [Fintype V] [DecidableEq V] :
    (⊤ : SimpleGraph V).adjMatrix ℂ =
      (Fintype.card V:ℂ) • target (initial V) - 1 := by
  ext i j
  have hn : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨i⟩
  rw [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,uniform_entry,mul_inv_cancel₀
    (by positivity),Matrix.one_apply,adjMatrix_apply]
  by_cases h : i = j <;> simp [h]

/-- In units of n, the top energy is one minus the missing self-loop. -/
theorem complete_scaled (V : Type) [Fintype V] [DecidableEq V] (hn : 0 < Fintype.card V) :
    scaledGraph (⊤ : SimpleGraph V) (Fintype.card V) =
      shifted (target (initial V)) (ρ (Fintype.card V)^2) := by
  rw [scaledGraph,complete_raw,smul_sub,smul_smul,Complex.ofReal_inv,
    Complex.ofReal_natCast,inv_mul_cancel₀ (by positivity),one_smul,shifted,rho_sq,one_div,
    Complex.ofReal_inv,Complex.ofReal_natCast]

/-- Restore the global shift exactly at arbitrary rates a/n. -/
theorem complete_hamiltonian (i : V) (a : ℝ) :
    shifted (graphWalk (⊤ : SimpleGraph V) i (a/(Fintype.card V:ℝ))) (a/Fintype.card V) =
      rankModel (initial V) (ket i) a := by
  have hn : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨i⟩
  rw [shifted,graphWalk,complete_raw,smul_sub,smul_smul,neg_mul,
    Complex.ofReal_div,Complex.ofReal_natCast,div_mul_cancel₀ _ (by positivity),
    neg_smul,neg_smul,rankModel,plusOracle,target_ket]
  abel

/-- The actual search probability is the exact two-projector formula
with the original uniform initial state. -/
theorem complete_hit (i : V) (a t : ℝ) :
    hit (⊤ : SimpleGraph V) i (a/(Fintype.card V:ℝ)) t =
      rankHit (initial V) (ket i) a t := by
  rw [hit,← read_ket,phase_read _ _ _ _ (a/(Fintype.card V:ℝ)),complete_hamiltonian,rankHit]

/-- At rate 1/n the finite initial overlap accounts for a correction
to the leading sine-squared trajectory. -/
theorem complete_curve (i : V) (t : ℝ) :
    hit (⊤ : SimpleGraph V) i (1/(Fintype.card V:ℝ)) t =
      1/(Fintype.card V:ℝ) + (1-1/(Fintype.card V:ℝ)) *
        Real.sin (t/Real.sqrt (Fintype.card V))^2 := by
  have hn : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨i⟩
  have he : ⟪ket i,initial V⟫_ℂ = (ρ (Fintype.card V):ℂ) := by rw [read_ket,initial_at]
  rw [complete_hit,rank_resonance (initial_norm hn) (ket_norm i) he (rho_pos hn),rho_sq,
    ρ,inv_mul_eq_div]

/-- Exact success at the proposed time on the complete graph. -/
theorem complete_peak (i : V) :
    hit (⊤ : SimpleGraph V) i (1/(Fintype.card V:ℝ)) (searchTime (Fintype.card V)) = 1 := by
  have hn : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨i⟩
  rw [complete_curve,searchTime,mul_div_cancel_right₀ _ (by positivity),Real.sin_pi_div_two]
  ring

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
