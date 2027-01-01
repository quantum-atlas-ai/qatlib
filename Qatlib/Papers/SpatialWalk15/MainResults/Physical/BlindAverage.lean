/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.BlindInput
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Averaging the input comparison over a common graph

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

/-- Additive amplitude allowance outside the two initial coordinates. -/
def inputError (a b ε : ℝ) := ε + 2*(|a| * (2*b+ε))

/-- A single squared measurement bound separated into three costs. -/
theorem initial_comparison (h : NearProjector (scaledGraph G d) (initial V) b)
    (hx : ‖x‖ = 1) (i : V) (a t : ℝ) :
    fromInput G i (a/d) t x ≤ 3*(hit G i (a/d) t + ‖x i‖^2 +
      inputError a b (ρ (Fintype.card V))^2) := by
  have hu : ‖⟪initial V,ket i⟫_ℂ‖ ≤ ρ (Fintype.card V) := by
    rw [initial_overlap,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (rho_pos (Fintype.card_pos_iff.mpr ⟨i⟩))]
  have he := h.blind (ket_norm i) hx hu a (-t)
  rw [read_ket i x,add_assoc (_+_) _ _] at he
  have hh (q r l : ℝ) : (q+r+l)^2 ≤ 3*(q^2+r^2+l^2) := by
    nlinarith [sq_nonneg (q-r),sq_nonneg (r-l),sq_nonneg (l-q)]
  change fromInput G i (a/d) t x ≤ 3*(fromInput G i (a/d) t (initial V)+_+_)
  rw [fromInput_eq,fromInput_eq]
  exact (pow_le_pow_left₀ (norm_nonneg _) he 2).trans (hh _ _ _)

/-- Bound for the average over all possible marks on a single graph.
The input and rate are common, the waiting times need not be. -/
theorem average_comparison [Nonempty V]
    (h : NearProjector (scaledGraph G d) (initial V) b) (hx : ‖x‖ = 1)
    (a : ℝ) (r : V → ℝ) :
    (∑ i, fromInput G i (a/d) (r i) x) / (Fintype.card V:ℝ) ≤
      3*((∑ i, hit G i (a/d) (r i))/(Fintype.card V:ℝ) +
        1/(Fintype.card V:ℝ) + inputError a b (ρ (Fintype.card V))^2) := by
  have he := Finset.sum_le_sum (s := Finset.univ) (fun i _ => initial_comparison h hx i a (r i))
  rw [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_add_distrib,
    ← EuclideanSpace.norm_sq_eq,hx,one_pow,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at he
  have hp : 0 < (Fintype.card V:ℝ) := by exact_mod_cast Fintype.card_pos
  rw [div_le_iff₀ hp]
  exact he.trans_eq (by field_simp)

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
