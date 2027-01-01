/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.Crowding
public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.LocalDegrees
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Degree spread forces a lower bound on the principal energy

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

variable {G : SimpleGraph V}

omit [DecidableEq V] in
/-- No narrow window contains half the degrees, so the mean squared
distance from every real center is bounded below. -/
theorem Dispersed.variance (h : Dispersed G (1/2) b) (hb : 0 ≤ b) (d : ℝ) :
    (Fintype.card V:ℝ)*b^2/8 ≤ ∑ i, (valence G i-d)^2 := by
  let P := fun i => |valence G i-d| ≤ b/2
  have hc : tally P < 1/2*Fintype.card V := by
    apply h P
    intro i j hi hj
    have hu := abs_sub_le (valence G i) d (valence G j)
    rw [abs_sub_comm d (valence G j)] at hu
    unfold P at hi hj
    linarith
  have hv : ∀ i, (b/2)^2 ≤ (valence G i-d)^2 + (if P i then (1:ℝ) else 0)*(b/2)^2 := by
    intro i
    by_cases he : P i
    · rw [ite_eq_left he,one_mul]
      exact le_add_of_nonneg_left (sq_nonneg _)
    rw [ite_eq_right he,zero_mul,add_zero,← sq_abs (valence G i-d)]
    exact pow_le_pow_left₀ (by positivity) (le_of_not_ge he) _
  have hh := Finset.sum_le_sum (s := Finset.univ) fun i _ => hv i
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Finset.sum_add_distrib,← Finset.sum_mul] at hh
  unfold tally at hc
  linarith [mul_le_mul_of_nonneg_right hc.le (sq_nonneg b)]

/-- Pointwise residual of the uniform state at fixed reciprocal scale. -/
theorem scaled_displacement (G : SimpleGraph V) [DecidableRel G.Adj] (hd : 0 < d) (i : V) :
    (op (scaledGraph G d) (initial V)-initial V) i =
      ((ρ (Fintype.card V)/d*(valence G i-d):ℝ):ℂ) := by
  rw [PiLp.sub_apply,scaledGraph,map_smul,_root_.smul_apply,PiLp.smul_apply,smul_eq_mul,
    at_vertex,adjMatrix_mulVec_apply,initial_at]
  simp_rw [initial_at]
  rw [Finset.sum_const,G.card_neighborFinset_eq_degree,nsmul_eq_mul,valence_eq]
  have hp : (d:ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  push_cast
  field_simp

/-- The norm of the physical residual sees the vertex average of all
squared degree deviations, exactly scaled. -/
theorem displacement_square (G : SimpleGraph V) [DecidableRel G.Adj] (hd : 0 < d) :
    ‖op (scaledGraph G d) (initial V)-initial V‖^2 =
      (ρ (Fintype.card V)/d)^2 * ∑ i, (valence G i-d)^2 := by
  rw [EuclideanSpace.norm_sq_eq,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [scaled_displacement G hd,Complex.norm_real,Real.norm_eq_abs,sq_abs,mul_pow]

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
