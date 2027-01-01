/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.HermitianTrace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# An even trace controls every input to the evolution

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

/-- Parseval and the basis equations give an operator estimate without
selecting a simple or distinguished eigenvalue. -/
theorem hermitian_bound (hh : H.IsHermitian) (hb : 0 ≤ b)
    (he : ∀ i, |hh.eigenvalues i| ≤ b) (x : EuclideanSpace ℂ V) :
    ‖op H x‖ ≤ b*‖x‖ := by
  let e := hh.eigenvectorBasis
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow,← e.sum_sq_norm_inner_right x,← e.sum_sq_norm_inner_right (op H x),
    Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← test_hermitian hh,basis_level hh,inner_smul_left,norm_mul,RCLike.norm_conj,
    Complex.norm_real,Real.norm_eq_abs,mul_pow]
  exact mul_le_mul_of_nonneg_right ((sq_le_sq₀ (abs_nonneg _) hb).mpr (he i)) (sq_nonneg _)

/-- Trace-to-norm implication for a complex superposition and a real
symmetric generator, with the same threshold. -/
theorem trace_action (h : M.IsSymm) (hk : 0 < k) (hb : 0 ≤ b)
    (ht : Matrix.trace (M^(2*k)) ≤ b^(2*k)) (x : EuclideanSpace ℂ V) :
    ‖op (liftC M) x‖ ≤ b*‖x‖ :=
  hermitian_bound (liftC_hermitian h) hb (levels_bounded h hk hb ht) x

/-- Threshold for the unnormalized centered adjacency, shared by the
spectral and the rooted power tests. -/
def width (k : ℕ) (d : ℝ) := 8*Real.sqrt (k*d)

/-- A positive threshold. -/
theorem width_pos (hk : 0 < k) (hd : 0 < d) : 0 < width k d := by
  unfold width
  positivity

/-- The constant permits a geometric tail for every path length in
the interval [k,2k]. -/
theorem width_sq (k : ℕ) (hd : 0 ≤ d) : width k d ^ 2 = 64*k*d := by
  rw [width,mul_pow,Real.sq_sqrt (by positivity)]
  ring

/-- One common tail bound for the trace test and the entry tests. -/
theorem width_budget (hk : k ≤ r) (hr : r ≤ 2*k) (hd : 0 ≤ d) :
    (8*(r:ℝ)*d)^r ≤ width k d ^ (2*r) * (1/4:ℝ)^k := by
  rw [pow_mul,width_sq k hd]
  have hu : 8*(r:ℝ)*d ≤ 64*(k:ℝ)*d*(1/4) := by
    have hr' : (r:ℝ) ≤ 2*(k:ℝ) := by exact_mod_cast hr
    linarith [mul_le_mul_of_nonneg_right hr' hd]
  refine (pow_le_pow_left₀ (by positivity) hu r).trans ?_
  rw [mul_pow (64*(k:ℝ)*d)]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) hk) (by positivity)

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
