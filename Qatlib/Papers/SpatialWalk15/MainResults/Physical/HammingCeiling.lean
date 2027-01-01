/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.HammingGap
public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.HammingSize
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# No common initial state rescues reciprocal-degree search on Hamming graphs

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
namespace Hamming

variable {q r k : ℕ} {a b c d ε γ t : ℝ}


/-- A convenient explicit upper bound for the physical average. -/
def rateCeiling (q : ℕ) := 36/Real.sqrt q+96/q

/-- The graph degree grows more slowly than the square root of the order. -/
theorem relative_valency (hq : 3 ≤ q) :
    (valency q:ℝ)*ρ (q^3) ≤ 3/Real.sqrt q := by
  have hp : 0 < q := by omega
  have hr : 0 < Real.sqrt q := by positivity
  have ht : Real.sqrt ((q^3:ℕ):ℝ) = (q:ℝ)*Real.sqrt q := by
    rw [Nat.cast_pow,pow_succ _ 2,Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by positivity)]
  have he : (valency q:ℝ) ≤ 3*q := by
    rw [valency,Nat.cast_mul,Nat.cast_sub (by omega : 1 ≤ q),Nat.cast_ofNat,Nat.cast_one]
    linarith
  rw [ρ,ht,← div_eq_mul_inv]
  exact (div_le_div_of_nonneg_right he (by positivity)).trans_eq (by field_simp)

/-- At every time the prescribed rate has a vanishing uniform-input
probability at every vertex of the connected gapped family. -/
theorem uniform_ceiling (hq : 3 ≤ q) (i : Word q) (t : ℝ) :
    hit (graph q) i (1/(valency q:ℝ)) t ≤ 18/Real.sqrt q := by
  have hu := reciprocal_ceiling (regular q) (valency_pos hq) i t
  rw [order,ceilingProb] at hu
  have hp : 0 < q^3 := pow_pos (by omega) _
  have hi := rho_pos hp
  have ht : (ρ (q^3)+Real.sqrt (2*ρ (q^3)))^2 ≤ 6*ρ (q^3) := by
    nlinarith [pow_le_of_le_one hi.le (rho_le hp) (by decide : 2 ≠ 0),
      Real.sq_sqrt (show 0 ≤ 2*ρ (q^3) by positivity),
      sq_nonneg (ρ (q^3)-Real.sqrt (2*ρ (q^3)))]
  refine hu.trans ((mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg _)).trans ?_)
  calc
    _ = 6*((valency q:ℝ)*ρ (q^3)) := by ring
    _ ≤ 6*(3/Real.sqrt q) := mul_le_mul_of_nonneg_left (relative_valency hq) (by norm_num)
    _ = _ := by ring

/-- Even an input chosen with full knowledge of the graph and an
unrestricted, separate clock for each vertex satisfy this bound. -/
theorem arbitrary_ceiling (hq : 6 ≤ q) {ψ : EuclideanSpace ℂ (Word q)} (hx : ‖ψ‖ = 1)
    (τ : Word q → ℝ) :
    (∑ i, fromInput (graph q) i (1/(valency q:ℝ)) (τ i) ψ)/((q:ℝ)^3) ≤ rateCeiling q := by
  have hp : 0 < q := by omega
  have hn : 0 < Fintype.card (Word q) := by rw [order]; positivity
  have ht := (large_orbit hq).mean hn hx (1/(valency q:ℝ)) τ
    (fun i => uniform_ceiling (by omega : 3 ≤ q) i (τ i))
  rw [order,Nat.cast_pow] at ht
  refine ht.trans_eq ?_
  rw [rateCeiling,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow]
  congr 1
  · ring
  field_simp
  ring

/-- No positive constant persists at the uncorrected rate. -/
theorem ceiling_zero : Tendsto rateCeiling atTop (𝓝 0) := by
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  unfold rateCeiling
  simpa using ((Real.tendsto_sqrt_atTop.comp ht).const_div_atTop 36).add
    (ht.const_div_atTop 96)

end Hamming

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
