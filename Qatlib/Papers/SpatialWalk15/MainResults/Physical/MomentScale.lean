/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.MatrixPaths
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Moment bounds with the expected degree scale np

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
variable {x z b d a t : ℝ} {ι : Type} [Fintype ι]

/-- The scale np used by the paper. The mean vertex degree itself is
(n−1)p for a loopless graph. -/
def scale (n : ℕ) (p : unitInterval) := (n:ℝ)*p

/-- Balanced weights give the even-moment bound (8kd)^k, where d=np. -/
theorem PathEstimate.even {f : SimpleGraph V → ℝ} (h : PathEstimate p (2*k) f)
    (hk : 0 < k) (hd : 2*(k:ℝ) ≤ scale (Fintype.card V) p) :
    |mean p f| ≤ (8*(k:ℝ)*scale (Fintype.card V) p)^k := by
  let d := scale (Fintype.card V) p
  have hu : 0 < 2*(k:ℝ) := by positivity
  have h₀ : 0 < d := hu.trans_le hd
  let x := Real.sqrt (d/(2*k))
  let z := (p:ℝ)*(2*k)/d
  have hx : 1 ≤ x := Real.one_le_sqrt.mpr ((one_le_div hu).mpr hd)
  have he : x^2 = d/(2*k) := Real.sq_sqrt (by positivity)
  have hp : (p:ℝ) = z*x^2 := by
    rw [he]
    unfold z
    field_simp
  have hn : (Fintype.card V:ℝ)*z = (↑(2*k:ℕ):ℝ) := by
    rw [Nat.cast_mul,Nat.cast_ofNat]
    unfold z
    rw [← mul_div_assoc,← mul_assoc]
    change d*(2*k)/d = _
    field_simp
  have hz : 0 ≤ z := div_nonneg (mul_nonneg p.2.1 hu.le) h₀.le
  refine (h.bound hz hx hp.le hn.le).trans_eq ?_
  rw [pow_mul,mul_pow,he,Nat.cast_mul,Nat.cast_ofNat]
  change (d/(2*k) * (2*(2*k:ℝ))^2)^k = (8*(k:ℝ)*d)^k
  congr 1
  field_simp
  ring

/-- Expected trace of an even power of unscaled centered adjacency. -/
theorem trace_moment (V : Type) [Fintype V] [DecidableEq V]
    (p : unitInterval) (hk : 0 < k) (hd : 2*(k:ℝ) ≤ scale (Fintype.card V) p) :
    mean p (fun G : SimpleGraph V => Matrix.trace (centered p G ^ (2*k))) ≤
      (Fintype.card V:ℝ)*(8*(k:ℝ)*scale (Fintype.card V) p)^k := by
  simp only [Matrix.trace,Matrix.diag_apply]
  rw [mean_sum]
  refine (Finset.sum_le_sum fun i _ => (le_abs_self _).trans
    ((closed_path p i _).even hk hd)).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

/-- Expected high even power of the unnormalized amplitude at a fixed
vertex, with r repeated paths of length m on each side. -/
theorem coordinate_moment (p : unitInterval) (v : V) (m r : ℕ)
    (hk : 0 < r*m) (hd : 2*(↑(r*m):ℝ) ≤ scale (Fintype.card V) p) :
    mean p (fun G => rowSum p G v m ^ (2*r)) ≤
      (8*(↑(r*m):ℝ)*scale (Fintype.card V) p)^(r*m) := by
  have hu := rooted_power p v m (2*r)
  rw [Nat.mul_assoc] at hu
  exact (le_abs_self _).trans (hu.even hk hd)

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
