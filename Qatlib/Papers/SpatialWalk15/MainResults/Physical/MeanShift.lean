/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.TotalNoise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A second test for the diagonal energy error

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

/-- Second moment of the diagonal perturbation in the uniform state. -/
theorem drift_variance (V : Type) [Fintype V] [DecidableEq V] (p : unitInterval)
    (hn : 0 < Fintype.card V) (hd : 0 < scale (Fintype.card V) p) :
    mean p (fun G : SimpleGraph V => ‖drift p G‖^2) ≤
      2/((Fintype.card V:ℝ)*scale (Fintype.card V) p) := by
  simp_rw [drift_eq,Complex.norm_real,Real.norm_eq_abs,sq_abs,div_pow,div_eq_inv_mul]
  rw [mean_mul]
  refine (mul_le_mul_of_nonneg_left (total_second V p) (by positivity)).trans_eq ?_
  field_simp

/-- The square of the target tolerance for the additional test. -/
theorem drift_budget (n : ℕ) (p : unitInterval) (hd : 0 < scale n p) :
    (ρ n * spread n p)^2 = 64*depth n/((n:ℝ)*scale n p) := by
  have hn : (n:ℝ) ≠ 0 := by
    intro he
    rw [scale,he,zero_mul] at hd
    exact lt_irrefl 0 hd
  rw [mul_pow,rho_sq,spread,div_pow,width_sq _ hd.le]
  field_simp

/-- Probability that the energy shift from the uniform direction is
too large, distinct from the rooted power tests. -/
theorem drift_tail (V : Type) [Fintype V] [DecidableEq V] (p : unitInterval)
    (hn : 0 < Fintype.card V) (hk : 0 < depth (Fintype.card V))
    (hd : 0 < scale (Fintype.card V) p) :
    chance p {G : SimpleGraph V | ¬ ‖drift p G‖ ≤ ρ (Fintype.card V)*spread (Fintype.card V) p} ≤
      (1/32:ℝ)/depth (Fintype.card V) := by
  let n := Fintype.card V
  have hs : 0 < spread n p := div_pos (width_pos hk hd) hd
  apply le_of_mul_le_mul_left _ (pow_pos (mul_pos (rho_pos hn) hs) 2)
  refine (markov p _ (fun G => ‖drift p G‖^2) (fun _ => sq_nonneg _)
    (fun _ h => pow_le_pow_left₀ (mul_pos (rho_pos hn) hs).le (le_of_not_ge h) 2)).trans ?_
  refine (drift_variance V p hn hd).trans_eq ?_
  rw [drift_budget _ _ hd]
  field_simp
  ring

/-- With high probability the uniform diagonal error is bounded by
the product of the one-site amplitude and the spectral error scale. -/
theorem HighDegree.drift {f : ℕ → unitInterval} (h : HighDegree f) :
    Whp f (fun n G => ‖drift (f n) G‖ ≤ ρ n*spread n (f n)) := by
  rw [whp_iff]
  have hu : Tendsto (fun n => (depth n:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp depth_limit
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_
    (hu.const_div_atTop (1/32:ℝ))
  filter_upwards [eventually_gt_atTop 0,depth_eventually,h.1] with n hn hk hd
  simpa only [Fintype.card_fin] using drift_tail (Fin n) (f n)
    (by simpa) (by simpa) (by simpa)

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
