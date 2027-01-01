/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.Scatter
public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.TopNorm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A lower bound on the shift of the largest level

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

/-- A dispersed degree sequence forces a lower bound on the norm of
the uniform-state residual, independent of any tail law. -/
theorem Dispersed.residual (h : Dispersed G (1/2) b) (hb : 0 ≤ b)
    (hn : 0 < Fintype.card V) (hd : 0 < d) :
    (b/d)^2/8 ≤ ‖op (scaledGraph G d) (initial V) - initial V‖^2 := by
  rw [displacement_square _ hd]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h.variance hb d) (sq_nonneg _))
  rw [div_pow,div_pow,rho_sq]
  exact le_of_eq (by field_simp)

/-- Exact average displacement. In contrast to the degree spread, the
signed mean has a small second moment. -/
theorem mean_entry (G : SimpleGraph V) [DecidableRel G.Adj] (hn : 0 < Fintype.card V)
    (hd : 0 < scale (Fintype.card V) p) :
    ⟪initial V,op (free p G) (initial V)⟫_ℂ =
      1 + drift p G - ((1/(Fintype.card V:ℝ):ℝ):ℂ) := by
  rw [free_action G hd,inner_sub_right,inner_add_right,inner_smul_right,
    inner_smul_right,unit_inner (initial_norm hn),one_mul,mul_one,drift]

/-- Expand the squared residual in the prescribed uniform state. -/
theorem mean_residual (G : SimpleGraph V) [DecidableRel G.Adj] (hn : 0 < Fintype.card V)
    (hd : 0 < scale (Fintype.card V) p) :
    ‖op (free p G) (initial V) - initial V‖^2 =
      ‖op (free p G) (initial V)‖^2 - 1 - 2*(drift p G).re + 2/Fintype.card V := by
  rw [norm_sub_rev,norm_sub_sq (𝕜 := ℂ),initial_norm hn,mean_entry G hn hd]
  change (1:ℝ)^2 - 2*(1+drift p G-((1/(Fintype.card V:ℝ):ℝ):ℂ)).re +
    ‖op (free p G) (initial V)‖^2 = _
  rw [Complex.sub_re,Complex.add_re,Complex.one_re,Complex.ofReal_re]
  ring

/-- A high-probability obstruction to a narrow window about one comes
from the degree dispersion after controlling the mean separately. -/
theorem level_lower (h : Aligned (free p G) (initial V) v a t b)
    (hb : b ≤ 1/40) (hn : 0 < Fintype.card V) (hd : 0 < scale (Fintype.card V) p)
    (he : Dispersed G (1/2) c) (hc : 0 ≤ c) :
    1 + (c/scale (Fintype.card V) p)^2/8 - 2*‖drift p G‖ - 2/Fintype.card V ≤ a^2 := by
  have hx := h.norm_bound hb (initial V)
  rw [initial_norm hn,mul_one] at hx
  have hu : ‖op (free p G) (initial V)‖^2 ≤ a^2 :=
    pow_le_pow_left₀ (norm_nonneg _) hx 2
  have hv := he.residual hc hn hd
  change _ ≤ ‖op (free p G) (initial V) - initial V‖^2 at hv
  rw [mean_residual G hn hd] at hv
  linarith [(abs_le.mp (Complex.abs_re_le_norm (drift p G))).1]

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
