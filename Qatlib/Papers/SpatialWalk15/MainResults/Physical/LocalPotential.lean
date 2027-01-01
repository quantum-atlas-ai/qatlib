/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.LocalSeries
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The local energy induced by an oracle at a marked site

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

/-- A potential marks w and sees only the return to w through the
first three short walks. It may include other distant sites. -/
def LocalPotential (K P : Matrix V V ℂ) (w : EuclideanSpace ℂ V) :=
  op P w = w ∧ op P (op K w) = 0 ∧
    op P (op (K^2) w) = ((‖op K w‖^2:ℝ):ℂ) • w ∧ op P (op (K^3) w) = 0

/-- Local energy at a single marked site. -/
def localEnergy (K : Matrix V V ℂ) (w : EuclideanSpace ℂ V) := 1 + ‖op K w‖^2

/-- Action of the whole potential on a single local trial state. -/
theorem LocalPotential.action (h : LocalPotential H A w) (a : ℝ) :
    op A (localState H w a) = ((1+‖op H w‖^2/a^2:ℝ):ℂ) • w := by
  rw [localState,map_add,map_add,map_add,map_smul,map_smul,map_smul,
    h.1,h.2.1,h.2.2.1,h.2.2.2,smul_zero,smul_zero,add_zero,add_zero,
    ← mul_smul,Complex.ofReal_add,Complex.ofReal_one,Complex.ofReal_div,Complex.ofReal_pow a,
    inv_pow,← div_eq_inv_mul,add_smul,one_smul]

/-- The residual separates into a fourth-power term and a scalar term. -/
theorem LocalPotential.equation (h : LocalPotential H A w) (ha : 1 ≤ a) :
    op (shifted (H+A) a) (localState H w a) =
      ((a:ℂ)⁻¹)^3 • op (H^4) w + ((1+‖op H w‖^2/a^2-a:ℝ):ℂ) • w := by
  rw [shifted_eval,map_add,_root_.add_apply,add_sub_right_comm,
    ← shifted_eval,local_telescope H w ha,h.action,Complex.ofReal_sub,sub_smul]
  abel

/-- The scalar remainder is quadratic in the return probability. -/
theorem second_return (hb : 0 ≤ b) :
    |1+b/(1+b)^2-(1+b)| ≤ 2*b^2 := by
  have he : 1+b/(1+b)^2-(1+b) = -(b^2*((2+b)/(1+b)^2)) := by
    field_simp
    ring
  rw [he,abs_neg,abs_of_nonneg (by positivity)]
  have hu : (2+b)/(1+b)^2 ≤ 2 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  exact (mul_le_mul_of_nonneg_left hu (sq_nonneg b)).trans_eq (mul_comm _ _)

/-- Error at the local energy, valid for arbitrary real short-walk
couplings, with no unknown spectral inputs. -/
theorem LocalPotential.error (h : LocalPotential H A w) (hw : ‖w‖ = 1) :
    ‖op (shifted (H+A) (localEnergy H w)) (localState H w (localEnergy H w))‖ ≤
      ‖op (H^4) w‖ + 2*(‖op H w‖^2)^2 := by
  have ha : 1 ≤ localEnergy H w := le_add_of_nonneg_right (sq_nonneg _)
  rw [h.equation ha]
  refine (norm_add_le _ _).trans (add_le_add (local_factor ha 3 _) ?_)
  rw [scale_norm,hw,mul_one]
  exact second_return (sq_nonneg _)

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
