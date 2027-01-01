/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.SparseRates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Uniform control at every rate outside the resonance interval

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
namespace Sparse

variable {m n k : ℕ} {a b c d t x ε δ η σ : ℝ}
variable {G : Sample m} {v y z : EuclideanSpace ℂ (Site m)} {i j : Site m}


/-- Outside the relevant magnitude interval the bare energy difference
dominates both the rate and the constant part. -/
theorem outside_gap (ha : 3/4 ≤ a) (hu : a ≤ 5/4)
    (hx : |x| < 1/2 ∨ 2 < |x|) : (|x|+1)/8 ≤ |1-x*a| := by
  have he : |x*a| = |x| * a := by rw [abs_mul,abs_of_pos (by linarith : 0 < a)]
  have ht : -|1-x*a| ≤ 1-x*a ∧ 1-x*a ≤ |1-x*a| :=
    abs_le.mp (le_refl _)
  rcases hx with h|h
  · nlinarith [le_abs_self (x*a),abs_nonneg x]
  have hd := abs_sub_le (x*a) 1 0
  rw [sub_zero,sub_zero,abs_one,abs_sub_comm (x*a) 1,he] at hd
  nlinarith

/-- On the bare marked state the residual only sees the outgoing column. -/
theorem Controls.bare (h : Controls G v a t) (i : Site m) (x : ℝ) :
    ‖op (shifted (probe G i x) 1) (ket i)‖ ≤ |x| * (2*small m^8) := by
  rw [shifted_eval,probe,map_add,_root_.add_apply,map_smul,_root_.smul_apply,mark_ket,
    Complex.ofReal_one,one_smul,add_sub_cancel_right,scale_norm]
  exact mul_le_mul_of_nonneg_left (h.first i) (abs_nonneg _)

/-- The exact top state has a small marked residual at every real rate. -/
theorem Controls.marked (h : Controls G v a t) (i : Site m) (x : ℝ) :
    ‖op (shifted (probe G i x) (x*a)) v‖ ≤ 2*small m^64 := by
  rw [shifted_eval,probe,map_add,_root_.add_apply,map_smul,_root_.smul_apply,
    h.principal.2.2.1,← mul_smul,Complex.ofReal_mul,add_sub_cancel_left,mark_value,
    norm_smul,ket_norm,mul_one]
  have he := h.component i
  rwa [← inner_conj_symm,read_ket,Complex.norm_conj] at he

/-- No restriction on the waiting time or the magnitude of x here. -/
theorem Controls.outside (h : Controls G v a t) (hx : |x| < 1/2 ∨ 2 < |x|)
    (i : Site m) (b : ℝ) :
    ‖⟪ket i,walk (probe G i x) b (initial (Site m))⟫_ℂ‖ ≤ 88*small m^7 := by
  have hh := probe_hermitian G i x
  have hu := ket_norm i
  have hv := h.principal.2.1
  have hp := small_pos h.1
  have hz : 0 ≤ 8*small m^7 := by positivity
  have hr : ‖ket i-ket i‖ ≤ 8*small m^7 := by rwa [sub_self,norm_zero]
  have hn : ‖ket i‖ ≤ 2 := by rw [hu]; norm_num
  have he := restore_amplitude hh h.aligned.1.2.1 hn hr h.input b
  let e := 2*(|x|+1)*small m^7
  have h₀ : ‖op (shifted (probe G i x) 1) (ket i)‖ ≤ e := by
    refine (h.bare i x).trans ?_
    unfold e
    linarith [mul_le_mul_of_nonneg_left (h.lower_power (by decide : 7 ≤ 8)) (abs_nonneg x)]
  have h₁ : ‖op (shifted (probe G i x) (x*a)) v‖ ≤ e := by
    refine (h.marked i x).trans ?_
    unfold e
    linarith [h.lower_power (by decide : 7 ≤ 64),mul_nonneg (abs_nonneg x) (pow_nonneg hp.le 7)]
  have ht := detuned_weight hh hn (show ‖v‖ ≤ 2 by linarith) h₀ h₁ b
  have hg := outside_gap h.aligned.levels.2.1 h.aligned.levels.2.2.1 hx
  have hm := (mul_le_mul_of_nonneg_right hg (norm_nonneg _)).trans ht
  have hk : ‖⟪ket i,walk (probe G i x) b v⟫_ℂ‖ ≤ 64*small m^7 := by
    apply le_of_mul_le_mul_left _ (show 0 < |x|+1 by positivity)
    unfold e at hm
    linarith
  linarith

end Sparse

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
