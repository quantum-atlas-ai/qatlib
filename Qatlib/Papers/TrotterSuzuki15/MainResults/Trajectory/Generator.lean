/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory.Pulse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Differentiating the full-space pulses on the finite number core
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang
open Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology
variable {I : Type} [Fintype I] [DecidableEq I]

namespace Fock
open WithLp


/-- The limiting pulse has the same finite Taylor estimate on every
low vector, with no residual cutoff parameter. -/
theorem Axis.taylor (a : Axis) {m : ℕ} {v : State} (hv : Low m v)
    (n : ℕ) (t : ℝ) :
    dist (a.pulse t v) (a.poly m n t v) ≤ weight (((m+2*n:ℕ):ℝ)*|t|) n * ‖v‖ := by
  apply le_of_tendsto ((a.pulse_limit t v).dist
    (tendsto_const_nhds (x := a.poly m n t v)))
  filter_upwards [eventually_ge_atTop (m+2*n)] with D hd
  exact a.poly_error hv n hd t

/-- Complexification agrees with scalar multiplication by a real
number on ℓ². -/
theorem real_smul_state (c : ℝ) (v : State) : (c:ℂ) • v = c • v := by
  ext i
  change (c:ℂ) • v i = c • v i
  exact Complex.coe_smul c _

/-- The first-degree polynomial is the prescribed finite-support
generator, evaluated in any sufficiently large number basis. -/
theorem Axis.linear_term (a : Axis) {m D : ℕ} {v : State} (hv : Low m v)
    (hd : m+2 ≤ D) (t : ℝ) : a.poly m 2 t v = v + t • lift (a.op D) v := by
  have he : lift (a.op (m+2*2)) v = lift (a.op D) v :=
    Local.eq a.locality hv (by omega) hd
  have h0 := hv.pad_cut (D := m+2*2) (by omega)
  simp only [poly,Finset.sum_range_succ,Finset.range_zero,Finset.sum_empty,
    zero_add,weight,pow_zero,pow_one,Nat.factorial_zero,Nat.factorial_one,
    Nat.cast_one,div_one,one_smul,lift_one,h0,he,real_smul_state]

/-- A unitary maps a linear approximation to one at the same distance. -/
theorem gate_remainder (U : Gate) (t : ℝ) (x v w : State) :
    ‖U x - U v - t • U w‖ = dist x (v + t • w) := by
  have he : t • U w = U (t • w) := by
    rw [← real_smul_state,← real_smul_state t w,map_smul]
  rw [he,← map_sub,← map_sub,U.norm_map,← sub_add_eq_sub_sub,dist_eq_norm]

/-- Derivative on the finite number core for every real time. In
particular the generator at zero is the original quadratic ladder
operator, independent of all larger cutoff choices. -/
theorem Axis.derivative (a : Axis) {m D : ℕ} {v : State} (hv : Low m v)
    (hd : m+2 ≤ D) (s : ℝ) :
    HasDerivAt (fun u => a.pulse u v) (a.pulse s (lift (a.op D) v)) s := by
  let K := ((((m+2*2:ℕ):ℝ))^2 / 2) * ‖v‖
  rw [hasDerivAt_iff_isLittleO_nhds_zero,Asymptotics.isLittleO_iff]
  intro ε hε
  have ht : Tendsto (fun t : ℝ => K*|t|) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_id (α := ℝ) (x := 𝓝 0)).abs.const_mul K
  filter_upwards [ht.eventually (gt_mem_nhds hε)] with t ht
  have h1 : dist (a.pulse t v) (v + t • lift (a.op D) v) ≤ K * |t| * |t| := by
    have h := a.taylor hv 2 t
    rw [a.linear_term hv hd t] at h
    exact h.trans_eq (by unfold K weight; norm_num; ring)
  have he : a.pulse (s+t) v = a.pulse s (a.pulse t v) := a.flow_add s t v
  rw [he,gate_remainder,Real.norm_eq_abs]
  exact h1.trans (mul_le_mul_of_nonneg_right ht.le (abs_nonneg _))

end Fock

end Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory
