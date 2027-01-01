/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory.TaylorLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Strong convergence of individual exponential pulses for every real duration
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


/-- Unitary matrices at successive cutoffs take convergent sequences
of inputs to the same limit as their limiting input. -/
theorem variable_input {U : Family} (hu : ∀ D, U D ∈ Matrix.unitaryGroup (Fin D) ℂ)
    {v : ℕ → State} {x y : State} (hv : Tendsto v atTop (𝓝 x))
    (h : Tendsto (fun D => lift (U D) x) atTop (𝓝 y)) :
    Tendsto (fun D => lift (U D) (v D)) atTop (𝓝 y) := by
  apply h.congr_dist
  refine squeeze_zero (fun D => dist_nonneg) (fun D => lift_dist (hu D) x (v D)) ?_
  simpa only [dist_self] using (tendsto_const_nhds (x := x)).dist hv

/-- Density of the finite number core and the norm-one bound extend
small-time convergence to the entire Hilbert space. -/
theorem Axis.small_limit (a : Axis) {t : ℝ} (ht : |t| ≤ 1/18) (v : State) :
    ∃ w : State, Tendsto (fun D => lift (a.block t D) v) atTop (𝓝 w) := by
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨m,hm⟩ := ((pad_cut_limit v).eventually
    (Metric.ball_mem_nhds v (by positivity : 0 < ε/3))).exists
  let z := pad m (cut m v)
  have he : dist z v < ε/3 := hm
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp (a.cauchy_low (pad_low m (cut m v)) ht)
    (ε/3) (by positivity)
  have hd (D) : dist (lift (a.block t D) z) (lift (a.block t D) v) < ε/3 :=
    (lift_dist (a.block_unitary t D) z v).trans_lt he
  refine ⟨N,fun D hD E hE => ?_⟩
  have hde : dist (lift (a.block t D) z) (lift (a.block t E) z) < ε/3 := hN D hD E hE
  exact (dist_triangle _ (lift (a.block t D) z) _).trans_lt (by
    rw [dist_comm _ (lift (a.block t D) z)]
    linarith [hd D,hd E,dist_triangle (lift (a.block t D) z) (lift (a.block t E) z)
      (lift (a.block t E) v)])

/-- The matrix exponentials satisfy the time-addition law before
passing to the limit. -/
theorem Axis.add_block (a : Axis) (s t : ℝ) (D : ℕ) :
    a.block (s+t) D = a.block s D * a.block t D := by
  unfold block
  rw [add_smul]
  exact Matrix.exp_add_of_commute _ _
    (((Commute.refl (a.op D)).smul_left s).smul_right t)

/-- Strong convergence is preserved under addition of two time steps. -/
theorem Axis.add_limit (a : Axis) {s t : ℝ}
    (hs : ∀ v : State, ∃ w, Tendsto (fun D => lift (a.block s D) v) atTop (𝓝 w))
    (ht : ∀ v : State, ∃ w, Tendsto (fun D => lift (a.block t D) v) atTop (𝓝 w))
    (v : State) : ∃ w, Tendsto (fun D => lift (a.block (s+t) D) v) atTop (𝓝 w) := by
  obtain ⟨x,hx⟩ := ht v
  obtain ⟨y,hy⟩ := hs x
  refine ⟨y,?_⟩
  simp only [add_block,lift_mul]
  exact variable_input (a.block_unitary s) hx hy

/-- The finite-dimensional kinetic and potential propagators
converge strongly for every real time, including negative pulses. -/
theorem Axis.strong_limit (a : Axis) (t : ℝ) (v : State) :
    ∃ w, Tendsto (fun D => lift (a.block t D) v) atTop (𝓝 w) := by
  obtain ⟨n,hn⟩ := exists_nat_gt (18*|t|)
  have hn' : (0:ℝ) < n := lt_of_le_of_lt (by positivity) hn
  let s := t / n
  have hs : |s| ≤ 1/18 := by
    rw [show s = t/n from rfl,abs_div,abs_of_pos hn',div_le_iff₀ hn']
    linarith
  have hi (i : ℕ) : ∀ z : State, ∃ w,
      Tendsto (fun D => lift (a.block (i*s) D) z) atTop (𝓝 w) := by
    induction i with
    | zero =>
      intro z
      refine ⟨z,?_⟩
      simpa only [Nat.cast_zero,zero_mul,block,zero_smul,NormedSpace.exp_zero,lift_one]
        using! pad_cut_limit z
    | succ i ih =>
      rw [Nat.cast_succ,add_mul,one_mul]
      exact a.add_limit ih (a.small_limit hs)
  have he : (n:ℝ)*s = t := mul_div_cancel₀ _ hn'.ne'
  simpa only [he] using hi n v

end Fock

end Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory
