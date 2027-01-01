/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.EscapeBand
public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.OutsideRoot
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A uniform geometric estimate valid beyond the excluded band

We study the Hamiltonian and search guarantees of [ChakrabortyEtAl2016].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.SpatialWalk15.MainResults.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
open MeasureTheory
open SimpleGraph hiding degree
open scoped Classical
namespace Forest
open Common

variable {V : Type} [Fintype V] [DecidableEq V] {i j k v w u z : V}
variable {G A : SimpleGraph V} {r n m R L : ℕ} {p : unitInterval}
variable {a b c d ε δ η σ : ℝ}
open Sparse (degree degree_pos small small_pos small_pow small_limit window)
variable {S D : Finset V} {x y z₀ f g : V → ℝ} {q t B M K C L₀ : ℝ}
variable {E : ℝ}
variable {u₀ : ℕ → ℝ} {κ : ℝ}

/-- Iterate an inhomogeneous one-sided estimate over a finite interval. -/
theorem iterate_bound {F : ℕ → ℝ} (ht : 0 ≤ t) (hu : t < 1) (ha : 0 ≤ a)
    (hr : r+n ≤ L) (hs : ∀ j < L, F j ≤ t*F (j+1)+a) :
    F r ≤ t^n * F (r+n) + a/(1-t) := by
  have hp : 0 < 1-t := by linarith
  induction n generalizing r with
  | zero => simp only [pow_zero,one_mul,Nat.add_zero]; exact le_add_of_nonneg_right (by positivity)
  | succ n ih =>
    have he := mul_le_mul_of_nonneg_left (ih (r := r+1) (by omega)) ht
    rw [show r+1+n = r+(n+1) by omega] at he
    have hf : (1-t)*(a/(1-t)) = a := mul_div_cancel₀ _ hp.ne'
    rw [pow_succ]
    linarith [hs r (by omega)]

/-- Damping data used twice, first on the norm and then on the
signed radial message. -/
structure Damped (m : ℕ) (E q t : ℝ) : Prop where
  /-- Characteristic root. -/
  root : E = q+1/q
  /-- Nonzero root. -/
  nz : q ≠ 0
  /-- Nonnegative majorant. -/
  nonneg : 0 ≤ t
  /-- Strict contraction. -/
  strict : t < 1
  /-- Direct bound. -/
  bound : |q| ≤ t
  /-- Includes the operator loss from variable branching. -/
  loss : |q| * (1+3*widthAt m) ≤ t
  /-- Exponential decay over half the available depth. -/
  tail : t^m ≤ widthAt m^2

/-- Choose one majorant for all admissible energies and all sufficiently
large orders. The root itself depends only on the common energy. -/
theorem damping (hk : 0 < κ) (hu : κ ≤ 1) :
    ∃ t : ℝ, 0 ≤ t ∧ t < 1 ∧ ∀ᶠ m in atTop,
      ∀ E : ℝ, 2+κ < |E| → ∃ q, Damped m E q t := by
  let t := 1-κ/8
  have ht : 0 ≤ t := by unfold t; linarith
  have ht' : t < 1 := by unfold t; linarith
  have hh := tendsto_pow_const_mul_const_pow_of_lt_one 12 ht ht'
  refine ⟨t,ht,ht',?_⟩
  filter_upwards [eventually_gt_atTop 0,
    width_limit.eventually (gt_mem_nhds (show 0 < κ/24 by positivity)),
    hh.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1))] with m hm hw hh'
  intro E he
  obtain ⟨q,hq,hb,he'⟩ := contracting_root hk hu he
  refine ⟨q,he',hq,ht,ht',by unfold t; linarith,?_,?_⟩
  · have hl := mul_le_mul_of_nonneg_right (show |q| ≤ 1 by linarith) (tolerance_pos hm).le
    unfold t
    linarith
  · rw [widthAt,← pow_mul,small_pow,le_div_iff₀ (by positivity),mul_comm]
    exact hh'.le

end Forest

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
