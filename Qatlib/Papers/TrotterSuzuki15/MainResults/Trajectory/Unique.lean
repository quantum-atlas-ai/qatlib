/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory.Core
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A unitary flow is uniquely determined by its number-core generator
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


variable {a : Axis} {U : ℝ → Gate}

/-- The infinitesimal law fixes every Taylor polynomial on low states. -/
theorem Evolves.poly (h : Evolves a U) {m : ℕ} {v : State} (hv : Low m v)
    (n : ℕ) (t : ℝ) :
    pfTaylorBefore (fun u => U u v) n t = a.poly m n t v := by
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' := Finset.mem_range.mp hj
  simp only [weight,h.iterated hv j (D := m+2*n) (by omega),h.zero,real_smul_state]

/-- Every candidate dynamics satisfies the same quantitative
Taylor bound, using only unitarity and the prescribed core action. -/
theorem Evolves.taylor (h : Evolves a U) {m : ℕ} {v : State} (hv : Low m v)
    (n : ℕ) (t : ℝ) :
    dist (U t v) (a.poly m n t v) ≤ weight (((m+2*n:ℕ):ℝ)*|t|) n * ‖v‖ := by
  have hx := Local.power_bound a.locality a.norm_le hv n le_rfl
  have hd (s : ℝ) (_ : s ∈ uIcc 0 t) :
      ‖iteratedDeriv n (fun u => U u v) s‖ ≤ ((m+2*n:ℕ):ℝ)^n * ‖v‖ := by
    rw [h.iterated hv n le_rfl,(U s).norm_map,norm_lift]
    exact hx
  rw [dist_eq_norm,← h.poly hv n t]
  refine (pf_taylor_before_norm_bound _ (h.smooth hv) n t _ (by positivity) hd).trans_eq ?_
  rw [weight,mul_pow]
  ring

/-- The Taylor polynomial converges to each candidate on a fixed
small time interval. This implies local uniqueness. -/
theorem Evolves.poly_limit (h : Evolves a U) {m : ℕ} {v : State} (hv : Low m v)
    {t : ℝ} (ht : |t| ≤ 1/18) :
    Tendsto (fun n => a.poly m n t v) atTop (𝓝 (U t v)) := by
  have hl := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (1/2 : ℝ))
    (by norm_num)).mul_const ‖v‖
  rw [zero_mul] at hl
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hl
  filter_upwards [eventually_ge_atTop m,eventually_gt_atTop 0] with n hn hn'
  rw [dist_comm]
  refine (h.taylor hv n t).trans (mul_le_mul_of_nonneg_right
    (geometric_weight hn' (by positivity) ?_) (norm_nonneg _))
  have hmn : (m:ℝ) ≤ n := by exact_mod_cast hn
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ (m:ℝ)+2*n)]

/-- The group on the entire Hilbert space is uniquely determined
at small times by the generator on its finite number vectors. -/
theorem Evolves.unique_small (h : Evolves a U) {t : ℝ} (ht : |t| ≤ 1/18) :
    U t = a.pulse t := by
  refine LinearIsometryEquiv.ext fun v => ?_
  have he (m : ℕ) : U t (pad m (cut m v)) = a.pulse t (pad m (cut m v)) :=
    tendsto_nhds_unique (h.poly_limit (pad_low m _) ht) (a.evolves.poly_limit (pad_low m _) ht)
  have hu := ((U t).continuous.tendsto v).comp (pad_cut_limit v)
  have hv := ((a.pulse t).continuous.tendsto v).comp (pad_cut_limit v)
  exact tendsto_nhds_unique (hu.congr he) hv

/-- Uniqueness of the actual position- and momentum-square propagators
at all real times. This identifies the Galerkin limit solely by the
unbounded generator on the finite number core. -/
theorem Evolves.unique (h : Evolves a U) : U = a.pulse := by
  funext t
  obtain ⟨n,hn⟩ := exists_nat_gt (18*|t|)
  have hn' : (0:ℝ) < n := lt_of_le_of_lt (by positivity) hn
  let s := t/n
  have hs : |s| ≤ 1/18 := by
    rw [show s = t/n from rfl,abs_div,abs_of_pos hn',div_le_iff₀ hn']
    linarith
  have hi (j : ℕ) : U (j*s) = a.pulse (j*s) := by
    induction j with
    | zero =>
      rw [Nat.cast_zero,zero_mul]
      exact LinearIsometryEquiv.ext fun v => (h.zero v).trans (a.evolves.zero v).symm
    | succ i ih =>
      rw [Nat.cast_succ,add_mul,one_mul]
      refine LinearIsometryEquiv.ext fun v => ?_
      rw [h.add,a.evolves.add,h.unique_small hs,ih]
  have he : (n:ℝ)*s = t := mul_div_cancel₀ _ hn'.ne'
  simpa only [he] using hi n

end Fock

end Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory
