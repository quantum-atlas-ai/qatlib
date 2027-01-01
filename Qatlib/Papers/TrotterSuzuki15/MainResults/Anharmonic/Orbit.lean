/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Anharmonic.Filtration
public import Qatlib.Papers.TrotterSuzuki15.MainResults.Anharmonic.Termination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Strong polynomial conjugation for each individual pulse
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Anharmonic

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang Trajectory
open DomainFlow Coupled Symplectic Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology
variable {D : Type} [NormedAddCommGroup D] [InnerProductSpace ℂ D]
variable {x p A B : Operator D} {q n m : ℕ}


/-- Iterated commutators of two skew directions are skew. -/
theorem skew_iteration (ha : Skew A) (hb : Skew B) (j : ℕ) :
    Skew (iterate A j B) := by
  induction j with
  | zero => exact hb
  | succ j ih => rw [iterate_succ]; exact skew_bracket ha ih

/-- Real scaling preserves skew pairing. -/
theorem real_skew (ha : Skew A) (c : ℝ) : Skew (c • A) := by
  intro u v
  rw [LinearMap.smul_apply,LinearMap.smul_apply,← Complex.coe_smul,
    ← Complex.coe_smul,inner_smul_right,inner_smul_left,Complex.conj_ofReal,ha,mul_neg]

/-- The Taylor coefficients of a product conjugation are
skew whenever the seed observable is skew. -/
theorem skew_jet (gs : List (Flow D)) (hb : Skew B) (j : ℕ) :
    Skew (jet (gs.map Flow.gen) B j) := by
  induction gs generalizing j with
  | nil => cases j with
    | zero => exact hb
    | succ _ => exact skew_zero
  | cons g gs ih =>
    rw [List.map_cons,jet]
    refine skew_sum _ _ fun a _ => ?_
    exact real_skew (skew_iteration g.skew (ih _) _) _

variable {g : Flow D}

/-- The finite adjoint chain is sufficient for strong graph
differentiation. No common bound for chains of alternating
directions or for the full infinite Lie algebra is required. -/
theorem Ends.compatible (h : Ends g.gen B) (hb : Skew B) : Compatible g B := by
  obtain ⟨k,hk⟩ := h
  let H := fun j : Fin (k+1) => iterate g.gen j.val B
  have he : Stable g H := by
    refine ⟨fun j => skew_iteration g.skew hb _,fun j => ?_⟩
    unfold H
    rw [← iterate_succ]
    by_cases hj : j.val+1 < k+1
    · exact hull_mem H ⟨j.val+1,hj⟩
    rw [higher hk (by omega : k ≤ j.val+1)]
    exact Submodule.zero_mem _
  exact he.compatible 0

/-- Every skew polynomial in the canonical variables has the
strong derivative needed along each elementary group. -/
theorem Direction.compatible (h : Direction x p q g.gen) (hc : Relation x p)
    (hq : 2 ≤ q) (hb : Weighted x p q n B) (hs : Skew B) : Compatible g B :=
  (h.ends hc hq hb).compatible hs

/-- A single-pulse Taylor remainder in the original Hilbert
norm on D. The bound is evaluated only on the displaced input. -/
theorem Direction.remainder (h : Direction x p q g.gen) (hc : Relation x p)
    (hq : 2 ≤ q) (hb : Weighted x p q n B) (hs : Skew B)
    (v : D) (j : ℕ) {u C : ℝ} (hu : 0 ≤ u) (hC : 0 ≤ C)
    (ht : ∀ t ∈ Icc 0 u, ‖iterate g.gen j B (g.act (-t) v)‖ ≤ C) :
    ‖(conjugate g u B - DomainFlow.single g.gen B j u) v‖ ≤ C * Trajectory.weight u j := by
  let f := fun i s => conjugate g s (iterate g.gen i B) v
  have hf (i : ℕ) (s : ℝ) : HasDerivAt (f i) (f (i+1) s) s := by
    unfold f
    rw [iterate_succ]
    exact conjugate_derivative (h.compatible hc hq
      (h.iterated hc hq hb i) (skew_iteration g.skew hs i)) v s
  have hr := vector_taylor f hf j hu hC (by
    intro t ht'
    rw [show f j t = g.act t (iterate g.gen j B (g.act (-t) v)) from rfl,
      LinearIsometryEquiv.norm_map]
    exact ht t ht')
  have hz (i : ℕ) : f i 0 = iterate g.gen i B v := by
    simp only [f,conjugate_apply,neg_zero,g.zero]
  have h0 : f 0 u = conjugate g u B v := rfl
  simpa only [hz,h0,LinearMap.sub_apply,DomainFlow.single,LinearMap.sum_apply,
    LinearMap.smul_apply] using hr

/-- For a single pulse the polynomial identity is exact as
soon as the bracket chain ends. -/
theorem Direction.exact_single (h : Direction x p q g.gen) (hc : Relation x p)
    (hq : 2 ≤ q) (hb : Weighted x p q n B) (hs : Skew B)
    {j : ℕ} (hj : iterate g.gen j B = 0) {u : ℝ} (hu : 0 ≤ u) :
    conjugate g u B = DomainFlow.single g.gen B j u := by
  apply sub_eq_zero.mp
  apply LinearMap.ext
  intro v
  exact norm_le_zero_iff.mp (by
    have hh := h.remainder hc hq hb hs v j hu (le_refl 0) (by simp [hj])
    rwa [zero_mul] at hh)

end Qatlib.Papers.TrotterSuzuki15.MainResults.Anharmonic
