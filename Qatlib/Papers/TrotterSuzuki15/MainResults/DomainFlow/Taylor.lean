/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow.Regular
public import Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow.Product
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Single-pulse conjugation remainders without bounded generators
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang Trajectory
open Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology
variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℂ D]

open scoped ContDiff

/-- A Taylor estimate with a sharp factorial on a possibly
incomplete common domain. Only the scalar-parameter curve is
embedded in the completion, leaving the generator purely algebraic. -/
theorem vector_taylor (f : ℕ → ℝ → D)
    (hd : ∀ n s, HasDerivAt (f n) (f (n+1) s) s)
    (n : ℕ) {u C : ℝ} (hu : 0 ≤ u) (hc : 0 ≤ C)
    (hder : ∀ s ∈ Icc 0 u, ‖f n s‖ ≤ C) :
    ‖f 0 u - ∑ j : Fin n,weight u j.val • f j.val 0‖ ≤ C * weight u n := by
  let L : D →L[ℝ] UniformSpace.Completion D := UniformSpace.Completion.toComplL
  have hl (v : D) : ‖L v‖ = ‖v‖ := UniformSpace.Completion.norm_coe _
  have h (j : ℕ) (s : ℝ) : HasDerivAt (fun t => L (f j t)) (L (f (j+1) s)) s :=
    L.hasFDerivAt.comp_hasDerivAt _ (hd j s)
  have hi (j : ℕ) :
      iteratedDeriv j (fun t => L (f 0 t)) = fun t => L (f j t) := by
    induction j with
    | zero => rw [iteratedDeriv_zero]
    | succ j ih => rw [iteratedDeriv_succ,ih]; exact funext fun s => (h j s).deriv
  have hf : ContDiff ℝ ∞ (fun t => L (f 0 t)) := by
    apply contDiff_of_differentiable_iteratedDeriv
    intro j _
    rw [hi]
    exact fun s => (h j s).differentiableAt
  have hr := pf_taylor_before_norm_bound _ hf n u C hc (by
    intro s hs
    rw [hi,hl]
    exact hder s (by simpa only [uIcc_of_le hu] using hs))
  rw [Fin.sum_univ_eq_sum_range (fun j => weight u j • f j 0) n]
  simpa only [pfTaylorBefore,hi,← map_smul,← map_sum,← map_sub,hl,
    abs_of_nonneg hu,weight,mul_div_assoc] using hr

/-- Strong derivative of an actual conjugation by one of the
groups. Its velocity is the conjugated bracket on the same domain. -/
theorem conjugate_derivative {g : Flow D} {Y : Operator D}
    (hy : Compatible g Y) (v : D) (t : ℝ) :
    HasDerivAt (fun u => conjugate g u Y v) (conjugate g t (ad g.gen Y) v) t := by
  have hd : HasDerivAt (fun u => Y (g.act (-u) v))
      (-(Y (g.gen (g.act (-t) v)))) t := by
    simpa only [Flow.scale,neg_one_mul,LinearMap.neg_apply,neg_one_smul,map_neg]
      using hy.scale (-1) v t
  rw [conjugate_apply]
  change HasDerivAt _ (g.act t (g.gen (Y (g.act (-t) v)) -
    Y (g.gen (g.act (-t) v)))) t
  rw [sub_eq_add_neg,add_comm]
  exact g.moving hd

/-- Measured remainder of the first n conjugation terms. The
derivative bound uses the orbit under this single inverse pulse. -/
theorem Regular.remainder {hs : List (Flow D)} {V : Submodule ℝ (Operator D)}
    (h : Regular hs V) {g : Flow D} (hg : Fraction hs g) {Y : Operator D} (hy : Y ∈ V)
    (v : D) (n : ℕ) {u C : ℝ} (hu : 0 ≤ u) (hc : 0 ≤ C)
    (hb : ∀ s ∈ Icc 0 u, ‖iterate g.gen n Y (g.act (-s) v)‖ ≤ C) :
    ‖(conjugate g u Y - single g.gen Y n u) v‖ ≤ C * weight u n := by
  let f := fun j s => conjugate g s (iterate g.gen j Y) v
  have hf (j : ℕ) (s : ℝ) : HasDerivAt (f j) (f (j+1) s) s := by
    unfold f
    rw [iterate_succ]
    exact conjugate_derivative (h.test hg (h.iterate_mem hg hy j)) v s
  have hr := vector_taylor f hf n hu hc (by
    intro s hs'
    rw [show f n s = g.act s (iterate g.gen n Y (g.act (-s) v)) from rfl,
      LinearIsometryEquiv.norm_map]
    exact hb s hs')
  have hz (j : ℕ) : f j 0 = iterate g.gen j Y v := by
    simp only [f,conjugate_apply,neg_zero,g.zero]
  have h0 : f 0 u = conjugate g u Y v := rfl
  simpa only [hz,h0,LinearMap.sub_apply,single,LinearMap.sum_apply,
    LinearMap.smul_apply] using hr

end Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow
