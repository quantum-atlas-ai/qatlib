/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow.Residual
public import Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory.Prefix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Strong adjoint expansions on a common invariant domain
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang Trajectory
open Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology
variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℂ D]

/-- At every positive truncation order an empty prefix gives
exactly the initial seed. -/
theorem truncation_empty (B : Operator D) {n : ℕ} (hn : 0 < n) (u : ℝ) :
    truncation [] B n u = B := by
  rw [truncation,Finset.sum_eq_single (⟨0,hn⟩ : Fin n)]
  · simp [jet]
  · intro j _ hj
    have hpos : 0 < j.val := Nat.pos_of_ne_zero fun h => hj (Fin.ext h)
    obtain ⟨i,hi⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    rw [hi,jet,smul_zero]
  · simp

variable {hs : List (Flow D)} {V : Submodule ℝ (Operator D)}
  {N : ℕ} {u d : ℝ} {f : Flow D}

/-- Equality of the adjoint expansion with actual conjugation on
the domain. The proof controls one displaced input at a time, with
no operator-norm Taylor series for an unbounded generator. -/
theorem Regular.expansion (h : Regular hs V) (hc : Controlled hs N d) (hu : u ∈ Icc 0 d)
    (xs : List (Flow D)) (hx : ∀ x ∈ xs, Fraction hs x) (hn : xs.length ≤ N)
    (hf : Fraction hs f) (v : D) :
    Tendsto (fun n => truncation (xs.map Flow.gen) f.gen n u v) atTop
      (𝓝 (transport xs u f.gen v)) := by
  induction xs generalizing v with
  | nil =>
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hpos
    rw [List.map_nil,truncation_empty _ hpos]
    rfl
  | cons g xs ih =>
    have hg := hx g List.mem_cons_self
    have hw (x) (he : x ∈ xs) := hx x (List.mem_cons_of_mem _ he)
    rw [List.length_cons] at hn
    obtain ⟨b,hb,hm,hlim⟩ := hc g hg v
    let z := fun n => conjugate g u (truncation (xs.map Flow.gen) f.gen n u) v
    let y := fun n => truncation ((g::xs).map Flow.gen) f.gen n u v
    have hz : Tendsto z atTop (𝓝 (transport (g::xs) u f.gen v)) :=
      (g.act u).continuous.continuousAt.tendsto.comp
        (ih hw (by omega) (g.act (-u) v))
    have he : Tendsto (fun n => z n - y n) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      exact squeeze_zero (fun _ => norm_nonneg _)
        (h.residual hg xs hw hf hn v hu hb hm) hlim
    simpa only [sub_sub_cancel,sub_zero] using hz.sub he

/-- An actual prefix error measured at v is bounded by its
source series tail. The auxiliary bound used for convergence is
absent from the right side. -/
theorem Regular.prefix_bound (h : Regular hs V) (hc : Controlled hs N d)
    (hN : 0 < N) (hu : u ∈ Icc 0 d) (xs : List (Flow D))
    (hx : ∀ x ∈ xs, Fraction hs x) (hn : xs.length ≤ N)
    (hf : Fraction hs f) {v : D} {b : ℕ → ℝ} (hm : Measured hs v b)
    (hb : ∀ j, 0 ≤ b j) (q : ℕ)
    (hsu : Summable fun i => rate N d b (q+i)) :
    ‖transport xs u f.gen v - truncation (xs.map Flow.gen) f.gen q u v‖ ≤
      series q N d b := by
  let a := fun j => u^j • jet (xs.map Flow.gen) f.gen j v
  have he (n : ℕ) : truncation (xs.map Flow.gen) f.gen n u v =
      ∑ i ∈ Finset.range n,a i := by
    rw [truncation,Finset.sum_range]
    simp only [a,LinearMap.sum_apply,LinearMap.smul_apply]
  have ht := h.expansion hc hu xs hx hn hf v
  simp only [he] at ht ⊢
  exact limit_tail a ht q hsu fun i => hm.rate hb hN xs hx hn hf (q+i) hu

end Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow
