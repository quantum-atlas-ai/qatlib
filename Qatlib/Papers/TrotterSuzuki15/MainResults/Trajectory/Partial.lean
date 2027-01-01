/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory.SeriesCriterion
public import Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory.Geometric
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A finite-order trajectory estimate with an independent residual bound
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


/-- A partial sum needs geometric control only up to the finite
order actually evaluated. This distinction matters at a top cutoff. -/
theorem partial_geometric {N n q : ℕ} {d B y : ℝ} (hd : 0 ≤ d)
    (hB : 0 ≤ B) (hy : 0 ≤ y) (hr : ratio N d B ≤ 1/2) {b : ℕ → ℝ}
    (hb : ∀ j, j < n → b j ≤ B^j*y) :
    (∑ i ∈ Finset.range (n-q), rate N d b (q+i)) ≤ (ratio N d B)^q * 2 * y := by
  have hr0 : 0 ≤ ratio N d B := by unfold ratio; positivity
  have hr1 : ratio N d B < 1 := by linarith
  have h := ((summable_geometric_of_lt_one hr0 hr1).mul_left
    ((ratio N d B)^q)).mul_right y
  have he : (1-ratio N d B)⁻¹ ≤ 2 := by
    rw [inv_le_iff_one_le_mul₀ (by linarith)]
    linarith
  calc
    _ ≤ ∑ i ∈ Finset.range (n-q), (ratio N d B)^q * (ratio N d B)^i * y := by
      refine Finset.sum_le_sum fun i hi => ?_
      have hi' := Finset.mem_range.mp hi
      rw [← pow_add]
      exact rate_geometric N _ hd hB hy (hb _ (by omega))
    _ ≤ ∑' i : ℕ, (ratio N d B)^q * (ratio N d B)^i * y :=
      h.sum_le_tsum _ (by intros; positivity)
    _ ≤ _ := by
      rw [tsum_mul_right,tsum_mul_left,tsum_geometric_of_lt_one hr0 hr1]
      gcongr

/-- Removing the initial q terms of a finite prefix polynomial leaves
only the measured coefficients of orders q through n−1. -/
theorem measured_partial {hs : List (Matrix I I ℂ)} {v : Space I} {t s : ℝ}
    (hs' : s ∈ Icc 0 t) {N : ℕ} (hN : 0 < N)
    (xs : List (Matrix I I ℂ)) (hlen : xs.length ≤ N) {X : Matrix I I ℂ}
    (hx : Letter hs X) (hxs : ∀ Y ∈ xs, Letter hs Y)
    {q n : ℕ} (hn : q ≤ n) {u d : ℝ} (hu : u ∈ Icc 0 d) :
    ‖onState (orbit hs.sum v s) (pfConjTrunc xs X n u - pfConjTrunc xs X q u)‖ ≤
      ∑ i ∈ Finset.range (n-q), rate N d (beta hs v t) (q+i) := by
  let L := onState (orbit hs.sum v s)
  let a := fun j : ℕ => L (u^j • pfConjCoeff xs X j)
  have he (r : ℕ) : L (pfConjTrunc xs X r u) = ∑ j ∈ Finset.range r, a j := by
    rw [pfConjTrunc,Finset.sum_range,map_sum]
  have hsum := Finset.sum_range_add a q (n-q)
  rw [Nat.add_sub_of_le hn] at hsum
  change ‖L _‖ ≤ _
  rw [map_sub,he,he,hsum,add_sub_cancel_left]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  exact (beta_profile hs v t).term_le (beta_nn _ _ _) hN xs hlen hx hxs _ hs' hu

/-- Uniform residual term for n retained Taylor orders, with cutoff
operator bound M, prefix length at most N and step length d. -/
def residual (M : ℝ) (N n : ℕ) (d : ℝ) :=
  weight (N*(2*M*d)) n * M

/-- Remaining conjugation orders can be estimated in operator norm,
even when the projected Lie relations no longer apply to them. -/
theorem measured_residual (xs : List (Matrix I I ℂ)) {N : ℕ} (hlen : xs.length ≤ N)
    {M : ℝ} (hxs : ∀ Y ∈ xs, Yᴴ = -Y ∧ ‖Y‖ ≤ M)
    {X : Matrix I I ℂ} (hx : ‖X‖ ≤ M) {z : Space I} (hz : ‖z‖ ≤ 1)
    (n : ℕ) {u d : ℝ} (hu : u ∈ Icc 0 d) :
    ‖onState z (pfConjWord xs X u - pfConjTrunc xs X n u)‖ ≤ residual M N n d := by
  have hM := (norm_nonneg _).trans hx
  obtain ⟨hu,hd⟩ := hu
  have hd0 := hu.trans hd
  refine (norm_state _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hz).trans ?_)
  refine (remainder xs X n u hxs).trans ?_
  rw [abs_of_nonneg hu,residual,weight,weight]
  gcongr

end Fock

end Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory
