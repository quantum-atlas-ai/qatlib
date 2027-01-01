/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOACSP16.MainResults.Greedy.Moments
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# An absolute moment lower bound from two even moments

The estimate applies to a joint draw of the assignment on the
frozen sites and the predicate tables. No anti-concentration
claim for the square of a polynomial is needed.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults.Greedy

open Qatlib.Concepts.MonteCarloMean.FinDistBounds

private theorem scalar (h v x : ℝ) (hh : 0 ≤ h) :
    (16*v*h^2)*x^2 ≤ 32*h^3*|x| + (v^2*h^2)*x^2 + v^2*x^4 := by
  have b : 0 ≤ 2*h*|x| *(4*h-v*|x|)^2 + v^2*|x|^2*(h-|x|)^2 := by positivity
  have h4 : |x|^4 = x^4 := by rw [show (4:ℕ) = 2*2 by decide,pow_mul,sq_abs,← pow_mul]
  rw [← h4,← sq_abs x]
  linarith only [b]

variable {X : Type} [Fintype X]

/-- The lower bound remains valid for zero summands. -/
theorem absolute (L : FinDist X) (f : X → ℝ) {n v : ℝ} (hn : 0 ≤ n) (hv : 0 ≤ v)
    (hlo : v*n ≤ L.expect fun x => f x ^ 2)
    (hhi : (L.expect fun x => f x ^ 2) ≤ n)
    (h4 : (L.expect fun x => f x ^ 4) ≤ 4*n^2) :
    v^2/4 * Real.sqrt n ≤ L.expect fun x => |f x| := by
  let h := Real.sqrt n
  have hs : h^2 = n := Real.sq_sqrt hn
  have hh : 0 ≤ h := Real.sqrt_nonneg n
  rcases hh.eq_or_lt with hh'|hh'
  · change v^2/4 * h ≤ _
    rw [← hh',mul_zero,← Avg.constant L 0]
    exact Avg.mono L fun _ => abs_nonneg _
  have he := Avg.mono L fun x => scalar h v (f x) hh
  rw [Avg.mul,Avg.add,Avg.add,Avg.mul,Avg.mul,Avg.mul] at he
  rw [← hs] at hlo hhi h4
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 32*h^3)
  change _ * (v^2/4 * h) ≤ _
  linarith only [he,mul_le_mul_of_nonneg_left hlo (by positivity : 0 ≤ 16*v*h^2),
    mul_le_mul_of_nonneg_left hhi (by positivity : 0 ≤ v^2*h^2),
    mul_le_mul_of_nonneg_left h4 (sq_nonneg v),show 0 ≤ v^2*h^4 by positivity]

variable {P : Type} [Fintype P] [DecidableEq P] {m : ℕ}

/-- Expected absolute sum on a selected list of clauses.
The pointwise centering is over the predicate draws. The
second-moment floor may be averaged over the frozen bits. -/
theorem absolute_sum (M : FinDist X) (p : Fin m → FinDist P) (f : X → Fin m → P → ℝ)
    (S : Finset (Fin m)) {v : ℝ} (hv : 0 ≤ v)
    (hc : ∀ x i, (p i).expect (f x i) = 0) (hb : ∀ x i t, |f x i t| ≤ 1)
    (hl : ∀ i ∈ S, v ≤ M.expect fun x => (p i).expect fun t => f x i t ^ 2) :
    v^2/4 * Real.sqrt S.card ≤
      M.expect (fun x => (independentSampleLaw p).expect fun ω => |subtotal (f x) S ω|) := by
  let L := independentSampleLaw p
  let g (z : X × (Fin m → P)) := subtotal (f z.1) S z.2
  have h₂ : ∀ x, L.expect (fun ω => subtotal (f x) S ω ^ 2) =
      ∑ i ∈ S, (p i).expect (fun t => f x i t ^ 2) := fun x => second p _ (hc x) S
  have he : M.expect (fun x => L.expect fun ω => |subtotal (f x) S ω|) =
      (Avg.joint M L).expect fun z => |g z| := (Avg.nested M L (fun z => |g z|)).symm
  rw [he]
  refine absolute (Avg.joint M L) g (Nat.cast_nonneg S.card) hv ?_ ?_ ?_
  · rw [Avg.nested]
    simp only [g,h₂]
    rw [Avg.collect M S (fun i x => (p i).expect fun t => f x i t ^ 2)]
    exact le_trans (le_of_eq (by simp [mul_comm] : v * (S.card:ℝ) = ∑ _ ∈ S, v))
      (Finset.sum_le_sum hl)
  · rw [Avg.nested]
    exact (Avg.mono M (fun x => second_le p _ (hc x) (hb x) S)).trans_eq (Avg.constant M _)
  · rw [Avg.nested]
    exact (Avg.mono M (fun x => fourth p _ (hc x) (hb x) S)).trans_eq (Avg.constant M _)

end Qatlib.Papers.QAOACSP16.MainResults.Greedy
