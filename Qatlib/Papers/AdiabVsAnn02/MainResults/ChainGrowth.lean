/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.SpinEdges
public import Mathlib.Data.Nat.Factorial.BigOperators
public import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The product of the physical spin couplings

Taking the complete product retains a factorial in the denominator
of the growth estimate. Replacing every edge by a single worst-case
coupling would lose the exponential scale.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Tunneling

open Finset Real Coherent
variable {n w : ℕ}

/-- Each allowed neighboring edge has unscaled weight between one and n. -/
theorem edge_range (hw : w < n) : 1 ≤ edge n w ∧ edge n w ≤ (n:ℝ) := by
  have ha : (w:ℝ)+1 ≤ n := by exact_mod_cast hw
  have hb : 1 ≤ (n:ℝ)-w := by linarith
  have hc : 0 ≤ (n:ℝ)-w := by linarith
  have hd : 1 ≤ (w:ℝ)+1 := by simp
  unfold edge
  constructor
  · apply le_sqrt_of_sq_le
    simpa only [one_pow,one_mul] using mul_le_mul hd hb zero_le_one (by positivity)
  · apply sqrt_le_iff.mpr
    rw [sq]
    exact ⟨by positivity,mul_le_mul ha (sub_le_self _ (by positivity)) hc (by positivity)⟩

/-- The product of the n consecutive spin-edge weights equals n!. -/
theorem edge_product (n : ℕ) : ∏ i ∈ range n, edge n i = (n.factorial:ℝ) := by
  have hp : 0 ≤ ∏ i ∈ range n, edge n i := prod_nonneg fun _ _ => sqrt_nonneg _
  have he (i : ℕ) (hi : i ∈ range n) :
      edge n i ^2 = ((i:ℝ)+1)*(((n-1-i:ℕ):ℝ)+1) := by
    have h := mem_range.mp hi
    have hv : 0 < (n:ℝ)-i := sub_pos.mpr (by exact_mod_cast h)
    rw [edge,sq_sqrt (by positivity),Nat.cast_sub (by omega : i ≤ n-1),
      Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one]
    ring
  have hf : ∏ i ∈ range n, ((i:ℝ)+1) = (n.factorial:ℝ) := by
    exact_mod_cast prod_range_add_one_eq_factorial n
  apply (sq_eq_sq₀ hp (by positivity)).mp
  rw [← prod_pow,prod_congr rfl he,prod_mul_distrib,
    prod_range_reflect (fun i : ℕ => (i:ℝ)+1) n,hf,sq]

private theorem interval_le {f : ℕ → ℝ} (h : ∀ i < n, 1 ≤ f i)
    {a b : ℕ} (hb : b ≤ n) :
    ∏ i ∈ Ico a b, f i ≤ ∏ i ∈ range n, f i := by
  have hs : Ico a b ⊆ range n := fun i hi =>
    mem_range.mpr ((mem_Ico.mp hi).2.trans_le hb)
  exact prod_le_prod_of_subset_of_one_le₀ hs
    (fun i hi => zero_le_one.trans (h i (mem_range.mp (hs hi))))
    (fun i hi _ => h i (mem_range.mp hi))

private theorem full_product {C : ℝ} (hc : 1 ≤ C) (n : ℕ) :
    ∏ i ∈ range n, (C*n/edge n i) ≤ (C*exp 1)^n := by
  rw [prod_div_distrib,prod_const,card_range,edge_product,mul_pow,mul_pow,
    mul_div_assoc,← exp_nat_mul,mul_one]
  exact mul_le_mul_of_nonneg_left (pow_div_factorial_le_exp (n:ℝ) (by positivity) n)
    (pow_nonneg (zero_le_one.trans hc) _)

/-- A forward component estimate on each edge gives an exponential
bound on the ratio between any two ordered layers. -/
theorem chain_growth {C : ℝ} (hc : 1 ≤ C) {x : Fin (n+1) → ℝ} (hx : ∀ i, 0 < x i)
    (he : ∀ i : Fin n, edge n i.val*x i.succ ≤ C*n*x i.castSucc)
    (j k : Fin (n+1)) (hjk : j ≤ k) : x k ≤ (C*exp 1)^n*x j := by
  let f := fun i => C*n/edge n i
  have hf (i : ℕ) (hi : i < n) : 1 ≤ f i := by
    have hp := zero_lt_one.trans_le (edge_range hi).1
    exact (one_le_div hp).mpr ((edge_range hi).2.trans
      (le_mul_of_one_le_left (by positivity) hc))
  have hs (i : Fin n) : x i.succ ≤ f i.val*x i.castSucc := by
    unfold f
    rw [div_mul_eq_mul_div,le_div_iff₀ (zero_lt_one.trans_le (edge_range i.isLt).1),mul_comm]
    exact he i
  have hb : x k ≤ (∏ i ∈ Ico j.val k.val, f i)*x j := by
    induction k using Fin.induction with
    | zero =>
      have hj : j=0 := le_antisymm hjk (Fin.zero_le _)
      simp [hj]
    | succ i ih =>
      rcases hjk.eq_or_lt with h|h
      · simp [h]
      have hw : j.val ≤ i.val := Nat.le_of_lt_succ (show j.val < i.val+1 from h)
      have hu : j ≤ i.castSucc := hw
      have ht := mul_le_mul_of_nonneg_left (ih hu) (zero_le_one.trans (hf _ i.isLt))
      apply (hs i).trans
      rw [Fin.val_succ,prod_Ico_succ_top hw]
      exact ht.trans_eq (by rw [Fin.val_castSucc]; ring)
  exact hb.trans (mul_le_mul_of_nonneg_right
    ((interval_le hf (Nat.le_of_lt_succ k.isLt)).trans (full_product hc n)) (hx _).le)

end Qatlib.Papers.AdiabVsAnn02.MainResults.Tunneling
