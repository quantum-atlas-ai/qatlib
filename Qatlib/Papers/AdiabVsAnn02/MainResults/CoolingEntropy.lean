/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.CoolingMass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Entropic cost of an excursion

For a band of width at least δn ending at least δn below half
weight, the ratio of layer sizes is at most exp(−δ²n). This
suppression bounds both a visit from the upper entrance and the
probability of starting on the wrong side of the target.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Annealing.Barrier

open Finset Real
variable {n k v j : ℕ} {δ : ℝ} {H : ℕ → ℝ} {l : List Bath}

/-- A band separated from half weight, with macroscopic width. -/
def Band (n k v : ℕ) (δ : ℝ) : Prop :=
  0 < δ ∧ k ≤ v ∧ v ≤ n ∧ (v:ℝ) ≤ (1/2-δ)*n ∧ δ*n+k ≤ (v:ℝ)

private theorem one_step (hδ : 0 < δ) (hj : j < n) (hh : (j:ℝ)+1 ≤ (1/2-δ)*n) :
    size n j ≤ exp (-δ)*size n (j+1) := by
  have hp : 0 < (n:ℝ)-j := sub_pos.mpr (by exact_mod_cast hj)
  have hr : (j:ℝ)+1 ≤ exp (-δ)*((n:ℝ)-j) := by
    have hh' := mul_le_mul_of_nonneg_right (add_one_le_exp (-δ)) hp.le
    linarith only [hh,hh',mul_nonneg hδ.le (Nat.cast_nonneg (α := ℝ) j),
      mul_nonneg hδ.le (Nat.cast_nonneg (α := ℝ) n)]
  apply le_of_mul_le_mul_right _ hp
  rw [layer_step]
  exact (mul_le_mul_of_nonneg_left hr (size_nonneg n (j+1))).trans_eq (by ring)

private theorem chain (hδ : 0 < δ) (hj : j ≤ v) (hv : v ≤ n)
    (hh : (v:ℝ) ≤ (1/2-δ)*n) : size n j ≤ exp (-δ)^(v-j)*size n v := by
  induction v, hj using Nat.le_induction with
  | base => simp
  | succ v hj ih =>
    have hw : (v:ℝ)+1 ≤ (1/2-δ)*n := by simpa using hh
    have he := one_step hδ (by omega : v < n) hw
    apply (ih (by omega) (by linarith)).trans
    rw [Nat.succ_sub hj,pow_succ,mul_assoc]
    exact mul_le_mul_of_nonneg_left he (by positivity)

/-- Every layer at or below the target is exponentially smaller
than the entrance, uniformly in all integer rounding choices. -/
theorem size_decay (hb : Band n k v δ) (hj : j ≤ k) :
    size n j ≤ exp (-(δ^2)*(n:ℝ))*size n v := by
  obtain ⟨hδ,hk,hv,hh,hd⟩ := hb
  have hw := hj.trans hk
  apply (chain hδ hw hv hh).trans
  refine mul_le_mul_of_nonneg_right ?_ (size_nonneg _ _)
  rw [← exp_nat_mul,exp_le_exp,Nat.cast_sub hw]
  have hu : δ*n ≤ (v:ℝ)-j := by linarith [show (j:ℝ) ≤ k by exact_mod_cast hj]
  linarith only [mul_le_mul_of_nonneg_left hu hδ.le]

/-- Excursion success starting at or above the entrance. -/
theorem entrance (hn : 0 < n) (ht : Top H k v) (hb : Band n k v δ)
    (hc : Cooled l) (z : Bits n) (hz : v ≤ hammingWeight z) :
    visit H k v l z ≤ (l.length+1:ℝ)*exp (-(δ^2)*(n:ℝ)) := by
  rcases hz.eq_or_lt with h|h
  · have hv := hb.2.2.1
    have he : size n v*visit H k v l z ≤ ∑ y : Bits n, visit H k v l y := by
      rw [size,sum_mul]
      apply sum_le_sum
      intro y _
      by_cases hy : hammingWeight y=v
      · simp [mark,visit,hy,h]
      · simpa [mark,hy] using (visit_bounds hn H k v l y).1
    apply le_of_mul_le_mul_left _ (size_pos hv)
    exact (he.trans (excursion_mass hn ht hc)).trans
      ((mul_le_mul_of_nonneg_left (size_decay hb le_rfl)
        (by positivity : 0 ≤ (l.length+1:ℝ))).trans_eq (by ring))
  rw [outside H _ _ ht.1 (by omega)]
  positivity

/-- The initial fair mass of each layer at or below the target. -/
theorem fair_layer (hb : Band n k v δ) (hj : j ≤ k) :
    (1/2:ℝ)^n*size n j ≤ exp (-(δ^2)*(n:ℝ)) := by
  have h := size_decay hb hj
  refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (1/2:ℝ)^n)).trans ?_
  rw [mul_left_comm]
  exact mul_le_of_le_one_right (exp_pos _).le (fair_size n v)

end Qatlib.Papers.AdiabVsAnn02.MainResults.Annealing.Barrier
