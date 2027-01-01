/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.TieBudget
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Comparison of the actual finite transition with one product update

The comparison charges only the probability of the exceptional
strip under a conditional reference law. The continuation payoff
can already incorporate all remaining actual transitions.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Annealing.Ties

open Finset
variable {n : ℕ} {r : ℝ} {p : Fin n → ℝ} {f : Bits n → ℝ}

/-- The exact finite energy on strings. -/
def energy (z : Bits n) := cost n (hammingWeight z)

private theorem away (hn : 4 ≤ n) (i : Fin n) (z : Bits n)
    (hz : ¬7*hammingWeight z ≤ 3*n) :
    energy z = zeros z ∧ energy (flip i z) = zeros (flip i z) := by
  have h := flip_weight i z
  have h₁ : bitToNat (z i) ≤ 1 := by cases z i <;> simp [bitToNat]
  exact ⟨cost_right (by omega) (by omega),cost_right (by omega) (by omega)⟩

private theorem discrepancy (hn : 4 ≤ n) (hf : Payoff f) (c : Choice (Fin n)) (z : Bits n) :
    |step energy flip c f z-step zeros flip c f z| ≤ tilt n (hammingWeight z) := by
  by_cases hz : 7*hammingWeight z ≤ 3*n
  · have h₁ := step_bounded energy flip c f hf z
    have h₂ := step_bounded zeros flip c f hf z
    rw [abs_le]
    constructor <;> linarith [h₁.1,h₁.2,h₂.1,h₂.2,tilt_low hz]
  · obtain ⟨h₁,h₂⟩ := away hn c.site z hz
    simp only [step,propose,h₁,h₂,sub_self,abs_zero]
    exact (tilt_pos _ _).le

/-- One exact proposal differs from the updated comparison product
by an exponentially small amount for an arbitrary bounded payoff. -/
theorem proposal_error (hn : 4 ≤ n) (hf : Payoff f) (hp : Balanced r p)
    (hr : 0 ≤ r) (c : Choice (Fin n)) :
    |avg (ones p) (step energy flip c f)-avg (ones (update c p)) f| ≤ (255/256:ℝ)^n := by
  rw [← reference_update]
  apply le_trans _ (rare hp hr)
  unfold avg
  rw [← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun z _ => ?_
  have hx := law_nonneg (hp.physical hr) z
  rw [← mul_sub,abs_mul,abs_of_nonneg hx]
  exact mul_le_mul_of_nonneg_left (discrepancy hn hf c z) hx

private theorem average (p : Fin n → ℝ) (b : Bath) (f : Bits n → ℝ) :
    avg p (uniformStep (cost n) b f) =
      (∑ i : Fin n, avg p (step energy flip ⟨i,b⟩ f))/n := by
  unfold avg uniformStep
  simp only [← mul_div_assoc,mul_sum,← sum_div]
  rw [sum_comm]
  rfl

private theorem average_bound (hn : 0 < n) (F E : Fin n → ℝ) (a b c : ℝ)
    (h : ∀ i, |F i-c| ≤ a+b*E i) :
    |(∑ i, F i)/n-c| ≤ a+b*((∑ i, E i)/n) := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have he : (∑ i, F i)/n-c = (∑ i, (F i-c))/n := by
    rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,sub_div]
    field_simp
  rw [he,abs_div,abs_of_pos hp]
  apply (div_le_div_of_nonneg_right
    ((abs_sum_le_sum_abs _ _).trans (sum_le_sum (s := univ) (fun i _ => h i))) hp.le).trans_eq
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_sum]
  field_simp

/-- A uniform step transfers a test bound at the new rate to one
at the old rate, charging the rare strip once and contracting the
coefficient of the marginal error. -/
theorem transfer (hn : 4 ≤ n) (hf : Payoff f) (hp : Balanced r p)
    {b : Bath} (hb : b.rate ≤ r) (a d c : ℝ)
    (h : ∀ q : Fin n → ℝ, Balanced b.rate q → |avg (ones q) f-c| ≤ a+d*error b.rate q) :
    |avg (ones p) (uniformStep (cost n) b f)-c| ≤
      ((255/256:ℝ)^n+a)+d*(factor n b.rate*error b.rate p) := by
  rw [average,← contraction (by omega)]
  refine average_bound (by omega) _ _ _ _ _ (fun i => ?_)
  have he := proposal_error hn hf hp (b.rate_bounds.1.trans hb) ⟨i,b⟩
  have hu := h _ (balanced_next hp hb i)
  exact (abs_sub_le _ _ _).trans ((add_le_add he hu).trans_eq (add_assoc _ _ _).symm)

end Qatlib.Papers.AdiabVsAnn02.MainResults.Annealing.Ties
