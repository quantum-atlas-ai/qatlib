/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.CubicBranch
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Pointwise control by the weighted energy of a discrete quotient

Ground-state and gap estimates for [AdiabVsAnn02],
arXiv:quant-ph/0201031v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation

open Qatlib.Papers.AdiabVsAnn02.MainResults
open Matrix Finset Real Filter Coherent Tunneling Triple ActionRate
open Qatlib.Papers.AdiabVsAnn02.MainResults.Tracking (position factor scale)
open scoped Topology ContDiff
variable {n m k i j q : ℕ} {s t a b c d x y z θ φ u v E C h ε δ κ : ℝ} {f g : ℕ → ℝ}

namespace TunnelingRate

open Qatlib.Papers.AdiabVsAnn02.MainResults.StrongField (clip clip_dot extend_clip)
variable {J : Set ℝ} {L M R ζ E₀ E₁ : ℝ} {w χ : ℕ → ℝ}
variable {r : ℝ}
variable {l : Filter ℕ} {U : Ultrafilter ℕ} {I J₁ : ℕ → ℕ}
  {X Y : ℕ → ℕ → ℝ} {S T Z A B K₁ K₂ : ℕ → ℝ} {α β γ : ℝ}
open Qatlib.Papers.AdiabVsAnn02.MainResults.Prefactor
  (margin band nearest nearest_nonneg margin_bounds potential_change)
variable {P : ℕ → Finset ℕ} {F G : ℝ → ℝ}

private theorem increment_sum (hij : i ≤ j) (hj : j ≤ n) (f : ℕ → ℝ) :
    (f j-f i)^2 ≤ (n:ℝ)*∑ k ∈ Ico i j, (f (k+1)-f k)^2 := by
  have hh := sum_mul_sq_le_sq_mul_sq (Ico i j) (fun _ => (1:ℝ))
    (fun k => f (k+1)-f k)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,Nat.card_Ico,
    sum_Ico_sub f hij] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right
    (by exact_mod_cast ((Nat.sub_le j i).trans hj)) (sum_nonneg fun _ _ => sq_nonneg _))

private theorem path_cost (hs : s ≤ 1) (hw : ∀ i, 0 < w i) (hd : 0 < d)
    (hij : i ≤ j) (hj : j ≤ n)
    (hc : ∀ k, i ≤ k → k ≤ j → d ≤ w k ∧ d ≤ nextBond n k s)
    (g : ℕ → ℝ) :
    d^3*(g j-g i)^2 ≤ (n:ℝ)*(∑ k ∈ range n, jump n s w g k) := by
  apply (mul_le_mul_of_nonneg_left (increment_sum hij hj g) (pow_pos hd 3).le).trans
  rw [mul_left_comm,mul_sum]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg n)
  have he : Ico i j ⊆ range n := fun k hk => mem_range.mpr ((mem_Ico.mp hk).2.trans_le hj)
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg he (fun _ _ _ => jump_nonneg hs hw _ _))
  apply sum_le_sum
  intro k hk
  obtain ⟨h₁,h₂⟩ := mem_Ico.mp hk
  obtain ⟨h₃,h₄⟩ := hc k h₁ h₂.le
  have h₅ := (hc (k+1) (by omega) h₂).1
  rw [jump,pow_succ,sq]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (mul_le_mul h₄ h₃ hd.le (hd.le.trans h₄)) h₅ hd.le
      (mul_nonneg (hd.le.trans h₄) (hw _).le)) (sq_nonneg _)

/-- Interpolate the estimates on all edges between two selected sites. -/
theorem ratio_cost (hn : 0 < n) (hs : s ≤ 1) (hw : ∀ i, 0 < w i) (hd : 0 < d)
    (hc : ∀ k, |zoom n a k| ≤ R →
      k < n ∧ χ k = 1 ∧ d ≤ w k ∧ d ≤ nextBond n k s)
    (hi : |zoom n a i| ≤ R) (hj : |zoom n a j| ≤ R) (f : ℕ → ℝ) :
    d^3*(f j/w j-f i/w i)^2 ≤ (n:ℝ)*variation n s w χ f := by
  have hm := (zoom_strict hn a).monotone
  have h₀ (k l : ℕ) (hk : |zoom n a k| ≤ R) (hl : |zoom n a l| ≤ R) (he : k ≤ l) :
      d^3*(f l/w l-f k/w k)^2 ≤ (n:ℝ)*variation n s w χ f := by
    have hu := hc k hk
    have hv := hc l hl
    have ht (m : ℕ) (h₁ : k ≤ m) (h₂ : m ≤ l) : d ≤ w m ∧ d ≤ nextBond n m s :=
      (hc m (abs_le.mpr ⟨(abs_le.mp hk).1.trans (hm h₁),(hm h₂).trans (abs_le.mp hl).2⟩)).2.2
    have hd' := path_cost hs hw hd he hv.1.le ht (fun p => χ p*f p/w p)
    rw [hu.2.1,hv.2.1,one_mul,one_mul] at hd'
    exact hd'
  rcases le_total i j with h|h
  · exact h₀ _ _ hi hj h
  rw [sub_sq_comm]
  exact h₀ _ _ hj hi h

/-- Normalized amplitude divided by the comparison wave. -/
def quotientAt (n : ℕ) (w f : ℕ → ℝ) (i : ℕ) := f i/w i/unitAt n

/-- After normalization the squared oscillation is still at most of
order n⁻¹ᐟ². A path length bound by n already suffices for this purpose. -/
theorem normalize_cost (hn : 0 < n) (hd : 0 < d)
    (he : d^3*(f j/w j-f i/w i)^2 ≤ (n:ℝ)*(C*step n^2)) :
    (quotientAt n w f j-quotientAt n w f i)^2 ≤ C/d^3*widthAt n := by
  rw [quotientAt,quotientAt,← sub_div,div_pow,unit_sq,
    div_le_iff₀ (width_pos hn),mul_assoc,← sq,width_sq,div_mul_eq_mul_div,le_div_iff₀ (pow_pos hd 3)]
  rw [mul_comm]
  apply he.trans_eq
  linear_combination C*step n*(size_step hn)

end TunnelingRate

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
