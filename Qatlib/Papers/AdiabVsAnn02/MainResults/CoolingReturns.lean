/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.CoolingEntropy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Restoring every return to the band

A path stopped on upward exit omits successful trajectories which
come back later. This comparison pays at most the uniform entrance
estimate for each possible return time and charges rejected proposals.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Annealing.Barrier

open Real Finset
open scoped Classical
variable {n k v : ℕ} {δ : ℝ} {H : ℕ → ℝ} {l : List Bath}
variable {G : Bits n → Prop} {f g : Bits n → ℝ}

private theorem compare (hn : 0 < n) (H : ℕ → ℝ) (b : Bath) (z : Bits n) (d : ℝ)
    (hz : f z ≤ g z + d) (hy : ∀ i, f (flip i z) ≤ g (flip i z)+d) :
    uniformStep H b f z ≤ uniformStep H b g z + d := by
  have h (i : Fin n) :
      propose (lift H) b z (flip i z) f ≤ propose (lift H) b z (flip i z) g + d := by
    have ha := b.bounds (lift H (flip i z)-lift H z)
    unfold propose
    dsimp only
    linarith only [mul_le_mul_of_nonneg_left hz (sub_nonneg.mpr ha.2),
      mul_le_mul_of_nonneg_left (hy i) ha.1]
  have hh := sum_le_sum (s := univ) (fun i _ => h i)
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hh
  unfold uniformStep
  exact (div_le_div_of_nonneg_right hh (Nat.cast_nonneg n)).trans_eq
    (by rw [add_div,mul_div_cancel_left₀ d (by positivity : (n:ℝ) ≠ 0)]; rfl)

private theorem high (hn : 0 < n) (H : ℕ → ℝ) (b : Bath) (z : Bits n)
    (hz : v < hammingWeight z) (d : ℝ) (hf : ∀ y, v ≤ hammingWeight y → f y ≤ d) :
    uniformStep H b f z ≤ d := by
  have h (i : Fin n) : v ≤ hammingWeight (flip i z) := by
    have hh := flip_weight i z
    cases he : z i <;> simp [he,bitToNat] at hh <;> omega
  have hh := sum_le_sum (s := univ) (fun i _ => propose_le
    (lift H) b z (flip i z) (hf z hz.le) (hf _ (h i)))
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hh
  exact (div_le_div_of_nonneg_right hh (Nat.cast_nonneg n)).trans_eq
    (mul_div_cancel_left₀ d (by positivity : (n:ℝ) ≠ 0))

/-- Starting at or above k, any visit to a target of weight at most k
is covered by the initial excursion and a uniform allowance for all
subsequent reentries. -/
theorem with_returns (hn : 0 < n) (ht : Top H k v) (hb : Band n k v δ)
    (hc : Cooled l) (hG : ∀ z, G z → hammingWeight z ≤ k)
    (z : Bits n) (hz : k ≤ hammingWeight z) :
    hit (uniformStep H) G l z ≤ visit H k v l z +
      (l.length:ℝ)*(l.length+1:ℝ)*exp (-(δ^2)*(n:ℝ)) := by
  induction l generalizing z with
  | nil =>
    by_cases h : G z
    · rw [immediate _ _ _ _ _ (le_antisymm (hG z h) hz)]
      simp [hit,h]
    · simpa [hit,h] using (visit_bounds hn H k v [] z).1
  | cons b l ih =>
    have hl := (List.pairwise_cons.mp hc).2
    have hu := (visit_bounds hn H k v (b::l) z).1
    have hp := exp_pos (-(δ^2)*(n:ℝ))
    have hd := mul_nonneg (Nat.cast_nonneg (α := ℝ) l.length) hp.le
    rcases hz.eq_or_lt with h|h
    · rw [immediate _ _ _ _ _ h.symm]
      exact (hit_bounds (uniform_bounded hn H) G (b::l) z).2.trans
        (le_add_of_nonneg_right (by positivity))
    have hnot : ¬ G z := fun e => h.not_ge (hG z e)
    rw [hit,ite_eq_right hnot]
    rcases le_or_gt (hammingWeight z) v with hh|hh
    · have hy (i : Fin n) : k ≤ hammingWeight (flip i z) := by
        have he := flip_weight i z
        cases hx : z i <;> simp [hx,bitToNat] at he <;> omega
      have he := compare hn H b z _ (ih hl z hz) (fun i => ih hl _ (hy i))
      rw [active_step _ _ _ _ ⟨h,hh⟩,List.length_cons,Nat.cast_succ]
      linarith only [he,hd,hp]
    · have hr (y : Bits n) (hy : v ≤ hammingWeight y) :
          hit (uniformStep H) G l y ≤ (l.length+1:ℝ)^2*exp (-(δ^2)*(n:ℝ)) := by
        linarith only [ih hl y (ht.1.trans hy),entrance hn ht hb hl y hy]
      have he := high hn H b z hh _ hr
      rw [List.length_cons,Nat.cast_succ]
      linarith only [he,hu,hd,hp]

end Qatlib.Papers.AdiabVsAnn02.MainResults.Annealing.Barrier
