/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.SymmetricEnds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A signed trial vector for Eq. (20)

Changing sign on the right preserves all probabilities. The energy
changes only across the single edge at the cut. Its exact coefficient
includes the full binomial factor from Eq. (18).
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Tunneling

open Matrix Coherent Finset
variable {n q : ℕ} {s : ℝ}

/-- Flip the sign strictly to the right of the cut. -/
def flip (v : Fin (n+1) → ℝ) (i : Fin (n+1)) :=
  if i.val ≤ cut n then v i else -v i

/-- Flipping the sign preserves every probability. -/
theorem flip_sq (v : Fin (n+1) → ℝ) (i) : (flip v i)^2 = (v i)^2 := by
  unfold flip
  split <;> simp

/-- A balanced distribution makes the signed trial vector orthogonal. -/
theorem flip_dot (v : Fin (n+1) → ℝ) : v ⬝ᵥ (flip v) = imbalance v := by
  unfold dotProduct imbalance flip
  apply sum_congr rfl
  intro i _
  split <;> ring

private theorem upper_shift (v : Fin (n+1) → ℝ) (hk : cut n < n) :
    mean v (upper n) - mean (flip v) (upper n) =
      edge n (cut n) * v ⟨cut n,by omega⟩ * v ⟨cut n+1,by omega⟩ := by
  rw [mean,mean,← sum_sub_distrib,sum_eq_single_of_mem
    (⟨cut n,by omega⟩ : Fin (n+1)) (mem_univ _)]
  · simp only [upper_apply,dite_eq_left hk,flip,le_refl,ite_true,
      Nat.not_succ_le_self,ite_false]
    ring
  · intro i _ hi
    have hh : i.val ≠ cut n := fun e => hi (Fin.ext e)
    simp only [upper_apply]
    split
    · by_cases h : i.val ≤ cut n
      · simp [flip,h,show i.val+1 ≤ cut n by omega]
      · simp [flip,h,show ¬i.val+1 ≤ cut n by omega]
    · ring

private theorem mean_formula (q : ℕ) (s : ℝ) (v : Fin (n+1) → ℝ) :
    mean v (symH q n s) =
      (1-s)*(Nat.choose (n-1) 2:ℝ)*((n:ℝ)/2*(∑ i, (v i)^2)-2*mean v (upper n)) +
        s*∑ i, (v i)^2 * cost13 q n i.val := by
  have ho : mean v 1 = ∑ i, (v i)^2 := by simp only [mean,one_mulVec,sq]
  rw [symH,spinH0,unitDriver,sub_eq_add_neg _ (spinSx n),← neg_one_smul ℝ (spinSx n),symHP,
    mean_add,mean_smul,mean_smul,mean_smul,mean_add,mean_smul,mean_smul,ho,
    mean_diag,spin_split,mean_add,mean_transpose]
  ring

/-- Exact difference between the energies of the two trial vectors. -/
theorem energy_shift (q : ℕ) (s : ℝ) (v : Fin (n+1) → ℝ) (hk : cut n < n) :
    mean (flip v) (symH q n s) - mean v (symH q n s) =
      4*hopping n (cut n) s * v ⟨cut n,by omega⟩ * v ⟨cut n+1,by omega⟩ := by
  simp only [mean_formula,flip_sq,hopping]
  linarith only [congrArg (fun a => (1-s)*(Nat.choose (n-1) 2:ℝ)*a) (upper_shift v hk)]

/-- Both components crossing the cut are exponentially small.
The energy change is bounded by their product times the edge scale. -/
theorem shift_bound (hq : 3 ≤ q) (hn : 10000 ≤ n) (hs : s ∈ Set.Icc (0:ℝ) 1)
    {v : Fin (n+1) → ℝ} (hv : Ground (symH q n s) v)
    (he : symH q n s *ᵥ v = mean v (symH q n s) • v) :
    mean (flip v) (symH q n s) - mean v (symH q n s) ≤
      4*(n:ℝ)^3*rate^(2*(n/100)) := by
  obtain ⟨hi,hj,hk⟩ := cut_inside hn
  have hl : cut n < n := by omega
  have hu := hv.2 _ (normalized n (Real.pi/2))
  rw [uniform_mean] at hu
  let x : Fin (n+1) := ⟨cut n,by omega⟩
  let y : Fin (n+1) := ⟨cut n+1,by omega⟩
  have hx := decay hq hn hs he hv.1 hu _ x hi
  have hy := decay hq hn hs he hv.1 hu _ y hj
  have hp := hopping_nonneg n (cut n) hs.2
  have hw : Interior n (cut n) 0 := by unfold Interior at hi ⊢; omega
  have hb : hopping n (cut n) s ≤ (n:ℝ)^3 :=
    (le_add_of_nonneg_left (hopping_nonneg _ _ hs.2)).trans (hopping_bound hn hw hs)
  rw [energy_shift _ _ _ hl,two_mul,pow_add,← mul_assoc]
  apply le_trans (le_abs_self _)
  rw [abs_mul,abs_mul,abs_of_nonneg (mul_nonneg (by norm_num) hp)]
  have hr := rate_bounds.1
  change 4*hopping n (cut n) s * |v x| * |v y| ≤ _
  gcongr

end Qatlib.Papers.AdiabVsAnn02.MainResults.Tunneling
