/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.UnstrRandom10.MainResults.Physical.Patterns
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Explicit probability exponents in Lemma 2

Permuted Hamming weights, after Farhi, Goldstone, Gosset, Gutmann and Shor,
arXiv:1010.0009v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.UnstrRandom10.MainResults.Physical

open Matrix Filter Set Qatlib.Papers.UnstrRandom10.MainResults
variable {n k m : ℕ} {s t a b E : ℝ} {c u v : Bits n → ℝ}
variable {π : Equiv.Perm (Bits n)}


/-- Bound for event p using the exact number of possible bit sets. -/
theorem centered_le (M : Finset (Bits n)) (hk : 0 < k) :
    chance (centered M k) ≤ (2:ℝ)^n*n.choose (k-1)*density M^k := by
  have h := patterns M (k-1) k (fun x J => insert x (sites x J)) (by
    intro x J hJ
    rw [Finset.card_insert_of_notMem (outside_sites _ _),sites_card,hJ]
    omega)
  refine (chance_mono ?_).trans h
  rintro π ⟨x,J,hj,hx,hs⟩
  refine ⟨x,J,hj,?_⟩
  rw [occupied_insert,sites_occupied]
  exact ⟨hx,hs⟩

/-- Bound for event q keeping the binomial coefficient. -/
theorem crowded_le (M : Finset (Bits n)) (k : ℕ) :
    chance (crowded M k) ≤ (2:ℝ)^n*n.choose k*density M^k := by
  have h := patterns M k k sites (by intro x J hJ; rw [sites_card,hJ])
  refine (chance_mono ?_).trans h
  rintro π ⟨x,J,hj,hs⟩
  exact ⟨x,J,hj,(sites_occupied _ _ _ _).mpr hs⟩

/-- Evaluate the product bound for a set of exponential size. -/
theorem exponential_cap {M : Finset (Bits n)} {γ : ℝ}
    (h : (M.card:ℝ) ≤ (2:ℝ)^((n:ℝ)*γ)) (hn : 0 < n) {l : ℕ} (hl : l ≤ k) :
    (2:ℝ)^n*n.choose l*density M^k ≤
    (n:ℝ)^k * (2:ℝ)^((n:ℝ)*(1-k*(1-γ))) := by
  have hb : (n.choose l:ℝ) ≤ (n:ℝ)^k := by
    exact_mod_cast (Nat.choose_le_pow n l).trans (Nat.pow_le_pow_right hn hl)
  have hc : density M ≤ (2:ℝ)^((n:ℝ)*γ-n) := by
    rw [Real.rpow_sub (by norm_num : (0:ℝ)<2),Real.rpow_natCast]
    exact div_le_div_of_nonneg_right h (by positivity)
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hb (by positivity))
    (pow_le_pow_left₀ (show 0 ≤ density M by unfold density; positivity) hc k)
    (by unfold density; positivity) (by positivity)).trans_eq ?_
  rw [mul_comm ((2:ℝ)^n),mul_assoc,← Real.rpow_mul_natCast (by norm_num : (0:ℝ)≤2),
    ← Real.rpow_natCast 2 n,
    ← Real.rpow_add (by norm_num : (0:ℝ)<2)]
  congr 2
  ring

/-- Lemma 2, for every number of spins and every positive witness size.
The result also handles bit sets too large to exist. -/
theorem lemma_two {M : Finset (Bits n)} {γ : ℝ} (hn : 0 < n) (hk : 0 < k)
    (h : (M.card:ℝ) ≤ (2:ℝ)^((n:ℝ)*γ)) :
    chance (centered M k) ≤ (n:ℝ)^k * (2:ℝ)^((n:ℝ)*(1-k*(1-γ))) ∧
    chance (crowded M k) ≤ (n:ℝ)^k * (2:ℝ)^((n:ℝ)*(1-k*(1-γ))) :=
  ⟨(centered_le _ hk).trans (exponential_cap h hn (Nat.sub_le _ _)),
   (crowded_le _ _).trans (exponential_cap h hn le_rfl)⟩

end Qatlib.Papers.UnstrRandom10.MainResults.Physical
