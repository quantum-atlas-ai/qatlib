/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module


public import Qatlib.Papers.AdiabaticFail05.MainResults.ScrambledDistance
public import Qatlib.Papers.AdiabaticFail05.MainResults.TheoremPermutationLowerBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Success and runtime under a scrambled cost

Theorem 2 of [FarhiGoldstoneGutmannNagaj2008] concerns a positive fraction
of successful permutations. Summing the marked probabilities directly
over all swap neighbours gives a bound on average success first. On any
set of sufficiently many successful permutations the same estimate implies
the printed runtime lower bound.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabaticFail05.MainResults

open Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Papers.AdiabLimit07.MainResults

variable {N : ℕ} [NeZero N]

/-- Average probability of measuring the unique minimum, under the uniform
distribution on all permutations. -/
def meanSuccess (ψ : Equiv.Perm (Fin N) → QState (Fin N)) : ℝ :=
  (∑ π, BornProb (ψ π) (π 0)) / N.factorial

omit [NeZero N] in
private theorem coordinate_bound (u v : QState (Fin N)) (i : Fin N) :
    BornProb v i ≤ 2 * nrmSq (u - v) + 2 * ‖u i‖^2 := by
  have hd : ‖u i - v i‖^2 ≤ nrmSq (u - v) :=
    Finset.single_le_sum (f := fun j => ‖(u - v) j‖^2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ i)
  have hΔ : ‖v i‖ ≤ ‖u i - v i‖ + ‖u i‖ := by
    rw [norm_sub_rev]
    simpa only [sub_add_cancel] using norm_add_le (v i - u i) (u i)
  rw [BornProb]
  linarith only [hd, pow_le_pow_left₀ (norm_nonneg _) hΔ 2, sq_nonneg (‖u i-v i‖ - ‖u i‖)]

/-- The marked probability at the neighbouring permutation is controlled by
the squared distance and the current probability at the exchanged address.
Summing over the ordered pairs gives this endpoint bound. -/
theorem success_distance (ψ : Equiv.Perm (Fin N) → QState (Fin N))
    (hψ : ∀ π, Normalized (ψ π)) :
    (N:ℝ) * (∑ π, BornProb (ψ π) (π 0)) ≤ 2 * orderedDistance ψ + 2 * N.factorial := by
  let P := fun π => BornProb (ψ π) (π 0)
  let d := fun π a => nrmSq (ψ π - ψ (π * Equiv.swap 0 a))
  have hrow (π : Equiv.Perm (Fin N)) : (∑ a, P (π * Equiv.swap 0 a)) ≤
      2 * (∑ a, d π a) + 2 := by
    have hp (a : Fin N) : P (π * Equiv.swap 0 a) ≤ 2 * d π a + 2 * ‖ψ π (π a)‖^2 := by
      simpa only [P, d, Equiv.Perm.mul_apply, Equiv.swap_apply_left] using
        coordinate_bound (ψ π) (ψ (π * Equiv.swap 0 a)) (π a)
    have hs : (∑ a, ‖ψ π (π a)‖^2) = 1 :=
      (Equiv.sum_comp π (fun i => ‖ψ π i‖^2)).trans (hψ π)
    have h := Finset.sum_le_sum (s := Finset.univ) (fun a _ => hp a)
    rwa [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hs, mul_one] at h
  have he (a : Fin N) : (∑ π, P (π * Equiv.swap 0 a)) = ∑ π, P π :=
    Equiv.sum_comp (Equiv.mulRight (Equiv.swap 0 a)) P
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun π _ => hrow π)
  rw [Finset.sum_comm, Finset.sum_add_distrib, ← Finset.mul_sum] at hs
  simp only [he, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul, mul_comm (N.factorial : ℝ) 2] at hs
  exact hs

variable {D : ℝ → Matrix (Fin N) (Fin N) ℂ} {c : ℝ → ℝ} {h : Fin N → ℝ}
  {ψ : Equiv.Perm (Fin N) → ℝ → QState (Fin N)} {v : QState (Fin N)} {T : ℝ}

/-- A finite-size upper bound on the average success probability. The
energy-dependent scale `h*` remains explicit. -/
theorem meanSuccess_le (hN : 1 < N) (hT : 0 ≤ T)
    (h₀ : h 0 = 0) (hpos : ∀ a, 0 ≤ h a)
    (hD : ∀ t ∈ Set.Ioo 0 T, (D t).IsHermitian)
    (hc : ∀ t ∈ Set.Ioo 0 T, |c t| ≤ 1)
    (hv : Normalized v) (hinit : ∀ π, ψ π 0 = v)
    (hψ : ∀ π, Evolves (scrambledHamiltonian D c h π) (ψ π) T) :
    meanSuccess (fun π => ψ π T) ≤
      (2 + 8 * rmsCost h * T * Real.sqrt (N - 1 : ℝ)) / N := by
  have hf : 0 < (N.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos N
  have hn : 0 < (N:ℝ) := by positivity
  have hu (π) : Normalized (ψ π T) :=
    (hψ π).normalized (fun t ht => scrambled_hermitian (hD t ht) c h π)
      (by rw [hinit]; exact hv) (Set.right_mem_Icc.mpr hT)
  have hd := lemma1_evolution hN hT h₀ hpos hD hc hv hinit hψ
  have hl := success_distance (fun π => ψ π T) hu
  rw [meanSuccess, div_le_div_iff₀ hf hn]
  linarith only [hd, hl]

/-- Any subset of successful permutations contributes to the mean, even
when there are additional successes outside the specified subset. -/
theorem meanSuccess_of_subset (φ : Equiv.Perm (Fin N) → QState (Fin N))
    {ε b : ℝ} (hb : 0 ≤ b) (S : Finset (Equiv.Perm (Fin N)))
    (hS : ε * N.factorial ≤ (S.card : ℝ)) (hs : ∀ π ∈ S, b ≤ BornProb (φ π) (π 0)) :
    ε * b ≤ meanSuccess φ := by
  have hf : 0 < (N.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos N
  rw [meanSuccess, le_div_iff₀ hf]
  calc
    ε * b * N.factorial ≤ (S.card:ℝ) * b := by
      linarith only [mul_le_mul_of_nonneg_right hS hb]
    _ = ∑ _π ∈ S, b := by simp [nsmul_eq_mul]
    _ ≤ ∑ π ∈ S, BornProb (φ π) (π 0) := Finset.sum_le_sum hs
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun _ _ _ => bornProb_nonneg _ _)

private theorem lower_distance {n ε b F Z : ℝ} (hε : ε ∈ Set.Ioc 0 1)
    (hb : b ∈ Set.Icc 0 1) (hf : 0 < F) (hz : 0 ≤ Z)
    (h : n * (ε * b * F) ≤ 2 * Z + 2 * F) :
    (ε * F / 2) * (b * (ε/2) * (n-1) - 2 * Real.sqrt ((ε/2)*(n-1))) ≤ Z := by
  let r := Real.sqrt ((ε/2)*(n-1))
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have ha : 0 ≤ ε * F / 2 := by have := hε.1; positivity
  by_cases hp : b * (ε/2) * (n-1) ≤ 2*r
  · exact (mul_nonpos_of_nonneg_of_nonpos ha (sub_nonpos.mpr hp)).trans hz
  have he : 0 < ε/2 * (n-1) := by
    by_contra! he
    exact hp ((mul_assoc b (ε/2) (n-1)).le.trans
      ((mul_nonpos_of_nonneg_of_nonpos hb.1 he).trans (by positivity)))
  have hsq : r^2 = ε/2 * (n-1) := Real.sq_sqrt he.le
  have hr2 : 2 < r := by
    by_contra! hle
    apply hp
    rw [mul_assoc, ← hsq]
    exact (mul_le_of_le_one_left (sq_nonneg r) hb.2).trans
      (by rw [sq]; exact mul_le_mul_of_nonneg_right hle hr)
  have hbig : 4 ≤ ε*b*(n-1) := by linarith only [not_le.mp hp, hr2]
  have hbase : ε*b*(n-1)*F/4 ≤ Z := by
    linarith only [h, mul_le_mul_of_nonneg_right hbig hf.le,
      mul_nonneg (mul_nonneg hε.1.le hb.1) hf.le]
  apply le_trans _ hbase
  have hnn : 0 ≤ ε*b*(n-1)*F := mul_nonneg (by linarith only [hbig]) hf.le
  change ε*F/2 * (b*(ε/2)*(n-1) - 2*r) ≤ _
  linarith only [mul_le_of_le_one_left hnn hε.2, mul_nonneg ha hr]

/-- Theorem 2, Eq. (17), from the actual evolutions. Both the number of
successful permutations and their success probabilities can exceed the
stated thresholds. No differential or final distance bounds are inputs. -/
theorem theorem2_evolution (hN : 1 < N) (hT : 0 ≤ T)
    (h₀ : h 0 = 0) (hh : ∀ a, a ≠ 0 → 0 < h a)
    (hD : ∀ t ∈ Set.Ioo 0 T, (D t).IsHermitian)
    (hc : ∀ t ∈ Set.Ioo 0 T, |c t| ≤ 1)
    (hv : Normalized v) (hinit : ∀ π, ψ π 0 = v)
    (hψ : ∀ π, Evolves (scrambledHamiltonian D c h π) (ψ π) T)
    {ε b : ℝ} (hε : ε ∈ Set.Ioc 0 1) (hb : b ∈ Set.Icc 0 1)
    (S : Finset (Equiv.Perm (Fin N))) (hS : ε * N.factorial ≤ (S.card : ℝ))
    (hs : ∀ π ∈ S, b ≤ BornProb (ψ π T) (π 0)) :
    (ε^2 * b / (16 * rmsCost h)) * Real.sqrt (N - 1 : ℝ) -
      ε * Real.sqrt (ε / 2) / (4 * rmsCost h) ≤ T := by
  have hn : (1:ℝ) < N := by exact_mod_cast hN
  have hf : 0 < (N.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos N
  have hpos (a) : 0 ≤ h a := by
    by_cases ha : a = 0
    · rw [ha, h₀]
    exact (hh a ha).le
  have h₁ := lemma1_evolution hN hT h₀ hpos hD hc hv hinit hψ
  have hu (π) : Normalized (ψ π T) :=
    (hψ π).normalized (fun t ht => scrambled_hermitian (hD t ht) c h π)
      (by rw [hinit]; exact hv) (Set.right_mem_Icc.mpr hT)
  have h₂ := meanSuccess_of_subset (fun π => ψ π T) hb.1 S hS hs
  rw [meanSuccess, le_div_iff₀ hf] at h₂
  have hd := (mul_le_mul_of_nonneg_left h₂ (show 0 ≤ (N:ℝ) by positivity)).trans
    (success_distance _ hu)
  have hnn : 0 ≤ orderedDistance (fun π => ψ π T) :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => nrmSq_nonneg _
  exact theorem2_permutation_lower_bound _ _ _ _ _ _ _ hn hε.1 hε.2 hb.1
    (rmsCost_pos hN hh) hf hT h₁ (lower_distance hε hb hf hnn hd)

end Qatlib.Papers.AdiabaticFail05.MainResults
