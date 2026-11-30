/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SuperfluidHel18.CenterlineCL.ClassicalLimit

/-!
# Uniform error of circulation-normalized vortex bundles

[Kedia2018SuperfluidHelicity], Sec. V, Eqs. (7)–(8), normalize centerline helicity
by the square of total circulation. For a prescribed total circulation
`Γ` and `N` equal vortex weights `Γ / N`, an error bound on each off-diagonal
linking coefficient and each diagonal writhe gives a bound on the full
helicity error. Counting ordered pairs gives the exact factors `1 / N`
and `1 - 1 / N`. These inequalities also apply uniformly to families
of linking and writhe data. They leave the dynamical origin of the
linking data and the identification of the proposed limit with an Euler
flow to the application.

See [the published article](https://doi.org/10.1103/PhysRevFluids.3.104702).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.SuperfluidHel18.CenterlineCL

open Filter
open Qatlib.Papers.SuperfluidHel18.VanishCharge
open scoped BigOperators Topology

/-- The sum of the equal individual circulations is the prescribed total. -/
theorem sum_equal_filament_circulations (n : ℕ) (Γ : ℝ) :
    (∑ _ : Fin (n + 1), Γ / ((n + 1 : ℕ) : ℝ)) = Γ := by
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hN : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  field_simp

/-- For equal individual circulations the helicity is the all-pairs sum
whose diagonal carries the writhe and whose off-diagonal carries the linking. -/
theorem centerline_eq_sum_entries {n : ℕ} (κ : ℝ)
    (L : Fin n → Fin n → ℝ) (wr : Fin n → ℝ) :
    centerlineHelicity (fun _ => κ) L wr =
      κ ^ 2 * ∑ i, ∑ j, if i = j then wr i else L i j := by
  simp only [centerlineHelicity, linkingPart, writhePart, ← Finset.sum_add_distrib,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hdiag : κ ^ 2 * wr i = ∑ j : Fin n, if i = j then κ ^ 2 * wr i else 0 := by
    classical
    simp
  rw [hdiag, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hij : i = j <;> simp [hij, pow_two]

/-- The diagonal and off-diagonal errors occupy respectively `N` and
`N (N - 1)` entries in the ordered-pair average. This gives a finite
unnormalized error bound in physical circulation units. -/
theorem abs_equal_circulation_helicity_sub_le (n : ℕ) (Γ target D ε : ℝ)
    (L : Fin (n + 1) → Fin (n + 1) → ℝ) (wr : Fin (n + 1) → ℝ)
    (hD : ∀ i, |wr i - target| ≤ D)
    (hε : ∀ i j, i ≠ j → |L i j - target| ≤ ε) :
    |centerlineHelicity (fun _ => Γ / ((n + 1 : ℕ) : ℝ)) L wr - Γ ^ 2 * target| ≤
      Γ ^ 2 * ((D + (n : ℝ) * ε) / ((n + 1 : ℕ) : ℝ)) := by
  let N : ℝ := ((n + 1 : ℕ) : ℝ)
  let e (i j : Fin (n + 1)) := (if i = j then wr i else L i j) - target
  have hN : 0 < N := by dsimp [N]; positivity
  have hrow (i : Fin (n + 1)) : (∑ j, |e i j|) ≤ D + (n : ℝ) * ε := by
    calc
      _ ≤ ∑ j : Fin (n + 1), if i = j then D else ε := by
        apply Finset.sum_le_sum
        intro j _
        by_cases hij : i = j
        · simpa [e, hij] using hD i
        · simpa [e, hij] using hε i j hij
      _ = _ := by
        rw [← Finset.sum_erase_add (s := Finset.univ)
          (f := fun j => if i = j then D else ε) (Finset.mem_univ i)]
        have hh : ∀ j ∈ Finset.univ.erase i, (if i = j then D else ε) = ε :=
          fun j hj => by simp [Ne.symm (Finset.ne_of_mem_erase hj)]
        rw [Finset.sum_congr rfl hh]
        simp [Finset.card_erase_of_mem (Finset.mem_univ i), add_comm]
  have hsum : |∑ i, ∑ j, e i j| ≤ N * (D + (n : ℝ) * ε) := by
    calc
      _ ≤ ∑ i, |∑ j, e i j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, ∑ j, |e i j| :=
        Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : Fin (n + 1), (D + (n : ℝ) * ε) := Finset.sum_le_sum fun i _ => hrow i
      _ = _ := by simp only [N, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hcenter : centerlineHelicity (fun _ => Γ / N) L wr - Γ ^ 2 * target =
      (Γ / N) ^ 2 * ∑ i, ∑ j, e i j := by
    rw [centerline_eq_sum_entries]
    have hc : (∑ _ : Fin (n + 1), ∑ _ : Fin (n + 1), target) = N ^ 2 * target := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, N]
      ring
    simp only [e, Finset.sum_sub_distrib, hc]
    field_simp
  change |centerlineHelicity (fun _ => Γ / N) L wr - Γ ^ 2 * target| ≤ _
  rw [hcenter, abs_mul, abs_of_nonneg (sq_nonneg _)]
  calc
    _ ≤ (Γ / N) ^ 2 * (N * (D + (n : ℝ) * ε)) :=
      mul_le_mul_of_nonneg_left hsum (sq_nonneg _)
    _ = _ := by
      change _ = Γ ^ 2 * ((D + (n : ℝ) * ε) / N)
      field_simp

/-- A uniform off-diagonal error that tends to zero gives the classical
centerline limit with prescribed total circulation and bounded diagonal error. -/
theorem equal_circulation_bundle_tendsto (Γ target D : ℝ)
    (ε : ℕ → ℝ) (L : (n : ℕ) → Fin (n + 1) → Fin (n + 1) → ℝ)
    (wr : (n : ℕ) → Fin (n + 1) → ℝ)
    (hε : Tendsto ε atTop (𝓝 0)) (he : ∀ n, 0 ≤ ε n)
    (hwr : ∀ n i, |wr n i - target| ≤ D)
    (hL : ∀ n i j, i ≠ j → |L n i j - target| ≤ ε n) :
    Tendsto (fun n => centerlineHelicity (fun _ => Γ / ((n + 1 : ℕ) : ℝ)) (L n) (wr n))
      atTop (𝓝 (Γ ^ 2 * target)) := by
  have hD : Tendsto (fun n : ℕ => D / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat D).comp (tendsto_add_atTop_nat 1)
  have hb : Tendsto (fun n : ℕ => Γ ^ 2 * (D / ((n + 1 : ℕ) : ℝ) + ε n)) atTop (𝓝 0) := by
    simpa only [zero_add, mul_zero] using (hD.add hε).const_mul (Γ ^ 2)
  let hel (n : ℕ) := centerlineHelicity (fun _ => Γ / ((n + 1 : ℕ) : ℝ)) (L n) (wr n)
  have habs : Tendsto (fun n => |hel n - Γ ^ 2 * target|) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ => abs_nonneg _) (fun n => ?_) hb
    refine (abs_equal_circulation_helicity_sub_le n Γ target D (ε n) (L n) (wr n) (hwr n) (hL n)).trans ?_
    have hn : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hsize : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    rw [div_le_iff₀ hn, add_mul, div_mul_cancel₀ _ hn.ne']
    exact add_le_add (le_refl D) ((mul_le_mul_of_nonneg_right hsize (he n)).trans_eq (mul_comm _ _))
  have hdiff := (tendsto_zero_iff_abs_tendsto_zero (fun n => hel n - Γ ^ 2 * target)).mpr habs
  have hfun : hel = fun n => (hel n - Γ ^ 2 * target) + Γ ^ 2 * target := by
    funext n
    ring
  change Tendsto hel atTop (𝓝 (Γ ^ 2 * target))
  rw [hfun]
  simpa only [zero_add] using hdiff.add (tendsto_const_nhds (x := Γ ^ 2 * target))

end Qatlib.Papers.SuperfluidHel18.CenterlineCL
