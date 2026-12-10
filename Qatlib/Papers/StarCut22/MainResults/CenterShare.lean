/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.StarCut22.MainResults.CenterChernoff

@[expose] public section

/-!
# First moments of the fractions in a common center sample

In Lemma 4.6 of [ApersEtAl22], each vertex uses its own neighborhood
within the same random center set. By exchangeability, the expected
sample fraction belonging to a specified subset is at most the
population fraction. The case of an empty selected neighborhood
contributes zero.
-/

set_option autoImplicit false
set_option warningAsError true

open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.ProbabilityCore.Concentration
open scoped BigOperators

namespace Qatlib.Papers.StarCut22.MainResults

variable {V : Type*} [Fintype V] [DecidableEq V]

private noncomputable def siteShare (U : Finset V) (v : V) (ω : V → Bool) : ℝ :=
  (if ω v then 1 else 0) / sampledCount U ω

omit [Fintype V] [DecidableEq V] in
private theorem count_eq_under_perm (U : Finset V) (e : V ≃ V) (he : U.map e.toEmbedding = U)
    (ω : V → Bool) : sampledCount U (ω ∘ e) = sampledCount U ω := by
  unfold sampledCount
  conv_rhs => rw [← he, Finset.sum_map]
  rfl

private theorem center_mass_perm (p : ℝ) (h₀ : 0 ≤ p) (h₁ : p ≤ 1) (e : V ≃ V) (ω : V → Bool) :
    (centerSample p h₀ h₁).prob (ω ∘ e) = (centerSample p h₀ h₁).prob ω :=
  Equiv.prod_comp e (fun v => (centerBit p h₀ h₁).prob (ω v))

private theorem expected_site_share_eq (p : ℝ) (h₀ : 0 ≤ p) (h₁ : p ≤ 1)
    (U : Finset V) (i j : V) (hi : i ∈ U) (hj : j ∈ U) :
    (centerSample p h₀ h₁).expect (siteShare U i) =
      (centerSample p h₀ h₁).expect (siteShare U j) := by
  let e : V ≃ V := Equiv.swap i j
  let T : (V → Bool) ≃ (V → Bool) :=
    ⟨fun ω => ω ∘ e, fun ω => ω ∘ e.symm,
      fun ω => funext fun v => congrArg ω (e.apply_symm_apply v),
      fun ω => funext fun v => congrArg ω (e.symm_apply_apply v)⟩
  have he : U.map e.toEmbedding = U := by
    ext v
    rw [Finset.mem_map_equiv]
    by_cases hvi : v = i
    · subst v
      simpa [e, hi] using hj
    · by_cases hvj : v = j
      · subst v
        simpa [e, hj] using hi
      · simp [e, Equiv.swap_apply_of_ne_of_ne hvi hvj]
  unfold FinDist.expect
  let f (ω : V → Bool) := (centerSample p h₀ h₁).prob ω * siteShare U j ω
  change _ = ∑ ω, f ω
  rw [← Equiv.sum_comp T f]
  apply Finset.sum_congr rfl
  intro ω _
  have hj' : e j = i := by simp [e]
  have hT : T ω = ω ∘ e := rfl
  simp only [f, hT, center_mass_perm, siteShare, count_eq_under_perm U e he, Function.comp_apply, hj']

private theorem sum_expected_shares (p : ℝ) (h₀ : 0 ≤ p) (h₁ : p ≤ 1)
    (U S : Finset V) :
    (∑ v ∈ S, (centerSample p h₀ h₁).expect (siteShare U v)) =
      (centerSample p h₀ h₁).expect (fun ω => sampledCount S ω / sampledCount U ω) := by
  unfold FinDist.expect
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro ω _
  simp only [siteShare, ← Finset.mul_sum, ← Finset.sum_div, sampledCount]

/-- Under the actual center sampling law on the full vertex set,
the expected share of selected sites from a specified sub-neighborhood
is bounded by its fraction before sampling. -/
theorem expected_sample_fraction_le (p : ℝ) (h₀ : 0 ≤ p) (h₁ : p ≤ 1)
    (U S : Finset V) (hSU : S ⊆ U) :
    (centerSample p h₀ h₁).expect (fun ω => sampledCount S ω / sampledCount U ω) ≤
      (S.card : ℝ) / U.card := by
  by_cases hU : U.Nonempty
  · obtain ⟨v, hv⟩ := hU
    let c := (centerSample p h₀ h₁).expect (siteShare U v)
    have hconst (T : Finset V) (hTU : T ⊆ U) :
        (∑ j ∈ T, (centerSample p h₀ h₁).expect (siteShare U j)) = (T.card : ℝ) * c := by
      calc
        _ = ∑ _j ∈ T, c :=
          Finset.sum_congr rfl (fun j hj => expected_site_share_eq p h₀ h₁ U j v (hTU hj) hv)
        _ = _ := by simp [nsmul_eq_mul]
    have hUcard : 0 < (U.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr ⟨v, hv⟩
    have hall : (U.card : ℝ) * c ≤ 1 := by
      rw [← hconst U (fun _ h => h), sum_expected_shares]
      unfold FinDist.expect
      rw [← (centerSample p h₀ h₁ : FinDist (V → Bool)).sum_one]
      apply Finset.sum_le_sum
      intro ω _
      have hb : sampledCount U ω / sampledCount U ω ≤ 1 := by
        by_cases hn : sampledCount U ω = 0
        · simp [hn]
        · simp [div_self hn]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hb ((centerSample p h₀ h₁).nonneg ω)
    have hc : c ≤ 1 / (U.card : ℝ) := by
      apply (le_div_iff₀ hUcard).mpr
      simpa only [mul_comm c] using hall
    rw [← sum_expected_shares, hconst S hSU, div_eq_mul_inv]
    simpa only [one_div] using mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg S.card)
  · have hu : U = ∅ := Finset.not_nonempty_iff_eq_empty.mp hU
    have hs : S = ∅ := Finset.subset_empty.mp (hu ▸ hSU)
    simp [hs, sampledCount, FinDist.expect]

end Qatlib.Papers.StarCut22.MainResults
