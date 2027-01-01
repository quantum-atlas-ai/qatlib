/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale.Combined
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A uniform lower estimate including the critical and terminal windows
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale

open Real Coherent Tunneling Matrix Finset BushGap Critical
variable {n i j k : ℕ} {s t u v : ℝ}

open Filter
open scoped Topology
variable {l : Filter ℕ} {U : Ultrafilter ℕ} {a b r h d z ε δ : ℝ}
  {S : ℕ → ℝ} {I J : ℕ → ℕ}
variable {w y : ℝ}
variable {m p q : ℕ} {M E L g : ℝ} {b₀ c₀ : Fin 2}
open ActionRate (select compact_limit)
variable {D A B X₀ Y₀ F G H Z : ℕ → ℝ}
  {K P Q : ℕ → ℕ} {C R T : ℕ → Fin 2} {X Y : ℕ → Shape} {x : ℝ}
open Bifurcation

/-- A uniform comparison along any sequence of physical times indexed by
a free ultrafilter. The final layer requires a separate constant bound. -/
theorem moving_lower (hU : (U : Filter ℕ) ≤ atTop)
    (hs : ∀ᶠ n in U, S n ∈ Set.Icc (0:ℝ) 1) : Sharp U S (fun n => gauge n (S n)) := by
  by_cases ht : Limited U (fun n => N n*(1-S n))
  · obtain ⟨r,hr⟩ := ht
    refine ⟨8,by norm_num,?_⟩
    filter_upwards [hr,hs,(StrongField.near_end (le_refl (1:ℝ)) r).filter_mono hU]
      with n hn h₁ h₂
    have hh : drive (S n)*n ≤ r := by
      have hv := (le_abs_self _).trans hn
      unfold drive
      unfold N at hv
      linarith only [hv,h₁.2,mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (sub_nonneg.mpr h₁.2)]
    have hd := h₂ _ h₁ hh
    rw [gap_eq] at hd
    linarith only [gauge_le n h₁,hd]
  obtain ⟨X,g⟩ := moving_states hU hs
    (unlimited_pos (hs.mono fun n h => mul_nonneg (size_pos n).le (sub_nonneg.mpr h.2)) ht)
  rcases Ultrafilter.eventually_or.mp (g.times.mono fun _ e => phases e) with h|h
  · obtain ⟨Z,hz⟩ := select h
    exact (single_lower g hz).weaken (by norm_num : (0:ℝ) < 11) (hz.mono fun n => gauge_before n)
  obtain ⟨X₀,hx⟩ := select h
  obtain ⟨Y₀,hy⟩ := select hx
  obtain ⟨s,x,y,hv,ht,hx,hY⟩ := split_limit hy
  rcases hv with hv|⟨rfl,rfl,rfl⟩
  · exact (split_lower g hy hv ht hx hY).weaken (by norm_num : (0:ℝ) < 11) (hy.mono fun n => gauge_after n)
  apply (terminal_lower ⟨g,hy,ht,hx,hY⟩).weaken (by norm_num : (0:ℝ) < 2)
  exact hs.mono fun n h => (gauge_le n h).trans_eq (mul_one _).symm

/-- One constant works simultaneously for every sufficiently large size and
every time on the closed path, including times depending on the size. -/
theorem uniform_lower : ∃ K : ℝ, 0 < K ∧
    ∀ᶠ n : ℕ in atTop, ∀ s ∈ Set.Icc (0:ℝ) 1, gauge n s ≤ K*bushGapAt n s := by
  suffices ∃ m : ℕ, ∀ n ≥ m, ∀ s ∈ Set.Icc (0:ℝ) 1,
      gauge n s ≤ (m+1:ℝ)*bushGapAt n s by
    obtain ⟨m,hm⟩ := this
    exact ⟨m+1,by positivity,(eventually_ge_atTop m).mono hm⟩
  by_contra! h
  obtain ⟨U,K,hU,hK,hf⟩ := Critical.diagonal (Q := fun n m =>
    ∃ s ∈ Set.Icc (0:ℝ) 1, (m+1:ℝ)*bushGapAt n s < gauge n s) h
  obtain ⟨S,hs⟩ := select hf
  obtain ⟨M,_,hm⟩ := moving_lower hU (S := S) (hs.mono fun _ h => h.1)
  have ht := ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hK).eventually
    (eventually_ge_atTop M)
  obtain ⟨n,hn,he,hd⟩ := (hs.and (hm.and ht)).exists
  exact hn.2.not_ge (he.trans (mul_le_mul_of_nonneg_right
    (hd.trans (lt_add_one _).le) (lowTwoGapD_nonneg _ _)))

end Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale
