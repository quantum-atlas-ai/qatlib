/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Critical.Moving
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# From moving-row estimates to a uniform inverse power
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Critical

open Real Coherent Tunneling Matrix Finset BushGap
variable {n i j k : ℕ} {s t u v : ℝ}

open Filter
open scoped Topology
variable {l : Filter ℕ} {U : Ultrafilter ℕ} {a b r h d z p ε δ : ℝ}
  {S : ℕ → ℝ} {I J : ℕ → ℕ}
variable {w y : ℝ}
open ActionRate (select compact_limit)
variable {D A B X₀ Y₀ F G H Z : ℕ → ℝ}
  {L K P : ℕ → ℕ} {C R T : ℕ → Fin 2} {X : ℕ → Shape} {x : ℝ}

/-- It suffices to bound one varying intermediate row at a time. -/
def RowCriterion :=
  ∀ (U : Ultrafilter ℕ) (S : ℕ → ℝ) (X : ℕ → Shape) (I J P : ℕ → ℕ) (C : ℕ → Fin 2),
    Interval U S X I J P → BoundedRow U S X I J P C

/-- A diagonal argument turns a possibly different real constant for each
moving row into a single natural threshold and a single comparison constant. -/
theorem uniform_row (h : RowCriterion) : ∃ m : ℕ, ∀ n, m ≤ n → ¬Failure n m := by
  by_contra! he
  obtain ⟨U,K,hU,hK,hf⟩ := diagonal he
  unfold Failure at hf
  obtain ⟨S,hf⟩ := select hf
  obtain ⟨X,hf⟩ := select hf
  obtain ⟨A,hf⟩ := select hf
  obtain ⟨B,hf⟩ := select hf
  obtain ⟨C,hf⟩ := select hf
  obtain ⟨I,hf⟩ := select hf
  obtain ⟨J,hf⟩ := select hf
  obtain ⟨P,hf⟩ := select hf
  have ht := (tendsto_natCast_atTop_atTop (R := ℝ)).comp hK
  have g : Setup U S X :=
    ⟨hU,hf.mono fun _ z => z.1,tendsto_atTop_mono' _ (hf.mono fun _ z => z.2.1.le) ht⟩
  have hh : Interval U S X I J P :=
    ⟨g,g.low (C := A) (hf.mono fun _ z => z.2.2.1),g.low (C := B) (hf.mono fun _ z => z.2.2.2.1),
      hf.mono fun _ z => ⟨z.2.2.2.2.1,z.2.2.2.2.2.1⟩,
      tendsto_atTop_mono' _ (hf.mono fun _ z => z.2.2.2.2.2.2.1.le) ht⟩
  obtain ⟨M,hM⟩ := h U S X I J P C hh
  obtain ⟨n,hn,hl,hr⟩ := (hf.and (hM.and (ht.eventually (eventually_ge_atTop M)))).exists
  exact hn.2.2.2.2.2.2.2 (controlled_mono hl hr)

/-- A geometric comparison of low layers suffices for a single inverse power
valid on the entire closed physical interpolation. -/
theorem lower_of_rows (h : RowCriterion) :
    ∃ p : ℕ, ∀ᶠ n : ℕ in atTop, ∀ s ∈ Set.Icc (0:ℝ) 1,
      1 ≤ N n^p*bushLamGapAt n 1 s := by
  obtain ⟨m,hm⟩ := uniform_row h
  obtain ⟨k,hk,hd,hM⟩ := passage_degree m
  let p := (5+3*k)*2+3+11
  refine ⟨p,?_⟩
  filter_upwards [eventually_ge_atTop m,eventually_ge_atTop 1,
    StrongField.near_end (le_refl (1:ℝ)) (m+2)] with n hn hn' ht
  intro s hs
  have hc := sub_nonneg.mpr hs.2
  have hh : 2 ≤ N n := by
    have h₀ : (1:ℝ) ≤ n := by exact_mod_cast hn'
    rw [N];linarith only [h₀]
  rcases le_or_gt (N n*(1-s)) ((m:ℝ)+2) with hl|hl
  · have he : drive s*n ≤ (m:ℝ)+2 := by
      unfold N at hl
      rw [drive];linarith only [hl,hc,Nat.cast_nonneg (α := ℝ) m]
    have hg := ht s hs he
    have hp : 4 ≤ N n^p := (show 4 ≤ N n^2 by
      linarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hh 2]).trans
        (pow_le_pow_right₀ (one_le_size _) (by unfold p;omega))
    linarith only [mul_le_mul hp hg (by norm_num) (pow_nonneg (size_pos n).le _)]
  have h₀ : 2 ≤ N n*(1-s) := by linarith only [hl,Nat.cast_nonneg (α := ℝ) m]
  have h₁ : s < 1 := hs.2.lt_of_ne (fun e => by rw [e,sub_self,mul_zero] at h₀;norm_num at h₀)
  have g : Regular n s := ⟨hn',⟨hs.1,h₁⟩,h₀⟩
  exact g.lower hk hd hM (fun _ hx => no_failure (hm n hn) hx (by linarith only [hl]))

end Qatlib.Papers.AdiabVsAnn02.MainResults.Critical
