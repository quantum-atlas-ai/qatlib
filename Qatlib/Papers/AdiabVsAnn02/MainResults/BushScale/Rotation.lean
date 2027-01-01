/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale.TerminalLimits
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The two time scales of the last root rotation in the full bit space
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

open StrongField (coupling localCost coupling_nonneg form edge_half)
variable {x y c : ℝ} {f v : Site n → ℝ} {z₀ : Fin (n+1)}
  {A B D E F G H : ℕ → ℝ}

/-- At any physical times with vanishing ordinary width and diverging
root field, the evolving state approaches the equal root superposition
with every ordinary bit true. -/
theorem before_turn (hA : Tendsto (fun n => A n/N n^3) atTop atTop)
    (hs : ∀ᶠ n in atTop, S n ≤ 1)
    (hd : Tendsto (fun n => residual n (S n)) atTop (𝓝 0))
    (ht : Tendsto (fun n => driverScale n (S n)) atTop atTop) :
    ∃ a : ℕ → ℂ, (∀ n, ‖a n‖ = 1) ∧ Tendsto (fun n =>
      ‖elapsed n 1 (A n) (S n*A n)-a n • finalState n 1‖) atTop (𝓝 0) := by
  have he : ∀ᶠ n in atTop, S n ∈ Set.Icc (1/2:ℝ) 1 := by
    filter_upwards [hs,(time_end hd).eventually (lt_mem_nhds (by norm_num : (1/2:ℝ) < 1))]
      with _ h₁ h₂
    exact ⟨h₂.le,h₁⟩
  exact turn_limit hA he hd (ratio_large he ht)

/-- Throughout the inverse-size terminal window the limiting root
orientation depends only on the scaled remaining field. -/
theorem during_turn (hA : Tendsto (fun n => A n/N n^3) atTop atTop)
    (hs : ∀ᶠ n in atTop, S n ≤ 1)
    (ht : Tendsto (fun n => driverScale n (S n)) atTop (𝓝 b)) :
    ∃ a : ℕ → ℂ, (∀ n, ‖a n‖ = 1) ∧ Tendsto (fun n =>
      ‖elapsed n 1 (A n) (S n*A n)-a n • finalState n (turnRatio 1 b)‖) atTop (𝓝 0) := by
  have hd := bounded_scale ht
  refine turn_limit hA ?_ hd (ratio_bounded ht)
  filter_upwards [hs,(time_end hd).eventually (lt_mem_nhds (by norm_num : (1/2:ℝ) < 1))]
    with _ h₁ h₂
  exact ⟨h₂.le,h₁⟩

/-- A fixed scaled time produces an explicit size-independent profile,
including the endpoint b = 0. -/
theorem profile (hA : Tendsto (fun n => A n/N n^3) atTop atTop) (hb : 0 ≤ b) :
    ∃ a : ℕ → ℂ, (∀ n, ‖a n‖ = 1) ∧ Tendsto (fun n =>
      ‖elapsed n 1 (A n) ((1-b/N n)*A n)-
        a n • finalState n (b/(1+√(1+b^2)))‖) atTop (𝓝 0) := by
  have ht : Tendsto (fun n => driverScale n (1-b/N n)) atTop (𝓝 b) := by
    apply (tendsto_const_nhds (x := b)).congr'
    refine Eventually.of_forall fun n => ?_
    change b = driverScale n (1-b/N n)
    rw [driverScale,sub_sub_cancel,div_mul_cancel₀ _ (size_pos n).ne']
  have hr : turnRatio 1 b = b/(1+√(1+b^2)) := by rw [turnRatio,pairGap,one_pow]
  rw [← hr]
  exact during_turn (S := fun n => 1-b/N n) hA
    (Eventually.of_forall fun n => sub_le_self _ (div_nonneg hb (size_pos n).le)) ht

end Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale
