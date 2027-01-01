/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Critical.Costs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# One-step comparisons in the untransformed physical state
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
open StrongField (clip)

variable {X Y : Shape} {E : ℝ} {c : Fin 2}

/-- Base of all polynomial losses is at least one. -/
theorem one_le_size (n : ℕ) : 1 ≤ N n := by unfold N;linarith only [Nat.cast_nonneg (α := ℝ) n]

/-- Unit normalization bounds every physical component. -/
theorem Band.unit (h : Band n s X) (hi : i ≤ n) (b : Fin 2) : X b i ≤ 1 := by
  have he : X b i ^2 ≤ 1 := by
    rw [← h.ground.1]
    exact single_le_sum (f := fun z => restrict n X z ^2) (fun _ _ => sq_nonneg _)
      (mem_univ (b,⟨i,by omega⟩))
  apply (sq_le_sq₀ (h.pos _ _).le zero_le_one).mp
  rwa [one_pow]

/-- The physical diagonal excess costs at most twice the size. -/
theorem Band.tolls (h : Band n s X) (b : Fin 2) (i : ℕ) :
    toll n i s b-energy n s X ≤ N n^2 := by
  have hs := h.path.time
  have he : 0 ≤ energy n s X := energy_nonneg zero_le_one ⟨hs.1,hs.2.le⟩ _
  have hp : 0 ≤ drive s := (half_pos (sub_pos.mpr hs.2)).le
  have hg : drive s ≤ 1/2 := by unfold drive;linarith only [hs.1]
  have hh : (n:ℝ) ≤ N n := by unfold N;linarith only
  have ht : (if b = 0 then (n:ℝ)-i else 1) ≤ N n := by
    split
    · exact (sub_le_self _ (by positivity)).trans hh
    exact one_le_size _
  have hx := (mul_le_mul_of_nonneg_left ht hs.1).trans
    (mul_le_of_le_one_left (size_pos n).le hs.2.le)
  have hl := mul_le_mul hg (add_le_add (le_refl (N n)) hh) (by have := size_pos n;positivity)
    (by norm_num)
  unfold toll localBase
  linarith only [he,hx,hl,mul_le_mul_of_nonneg_right h.path.two (size_pos n).le]

/-- Each neighboring component costs at most one diagonal bound divided by
the magnitude of its physical edge. -/
theorem Band.contributions (h : Band n s X) (hi : i ≤ n) (b : Fin 2) :
    X b.rev i ≤ N n^2*X b i ∧
    drive s*prevEdge n i*X b (i-1) ≤ N n^2*X b i ∧
    drive s*edge n i*X b (i+1) ≤ N n^2*X b i := by
  have hp : 0 ≤ drive s := (half_pos (sub_pos.mpr h.path.time.2)).le
  have hl := mul_nonneg (mul_nonneg hp (show 0 ≤ prevEdge n i from sqrt_nonneg _))
    (h.pos b (i-1)).le
  have hr := mul_nonneg (mul_nonneg hp (show 0 ≤ edge n i from sqrt_nonneg _))
    (h.pos b (i+1)).le
  have hv := h.pos b.rev i
  have hh := le_mul_of_one_le_left hv.le h.path.root
  have he := mul_le_mul_of_nonneg_right (h.tolls b i) (h.pos b i).le
  rw [h.row hi b] at he
  exact ⟨by linarith only [he,hl,hr,hh],by linarith only [he,hr,hv,hh],
    by linarith only [he,hl,hv,hh]⟩

/-- A uniform polynomial comparison for the two root components. -/
theorem Band.root_step (h : Band n s X) (hi : i ≤ n) (a b : Fin 2) :
    X a i ≤ N n^2*X b i := by
  have ha : a = b ∨ a = b.rev := by fin_cases a <;> fin_cases b <;> decide
  rcases ha with rfl|rfl
  · exact le_mul_of_one_le_left (h.pos a i).le (one_le_pow₀ (one_le_size _))
  exact (h.contributions hi b).1

end Qatlib.Papers.AdiabVsAnn02.MainResults.Critical
