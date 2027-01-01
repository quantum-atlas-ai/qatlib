/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Hermite.Section
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Discarding exterior squares while retaining the full diagonal tail
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Hermite

open Real

open Critical BushGap Finset Filter Oscillator
open scoped Topology

variable {n i j k l m p : ℕ} {s a b h u v x y z α β d r e ε δ σ τ : ℝ}
variable {f g c : ℕ → ℝ} {q : Bool} {E L μ T K R : ℝ} {D : Grid}
variable {A B : Sheet}

variable {U : Ultrafilter ℕ} {S X Y : ℕ → ℝ} {I J : ℕ → ℕ}
open ActionRate (all_choices compact_limit select)
variable {F G : ℕ → ℕ → ℝ}

/-- A lower bound for the weighted energy in the complement of the retained inputs. -/
theorem Sheet.Valid.tail (h : A.Valid) (hm : m ≤ n+1) (he : E ≤ A.diag m) (f : ℕ → ℝ) :
    (∑ i ∈ range m, A.diag i*f i^2)-E*normSq m f ≤
      weighted n A.diag f-E*mass₁ n f := by
  rw [normSq,weighted,mass₁,mul_sum,mul_sum,← sum_sub_distrib,← sum_sub_distrib]
  refine sum_le_sum_of_subset_of_nonneg (range_mono hm) fun i _ hi => ?_
  have hh : m ≤ i := Nat.le_of_not_gt (fun e => hi (mem_range.mpr e))
  exact sub_nonneg.mpr (mul_le_mul_of_nonneg_right (he.trans (h.mono hh)) (sq_nonneg _))

/-- The finite-section excess is bounded by the excess of the complete spin.
There is no assumption of spectral concentration in the retained modes. -/
theorem Sheet.Valid.lower (h : A.Valid) (hm : m+2 ≤ n+1)
    (he : E ≤ A.diag (m+2)) (f : ℕ → ℝ) :
    A.window n (m+2) (m+1) m f-E*normSq (m+2) f ≤ A.form n f-E*mass₁ n f := by
  have hl := mul_le_mul_of_nonneg_left (normSq_le (n := n) (m := m+1)
    (by omega) (A.line n f)) h.second
  have hq := mul_le_mul_of_nonneg_left (normSq_le (n := n) (m := m)
    (by omega) (A.square n f)) h.fourth
  rw [Sheet.window,Sheet.form]
  linarith only [h.tail hm he f,hl,hq]

/-- A positive-spin sheet is bounded below by its zeroth diagonal. -/
theorem Sheet.Valid.floor (h : A.Valid) (n : ℕ) (f : ℕ → ℝ) :
    A.diag 0*mass₁ n f ≤ A.form n f := by
  have hd : A.diag 0*mass₁ n f ≤ weighted n A.diag f := by
    rw [mass₁,mul_sum]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (h.mono (Nat.zero_le i)) (sq_nonneg _)
  exact hd.trans ((le_add_of_nonneg_right (mul_nonneg h.second (mass₁_nonneg _ _))).trans
    (le_add_of_nonneg_right (mul_nonneg h.fourth (mass₁_nonneg _ _))))

/-- A sequence of unit vectors admits a simultaneous coefficientwise
limit, with no need to preserve all of the limiting mass. -/
theorem coefficient_limit (hU : (U : Filter ℕ) ≤ atTop)
    (hf : ∀ᶠ n in U, mass₁ n (F n) = 1) : ∃ f, Rows U F f := by
  have hh (i : ℕ) : ∃ x, Tendsto (fun n => F n i) U (𝓝 x) := by
    have ht : ∀ᶠ n in U, F n i ∈ Set.Icc (-1:ℝ) 1 := by
      filter_upwards [hf,(eventually_ge_atTop i).filter_mono hU] with n hn hi
      have he : F n i^2 ≤ 1 := (single_le_sum (s := range (n+1))
        (f := fun j => F n j^2) (fun _ _ => sq_nonneg _)
        (mem_range.mpr (Nat.lt_succ_of_le hi))).trans_eq hn
      exact abs_le.mp ((sq_le_sq₀ (abs_nonneg _) zero_le_one).mp (by simpa [sq_abs] using he))
    obtain ⟨x,_,hx⟩ := compact_limit ht
    exact ⟨x,hx⟩
  choose f hf using hh
  exact ⟨f,hf⟩

end Qatlib.Papers.AdiabVsAnn02.MainResults.Hermite
