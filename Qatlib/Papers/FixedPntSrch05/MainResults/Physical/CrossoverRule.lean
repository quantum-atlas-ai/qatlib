/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.FixedPntSrch05.MainResults.Physical.Crossover
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Which implementation is cheaper on each side of the crossover

An alternate algorithm for directed quantum search, arXiv:quant-ph/0505007v1.
See also A new algorithm for fixed point quantum search, v3.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.FixedPntSrch05.MainResults.Physical

open Qatlib.Papers.FixedPntSrch05.MainResults
variable {q j n k : ℕ} {ε r f d : ℝ}

namespace Cost

/-- At the right endpoint the displayed polynomial vanishes but the
two averages differ by the whole quantum budget. -/
theorem spurious (n : ℕ) :
    2*(1:ℝ) + 1^(2*n) - 2*1^(2*(n+1)) = 1 ∧
    balanced 1 n = (n:ℝ)+1 ∧ rival 1 n = 2*((n:ℝ)+1) ∧ balanced 1 n < rival 1 n := by
  have hq : balanced 1 n = (n:ℝ)+1 := by simp [balanced,fails]; ring
  have hr : rival 1 n = 2*((n:ℝ)+1) := by simp [rival,fails]
  exact ⟨by norm_num,hq,hr,by rw [hq,hr]; linarith⟩

/-- Away from the singular endpoint the paper's equality is exact and
selects one physical root for each budget of at least two. -/
theorem equation (h₀ : 0 ≤ ε) (h₁ : ε < 1) (n : ℕ) :
    2*ε + ε^(2*(n+1)) - 2*ε^(2*(n+1+1)) = 1 ↔ ε = crossover n := by
  rw [← unique h₀ n]
  have he := polynomial ε (n+1)
  constructor
  · intro h
    have hz : advantage ε (n+1) = 0 :=
      (mul_eq_zero.mp (show (1-ε) * advantage ε (n+1) = 0 by linarith)).resolve_left
        (sub_ne_zero.mpr h₁.ne')
    unfold advantage at hz
    linarith
  · intro h
    rw [advantage,h] at he
    linarith

/-- The quantum average is strictly lower precisely above the crossover. -/
theorem better (h : 0 ≤ ε) (n : ℕ) :
    balanced ε (n+1) < rival ε (n+1) ↔ crossover n < ε := by
  rw [← (increases n).lt_iff_lt (le_of_lt (location n).1.1) h]
  rw [(location n).2,advantage]
  constructor <;> intro h₁ <;> linarith

/-- The with-replacement classical algorithm is cheaper precisely below it. -/
theorem worse (h : 0 ≤ ε) (n : ℕ) :
    rival ε (n+1) < balanced ε (n+1) ↔ ε < crossover n := by
  rw [← (increases n).lt_iff_lt h (le_of_lt (location n).1.1)]
  rw [(location n).2,advantage]
  constructor <;> intro h₁ <;> linarith

/-- In the entire disadvantage region the expected quantum cost stays below two. -/
theorem under_two (h : 0 ≤ ε) (n : ℕ) (hs : rival ε (n+1) < balanced ε (n+1)) :
    balanced ε (n+1) < 2 := by
  have hl := ((worse h n).mp hs).trans (location n).1.2
  have hu : ε < 1 := by linarith
  rw [eq_nine hu.ne]
  have hp := pow_nonneg h (2*(n+1))
  have hb : (1-ε^(2*(n+1)))/(2*(1-ε)) < 1 :=
    (div_lt_iff₀ (by linarith)).mpr (by linarith)
  linarith

end Cost

end Qatlib.Papers.FixedPntSrch05.MainResults.Physical
