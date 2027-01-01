/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Detuning.AllMinimum
public import Qatlib.Papers.AdiabVsAnn02.MainResults.Detuning.Counterexample
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The fixed-time counterexample and minimum action rate on the entire bit space
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Detuning

open Real Coherent Tunneling Matrix Finset Triple ActionRate
variable {n i j k q : ℕ} {s t u v : ℝ}

open StrongField (clip)
open Tracking (position factor scale)
variable {x : ℕ → ℝ}
open Filter
open scoped Topology
variable {l : Filter ℕ} {U : Ultrafilter ℕ} {a b : ℝ} {I J : ℕ → ℕ}
  {S : ℕ → ℝ} {X : ℕ → ℕ → ℝ}
variable {L R P : ℕ → ℕ} {θ φ ε δ : ℝ}
variable {p d z α β r : ℝ}

/-- The logarithmic law of the true minimum holds on the full Hilbert basis
with its physical normalization, for every fixed penalty in the stated range. -/
theorem full_minimum_rate (hw : Wells q s θ φ) (hq : 3 ≤ q) :
    Tendsto (fun n : ℕ => -log (allGap q n)/n) atTop (𝓝 (instantonAction q s θ φ)) := by
  refine (log_rate hw hq).congr' ?_
  filter_upwards [eventually_equal hq] with n he
  simp only [he.1]

/-- Every full-space minimizing sequence also converges to the unique scalar switch. -/
theorem full_locations (hw : Wells q s θ φ) (hq : 3 ≤ q)
    (ht : ∀ᶠ n in atTop, S n ∈ Set.Icc (0:ℝ) 1 ∧ allGapAt q n (S n) = allGap q n) :
    Tendsto S atTop (𝓝 s) := by
  apply minimizer_limit hw hq
  filter_upwards [ht,eventually_equal hq] with n hn he
  exact ⟨hn.1,(he.2 _ hn.1).mp hn.2⟩

/-- At the exact scalar switch, full-space eigenvalues cannot restore
the claimed exponential smallness in the q=3 model. -/
theorem full_fixed_lower (hw : Wells 3 s θ φ) (hr : 0 < r) :
    ∀ᶠ n : ℕ in atTop, exp (-(n*r)) ≤ allGapAt 3 n s := by
  filter_upwards [eventually_ge_atTop 64,fixed_lower hw hr,spacing_slow 3 hr] with n hn he ht
  exact (le_min ht.le he).trans (ordered hn le_rfl ⟨hw.1.1.le,hw.1.2.le⟩).1

/-- The fixed-time logarithmic rate remains zero even with all spin sectors present. -/
theorem full_fixed_rate (hw : Wells 3 s θ φ) :
    Tendsto (fun n : ℕ => -log (allGapAt 3 n s)/n) atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨?_,?_⟩
  · intro a ha
    filter_upwards [eventually_ge_atTop 64,full_fixed_lower hw zero_lt_one,
      (tendsto_order.mp (fixed_rate hw)).1 a ha] with n hn he hh
    have hg := log_le_log ((exp_pos _).trans_le he)
      (ordered hn le_rfl ⟨hw.1.1.le,hw.1.2.le⟩).2
    exact hh.trans_le (div_le_div_of_nonneg_right (neg_le_neg hg) (Nat.cast_nonneg _))
  intro b hb
  filter_upwards [eventually_ge_atTop 4,full_fixed_lower hw (half_pos hb)] with n hn he
  have hh := log_le_log (exp_pos _) he
  rw [log_exp] at hh
  exact (div_lt_iff₀ (by positivity : (0:ℝ) < n)).mpr
    (by linarith only [hh,mul_pos (by positivity : (0:ℝ) < n) hb])

/-- A single q=3 transition exhibits the strict discrepancy between the two
readings of Eq. (25), with no restriction of the Hilbert basis. -/
theorem full_counterexample :
    ∃ s ∈ Set.Ioo (8681/20000:ℝ) (4341/10000), ∃ θ φ, Wells 3 s θ φ ∧
      0 < instantonAction 3 s θ φ ∧
      Tendsto (fun n : ℕ => -log (allGapAt 3 n s)/n) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ => -log (allGap 3 n)/n) atTop (𝓝 (instantonAction 3 s θ φ)) ∧
      (∀ᶠ n in atTop, allGap 3 n < allGapAt 3 n s) ∧
      ∀ T : ℕ → ℝ, (∀ᶠ n in atTop, T n ∈ Set.Icc (0:ℝ) 1 ∧
        allGapAt 3 n (T n) = allGap 3 n) → Tendsto T atTop (𝓝 s) := by
  obtain ⟨s,hs,θ,φ,hw,_⟩ := three_rate
  refine ⟨s,hs,θ,φ,hw,hw.action_pos,full_fixed_rate hw,full_minimum_rate hw le_rfl,
    ?_,fun _ h => full_locations hw le_rfl h⟩
  have hh : s ∈ Set.Icc (0:ℝ) 1 := ⟨hw.1.1.le,hw.1.2.le⟩
  filter_upwards [eventually_equal (le_refl 3),strict_shift hw] with n he ht
  exact (all_le 3 n hh).lt_of_ne fun h => ht.ne' ((he.2 s hh).mp h.symm)

end Qatlib.Papers.AdiabVsAnn02.MainResults.Detuning
