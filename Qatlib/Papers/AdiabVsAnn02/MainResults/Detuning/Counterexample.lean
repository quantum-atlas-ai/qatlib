/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Detuning.FixedRate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Correction to the fixed-time sentence immediately before Eq. (25)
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

/-- At the fixed scalar transition, even an arbitrary polynomial prefactor
times an exponential of strictly negative rate eventually lies below the true gap. -/
theorem dominates (hw : Wells 3 s θ φ) (hr : 0 < r) (C : ℝ) (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, C*(n:ℝ)^k*exp (-(n*r)) < symGapAt 3 n s := by
  have ht := absorb le_rfl tendsto_const_nhds (show -r < -(r/2) by linarith only [hr]) C k
  filter_upwards [ht,fixed_lower hw (half_pos (half_pos hr)),eventually_ge_atTop 1] with n hh he hn
  rw [← mul_neg]
  refine hh.trans_lt (lt_of_lt_of_le (exp_lt_exp.mpr ?_) he)
  linarith only [mul_pos (by positivity : (0:ℝ) < n) hr]

/-- The fixed scalar time is eventually strictly suboptimal as a finite-size
minimizer, even though all actual minimizing times converge to it. -/
theorem strict_shift (hw : Wells 3 s θ φ) :
    ∀ᶠ n in atTop, symGap 3 n < symGapAt 3 n s := by
  have hp := hw.action_pos
  filter_upwards [upper_gap hw le_rfl (half_lt_self hp),fixed_lower hw (half_pos (half_pos hp)),
    eventually_ge_atTop 1] with n h₁ h₂ hn
  refine h₁.trans_lt (lt_of_lt_of_le (exp_lt_exp.mpr ?_) h₂)
  exact neg_lt_neg (mul_lt_mul_of_pos_left (half_lt_self (half_pos hp)) (by positivity : (0:ℝ) < n))

/-- Under the stated symmetry convention, the same q=3 model has rate zero
at its exact scalar switching time and the strictly positive action rate at
its physical minimum. The two readings therefore give distinct assertions. -/
theorem counterexample :
    ∃ s ∈ Set.Ioo (8681/20000:ℝ) (4341/10000), ∃ θ φ, Wells 3 s θ φ ∧
      0 < instantonAction 3 s θ φ ∧
      Tendsto (fun n : ℕ => -log (symGapAt 3 n s)/n) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ => -log (symGap 3 n)/n) atTop (𝓝 (instantonAction 3 s θ φ)) ∧
      (∀ᶠ n in atTop, symGap 3 n < symGapAt 3 n s) ∧
      ∀ T : ℕ → ℝ, (∀ᶠ n in atTop, T n ∈ Set.Icc (0:ℝ) 1 ∧
        symGapAt 3 n (T n) = symGap 3 n) → Tendsto T atTop (𝓝 s) := by
  obtain ⟨s,hs,θ,φ,hw,he⟩ := three_rate
  exact ⟨s,hs,θ,φ,hw,hw.action_pos,fixed_rate hw,he,strict_shift hw,
    fun _ h => minimizer_limit hw le_rfl h⟩

end Qatlib.Papers.AdiabVsAnn02.MainResults.Detuning
