/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Prefactor.Order
public import Qatlib.Papers.AdiabVsAnn02.MainResults.Prefactor.FullWindow
public import Qatlib.Papers.AdiabVsAnn02.MainResults.ActionValues.Rates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The polynomial prefactor estimate for the physical path minimum
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Prefactor

open Real

open Real Coherent Tunneling Triple ActionRate Filter
open StrongField (clip)
open Tracking (position factor scale)
open scoped Topology

variable {n i j k q : ℕ} {s t u v a b c r θ φ : ℝ}
  {x : ℕ → ℝ} {l : Filter ℕ} {U : Ultrafilter ℕ}
  {I J P : ℕ → ℕ} {S : ℕ → ℝ} {X : ℕ → ℕ → ℝ}

variable {L d σ H : ℝ}

open Detuning

/-- The negative-logarithm error is at most logarithmic on the full
bit basis as well. -/
theorem full_logarithmic (hw : Wells q t θ φ) (hq : 3 ≤ q) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      |log (allGap q n)+n*instantonAction q t θ φ| ≤ C*log n := by
  obtain ⟨C,hc,hg⟩ := logarithmic hw hq
  refine ⟨C,hc,?_⟩
  filter_upwards [hg,eventually_equal hq] with n h he
  rwa [he.1]

/-- A single polynomial works in both Hilbert spaces at all large sizes,
with no unknown time, energy or angle in the conclusion. The action is
given by the elementary expression at the unique positive quartic root. -/
theorem physical_order (hq : 3 ≤ q) :
    ∃ d : ℝ, 0 < d ∧ ActionValues.equation (ActionValues.epsilon q) d = 0 ∧
      let A := ActionValues.exactValue (ActionValues.epsilon q) d
      0 < A ∧ ∃ k : ℕ, ∀ᶠ n : ℕ in atTop,
        allGap q n = symGap q n ∧ exp (-(n*A))/(n:ℝ)^k ≤ allGap q n ∧
        allGap q n ≤ (n:ℝ)^k*exp (-(n*A)) := by
  obtain ⟨t,θ,φ,hw,hp⟩ := Triple.action hq
  obtain ⟨d,⟨hd,he⟩,_⟩ := ActionValues.positive_root hq
  obtain ⟨k,hk⟩ := symmetric_order hw hq
  refine ⟨d,hd,he,?_⟩
  dsimp only
  rw [← ActionValues.exact_value hq hw hd he]
  refine ⟨hp,k,?_⟩
  filter_upwards [hk,eventually_equal hq] with n h hg
  exact ⟨hg.1,h.1.trans_eq hg.1.symm,hg.1.trans_le h.2⟩

/-- Under the literal fixed-time reading at q=3 every polynomial
multiple of the true minimum is eventually smaller than the fixed-time gap.
This statement is in the physical symmetric sector of the paper. -/
theorem fixed_separation (hw : Wells 3 t θ φ) (m : ℕ) :
    ∀ᶠ n : ℕ in atTop, (n:ℝ)^m*symGap 3 n < symGapAt 3 n t := by
  obtain ⟨k,hk⟩ := symmetric_order hw le_rfl
  filter_upwards [hk,Detuning.dominates hw hw.action_pos 1 (m+k)] with n h he
  apply (mul_le_mul_of_nonneg_left h.2 (by positivity : 0 ≤ (n:ℝ)^m)).trans_lt
  rwa [one_mul,pow_add,mul_assoc] at he

end Qatlib.Papers.AdiabVsAnn02.MainResults.Prefactor
