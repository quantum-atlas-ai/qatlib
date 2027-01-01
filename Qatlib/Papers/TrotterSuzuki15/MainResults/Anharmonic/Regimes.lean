/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Anharmonic.Thresholds
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The source degree range and its precise growth regimes
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Anharmonic

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang Trajectory
open DomainFlow Coupled Symplectic Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology
open UniformSpace (Completion)
open Coupled.Schrodinger
variable {q k m r : ℕ} {s t ε δ : ℝ} {U : ℝ → Gate (Hilbert 1)} {z : Hilbert 1}


open SourceTermCount
variable {C K : ℝ}

/-- Keeping the order fixed, a single constant works over
the finite set of powers in the source example. -/
theorem Valid.mono (h : Valid q k C) (hle : C ≤ K) : Valid q k K := by
  intro s t m r hs hm hr hd U hu z δ hb
  have hs₀ := zero_le_one.trans hs
  have ht : 0 ≤ t := by simpa using (le_div_iff₀ (by positivity : 0 < (r:ℝ))).mp hd.1
  refine (h s t m r hs hm hr hd U hu z δ hb).trans ?_
  unfold localBudget
  gcongr

/-- A common error constant for q=2 through 6 at fixed order.
No upper bound uniform in k is built into this result. -/
theorem through_sextic (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ q : ℕ, 2 ≤ q → q ≤ 6 → Valid q k C := by
  have hh (i : Fin 5) := global_bound (q := i.val+2) (by omega) k
  choose C hC he using hh
  let S := ∑ i, C i
  have hi (i : Fin 5) : C i ≤ S :=
    Finset.single_le_sum (f := C) (fun j _ => (hC j).le) (Finset.mem_univ i)
  refine ⟨S,(hC 0).trans_le (hi 0),fun q hq hq' => ?_⟩
  have hv := (he ⟨q-2,by omega⟩).mono (hi _)
  rw [show (⟨q-2,by omega⟩ : Fin 5).val+2 = q by simp; omega] at hv
  exact hv

/-- When the right-hand scale in (17) is at least one, the
rounded word has the printed big-O form without an additive
term. The multiplier here depends only on the fixed order and
the chosen error constant. -/
theorem clean_count (hq : 2 ≤ q) (hC : 0 < C) (hm : 1 ≤ m)
    (ht : 0 ≤ t) (he : 0 < ε) (hl : 1 ≤ eq17Bound (k+1) q m t ε) :
    ((scheme q k m C t ε).length:ℝ) ≤
      (coefficient k C + 4*5^k) * eq17Bound (k+1) q m t ε := by
  rw [add_mul]
  exact (rounded_count k hq hC hm ht he).2.trans
    (add_le_add_right (le_mul_of_one_le_right (by positivity) hl) _)

/-- Exact thresholds for sublinear growth of the actual
charged word at the three source degrees below six. -/
theorem sublinear (h₃ : 3 ≤ q) (h₅ : q ≤ 5)
    (hC : 0 < C) (ht : 0 < t) (he : 0 < ε) :
    Tendsto (fun m : ℕ => ((scheme q k m C t ε).length:ℝ)/(m:ℝ)) atTop (𝓝 0) ↔
      (q = 3 ∧ 1 ≤ k) ∨ (q = 4 ∧ 2 ≤ k) ∨ (q = 5 ∧ 5 ≤ k) := by
  have hh := below_iff (b := 1) (k := k) (q := q) (by omega) hC ht he
  simp only [Real.rpow_one,linear_iff] at hh
  rw [hh]
  interval_cases q <;> omega

/-- For the sextic, the ratio of the actual length to the
squared cutoff tends to zero exactly at order index p≥2. -/
theorem subquadratic (hC : 0 < C) (ht : 0 < t) (he : 0 < ε) (k : ℕ) :
    Tendsto (fun m : ℕ => ((scheme 6 k m C t ε).length:ℝ)/(m:ℝ)^2) atTop (𝓝 0) ↔
      1 ≤ k := by
  simpa only [Real.rpow_two,sextic_iff] using
    (below_iff (b := 2) (k := k) (q := 6) (by decide) hC ht he)

end Qatlib.Papers.TrotterSuzuki15.MainResults.Anharmonic
