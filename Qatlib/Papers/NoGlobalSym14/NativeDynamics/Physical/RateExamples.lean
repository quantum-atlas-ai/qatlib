/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical.SourceWindow
public import Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical.LatinSearch
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The two jumping rates on actual graph families

We study the physical search on strongly regular graphs in [JanmarkMeyerWong2014].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical

open SimpleGraph Qatlib.Foundations.GraphModelMath.SrgQuotient
open Matrix Filter Set Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder


namespace Tuning

open ScalarModels
variable {V : ℕ → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : (i : ℕ) → SimpleGraph (V i)} [∀ i, DecidableRel (G i).Adj]
variable {N K L M : ℕ → ℕ} {T γ : ℕ → ℝ}

/-- Both rates work on the same dense family, although their finite
values always differ on the nondegenerate tail. In particular the
choice in (6) is sufficient there without being unique. -/
theorem both (h : family G N K L M) (hc : positive_density N K)
    (w : (i : ℕ) → V i) :
    (∀ᶠ i in atTop, gammaC1 (K i) < gammaC2 (K i) (N i) (M i)) ∧
    Tendsto (fun i => success (G i) (w i) (gammaC1 (K i)) (stop (N i))) atTop (𝓝 1) ∧
    Tendsto (fun i => success (G i) (w i) (gammaC2 (K i) (N i) (M i))
      (stop (N i))) atTop (𝓝 1) := by
  refine ⟨?_,case_one h hc w,case_two h w⟩
  filter_upwards [h.2] with i hi
  obtain ⟨_,hk,hb,hm⟩ := hi
  have hn : 1 < (N i:ℝ) := by exact_mod_cast (by omega : 1 < N i)
  unfold gammaC1 gammaC2
  exact lt_add_of_pos_right _ (by positivity)

/-- The first rate is outside the required window on Latin square
graphs: the relative error in search units equals s/(2s+3). -/
theorem latin_error {s : ℕ} (hs : 3 ≤ s) :
    Real.sqrt (↑(s^2:ℕ)) * offset (s^2) (3*(s-1)) 6 = (s:ℝ)/(2*s+3) := by
  have hn : 1 < s^2 := by nlinarith
  have hk : 0 < 3*(s-1) := by omega
  have ht := total_pos hn hk 6
  rw [offset,Nat.cast_pow,Real.sqrt_sq (Nat.cast_nonneg _)]
  field_simp
  unfold total
  rw [Nat.cast_mul,Nat.cast_sub (by omega)]
  push_cast
  ring

/-- Substituting (6) for (7) fails on the explicit rigid examples,
even with a separate choice of time and marked cell on each graph. -/
theorem rigid_failure (w : (i : ℕ) → Latin.Cell (Latin.exampleBoard i)) (T : ℕ → ℝ) :
    ¬ Tendsto (fun i => success (Latin.graph (Latin.exampleBoard i)) (w i)
      (gammaC1 ↑(3*(Latin.side i-1):ℕ)) (T i)) atTop (𝓝 1) := by
  intro hp
  have he := (first_iff Latin.examples w).mp ⟨T,hp⟩
  obtain ⟨i,hi⟩ := (he.eventually (gt_mem_nhds (show (0:ℝ) < 1/3 by norm_num))).exists
  have hs := Latin.large_side i
  have hh : (8:ℝ) ≤ Latin.side i := by exact_mod_cast hs
  change Real.sqrt ↑(Latin.side i^2:ℕ)*offset (Latin.side i^2) (3*(Latin.side i-1)) 6 < 1/3 at hi
  rw [latin_error (by omega),div_lt_div_iff₀ (by positivity) (by norm_num)] at hi
  linarith

end Tuning

end Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical
