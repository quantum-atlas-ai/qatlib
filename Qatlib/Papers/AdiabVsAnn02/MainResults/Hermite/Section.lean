/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Hermite.Ladder
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Finite sections of the real occupation-space quadratic forms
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

/-- Squared norm of the first m coefficients, counted from zero. -/
def normSq (m : ℕ) (f : ℕ → ℝ) := ∑ i ∈ range m, f i^2

/-- The finite spin form with specified cutoffs on the three parts. -/
def Sheet.window (A : Sheet) (n m p k : ℕ) (f : ℕ → ℝ) :=
  (∑ i ∈ range m, A.diag i*f i^2)+
    A.second*normSq p (A.line n f)+A.fourth*normSq k (A.square n f)

/-- The corresponding limiting section. -/
def Sheet.sectionCost (A : Sheet) (m p k : ℕ) (f : ℕ → ℝ) :=
  (∑ i ∈ range m, A.diag i*f i^2)+
    A.second*normSq p (A.firstRow f)+A.fourth*normSq k (A.secondRow f)

/-- Interior lower section on m+2 inputs. The omitted positive rows
are precisely those reaching coordinates outside this input. -/
def Sheet.lo (A : Sheet) (m : ℕ) (f : ℕ → ℝ) :=
  A.sectionCost (m+2) (m+1) m f

/-- Complete upper section on m inputs. Include the two outside rows
reached by the quadratic coordinate polynomial. -/
def Sheet.hi (A : Sheet) (m : ℕ) (f : ℕ → ℝ) :=
  A.sectionCost m (m+1) (m+2) f

/-- Norms of fixed prefixes converge under entrywise convergence. -/
theorem Rows.norm (h : Rows U F f) (m : ℕ) :
    Tendsto (fun n => normSq m (F n)) U (𝓝 (normSq m f)) :=
  tendsto_finsetSum _ fun i _ => (h i).pow 2

/-- Convergence of each section separately. -/
theorem Rows.section_limit (h : Rows U F f) (hU : (U : Filter ℕ) ≤ atTop)
    (A : Sheet) (m p k : ℕ) :
    Tendsto (fun n => A.window n m p k (F n)) U (𝓝 (A.sectionCost m p k f)) := by
  obtain ⟨hl,hq⟩ := h.pair hU A
  have hd : Tendsto (fun n => ∑ i ∈ range m, A.diag i*F n i^2) U
      (𝓝 (∑ i ∈ range m, A.diag i*f i^2)) :=
    tendsto_finsetSum _ fun i _ => ((h i).pow 2).const_mul _
  exact (hd.add ((hl.norm p).const_mul _)).add ((hq.norm k).const_mul _)

/-- Conditions making all row omissions and lower-tail estimates valid. -/
structure Sheet.Valid (A : Sheet) : Prop where
  /-- Positive spatial unit. -/
  width : 0 < A.width
  /-- Nondecreasing ladder. -/
  unit : 0 ≤ A.unit
  /-- Nonnegative weight of each linear square. -/
  second : 0 ≤ A.second
  /-- Nonnegative weight of each quadratic square. -/
  fourth : 0 ≤ A.fourth

/-- Diagonal energies increase with occupation. -/
theorem Sheet.Valid.mono (h : A.Valid) : Monotone A.diag := by
  intro i j hij
  unfold Sheet.diag
  have ht : (i:ℝ) ≤ j := by exact_mod_cast hij
  linarith only [mul_le_mul_of_nonneg_left ht h.unit]

/-- Dropping a suffix of squared coefficients never increases the norm. -/
theorem normSq_le (hm : m ≤ n+1) (f : ℕ → ℝ) : normSq m f ≤ mass₁ n f :=
  sum_le_sum_of_subset_of_nonneg (range_mono hm) fun _ _ _ => sq_nonneg _

end Qatlib.Papers.AdiabVsAnn02.MainResults.Hermite
