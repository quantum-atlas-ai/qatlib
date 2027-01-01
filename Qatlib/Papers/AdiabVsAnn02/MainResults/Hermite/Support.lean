/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Hermite.Interval
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Reach of a finite trial under the two residual operators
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
variable {H : (ℕ → ℝ) → ℝ}

variable {U : Ultrafilter ℕ} {S X Y : ℕ → ℝ} {I J : ℕ → ℕ}
open ActionRate (all_choices compact_limit select)
variable {F G : ℕ → ℕ → ℝ}

/-- Support in the first m occupation numbers. -/
def Short (m : ℕ) (f : ℕ → ℝ) := ∀ i, m ≤ i → f i = 0

/-- Every linear combination respects a common cutoff. -/
theorem Short.combo (hf : Short m f) (hg : Short m g) (x y : ℝ) :
    Short m (x • f+y • g) := by
  intro i hi
  simp [hf i hi,hg i hi]

/-- Applying the coordinate observable can add one occupation. -/
theorem Short.next (h : Short m f) (n : ℕ) (σ : ℝ) :
    Short (m+1) (op n σ f) := by
  intro i hi
  simp [op,h (i-1) (by omega),h (i+1) (by omega)]

/-- Exact support cutoff for the linear residual. -/
theorem Short.line (h : Short m f) (A : Sheet) (n : ℕ) :
    Short (m+1) (A.line n f) := by
  intro i hi
  rw [Sheet.line,h.next _ _ _ hi,h _ (by omega),mul_zero,sub_zero]

/-- The quadratic residual needs at most two additional rows. -/
theorem Short.square (h : Short m f) (A : Sheet) (n : ℕ) :
    Short (m+2) (A.square n f) := by
  intro i hi
  rw [Sheet.square,(h.next _ _).next _ _ _ hi,h _ (by omega),mul_zero,sub_zero]

/-- An exact truncation of a weighted norm when the input is finitely supported. -/
theorem Short.weighted (h : Short m f) (hn : m ≤ n+1) (c : ℕ → ℝ) :
    Oscillator.weighted n c f = ∑ i ∈ range m, c i*f i^2 := by
  symm
  refine sum_subset (range_mono hn) fun i _ hi => ?_
  simp [h i (Nat.le_of_not_gt (fun p => hi (mem_range.mpr p)))]

/-- Exact truncation of ordinary mass. -/
theorem Short.mass (h : Short m f) (hn : m ≤ n+1) :
    mass₁ n f = normSq m f := by
  simpa only [Oscillator.weighted,mass₁,normSq,one_mul] using h.weighted hn (fun _ => 1)

/-- The complete upper section represents the exact energy at every
size leaving room for its two outer rows. -/
theorem Short.exact (h : Short m f) (hn : m+2 ≤ n+1) (A : Sheet) :
    A.form n f = A.window n m (m+1) (m+2) f := by
  rw [Sheet.form,h.weighted (by omega),(h.line _ _).mass (by omega),
    (h.square _ _).mass hn,Sheet.window]

/-- Convergence of all occupation energies for sequences sharing a fixed support. -/
theorem Rows.exact (h : Rows U F f) (hU : (U : Filter ℕ) ≤ atTop)
    (hf : ∀ n, Short m (F n)) (A : Sheet) :
    Tendsto (fun n => A.form n (F n)) U (𝓝 (A.hi m f)) := by
  apply (h.section_limit hU A m (m+1) (m+2)).congr'
  filter_upwards [(eventually_ge_atTop (m+2)).filter_mono hU] with n hn
  exact ((hf n).exact (by omega) A).symm

end Qatlib.Papers.AdiabVsAnn02.MainResults.Hermite
