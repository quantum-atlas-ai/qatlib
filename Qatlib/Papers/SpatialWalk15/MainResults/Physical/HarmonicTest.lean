/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.Kernel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Probability of two nearly equal degrees

We study the Hamiltonian and search guarantees of [ChakrabortyEtAl2016].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.SpatialWalk15.MainResults.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
open MeasureTheory SimpleGraph
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {n k r m : ℕ} {p : unitInterval}
variable {x z b d a t : ℝ} {ι : Type} [Fintype ι]

/-- Frequencies suitable for measuring degree differences at order n. -/
def FrequencyTest (n m : ℕ) (p : unitInterval) (t : ℝ) :=
  0 < m ∧ 0 < t ∧ (m:ℝ)*t ≤ 1 ∧ (p:ℝ) ≤ 1/2 ∧
    (m:ℝ)^2/16 ≤ ((n-2:ℕ):ℝ)*((p:ℝ)*t^2/8)

/-- Nonzero frequencies in the test have small mean cosine. -/
theorem FrequencyTest.away (h : FrequencyTest (Fintype.card V) m p t)
    {i j : V} (hij : i ≠ j) (hx : t ≤ |x|) (hu : |x| ≤ 1) :
    mean p (fun G => Real.cos (x*(valence G i-valence G j))) ≤ 4/(m:ℝ) := by
  obtain ⟨hm,ht,_,hp,he⟩ := h
  have hh := degree_decay hp hij hu
  have hs : t^2 ≤ x^2 := by rw [← sq_abs x]; exact pow_le_pow_left₀ ht.le hx _
  have hn : (m:ℝ)^2/16 ≤ 1+((Fintype.card V-2:ℕ):ℝ)*((p:ℝ)*x^2/8) := by
    have hv := mul_le_mul_of_nonneg_left hs p.2.1
    linarith [mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg (α := ℝ) (Fintype.card V-2))]
  have hw := (mul_le_mul_of_nonneg_right hn (sq_nonneg _)).trans hh
  rw [mean_cos]
  refine (Complex.re_le_norm _).trans ?_
  rw [le_div_iff₀ (by positivity)]
  apply (sq_le_sq₀ (by positivity) (by norm_num)).mp
  rw [mul_pow]
  linarith

/-- Spacing and range of two distinct frequencies in the test. -/
theorem FrequencyTest.spacing (h : FrequencyTest n m p t)
    (hk : k < m) (hr : r < m) (he : k ≠ r) :
    t ≤ |((k:ℝ)-r)*t| ∧ |((k:ℝ)-r)*t| ≤ 1 := by
  have ht := h.2.1
  have hl : 1 ≤ |(k:ℝ)-r| := by
    rcases lt_or_gt_of_ne he with ha|ha
    · have hu : (k:ℝ)+1 ≤ r := by exact_mod_cast ha
      exact (show 1 ≤ -((k:ℝ)-r) by linarith).trans (neg_le_abs _)
    have hu : (r:ℝ)+1 ≤ k := by exact_mod_cast ha
    exact (show 1 ≤ (k:ℝ)-r by linarith).trans (le_abs_self _)
  have hv : |(k:ℝ)-r| ≤ m := by
    have hu : (k:ℝ) ≤ m := by exact_mod_cast hk.le
    have hw : (r:ℝ) ≤ m := by exact_mod_cast hr.le
    rw [abs_le]
    constructor <;> linarith [(Nat.cast_nonneg (α := ℝ) k),(Nat.cast_nonneg (α := ℝ) r)]
  rw [abs_mul,abs_of_pos ht]
  exact ⟨le_mul_of_one_le_left ht.le hl,(mul_le_mul_of_nonneg_right hv ht.le).trans h.2.2.1⟩

/-- Diagonal frequency pairs cost one, all others cost at most 4/m. -/
theorem FrequencyTest.term (h : FrequencyTest (Fintype.card V) m p t)
    {i j : V} (hij : i ≠ j) (hk : k < m) (hr : r < m) :
    mean p (fun G => Real.cos (((k:ℝ)-r)*t*(valence G i-valence G j))) ≤
      (if k = r then (1:ℝ) else 0) + 4/(m:ℝ) := by
  by_cases he : k = r
  · subst k
    simp only [sub_self,zero_mul,Real.cos_zero,mean_const,ite_true]
    exact le_add_of_nonneg_right (by positivity)
  rw [ite_eq_right he,zero_add]
  exact h.away hij (h.spacing hk hr he).1 (h.spacing hk hr he).2

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
