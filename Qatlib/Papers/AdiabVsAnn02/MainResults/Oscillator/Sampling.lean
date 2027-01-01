/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Oscillator.Residues
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Mass and potential estimates for every interpolated trial
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Oscillator

open Real

open Critical Bifurcation BushGap Finset Filter
open scoped Topology

variable {n i j k m p : ℕ} {s a b h u v x y z α β d r e ε δ : ℝ}
open Coherent Tunneling Matrix
variable {f g c : ℕ → ℝ} {F G : ℕ → ℝ × ℝ} {A B : ℝ × ℝ}
variable {q : Bool} {B₀ E L μ T K R : ℝ}
variable {D : Grid}
variable {l o : ℕ}

/-- A point on the line segment loses at most the square of the endpoint difference
in squared norm. -/
theorem chord_lower (t x y : ℝ) :
    chord t (x^2) (y^2)-(y-x)^2 ≤ chord t x y^2 := by
  unfold chord
  linarith only [sq_nonneg ((t-1/2)*(y-x)),sq_nonneg (y-x)]

/-- Convexity with different upper coefficients at the two endpoints. -/
theorem chord_upper (ht : r ∈ Set.Icc (0:ℝ) 1) (he : 0 ≤ e) (ha : e ≤ a) (hb : e ≤ b)
    (x y : ℝ) : e*chord r x y^2 ≤ chord r (a*x^2) (b*y^2) := by
  have hr := sub_nonneg.mpr ht.2
  unfold chord
  linarith only [mul_nonneg (mul_nonneg (mul_nonneg he hr) ht.1) (sq_nonneg (y-x)),
    mul_nonneg (mul_nonneg hr (sub_nonneg.mpr ha)) (sq_nonneg x),
    mul_nonneg (mul_nonneg ht.1 (sub_nonneg.mpr hb)) (sq_nonneg y)]

/-- The guaranteed mass is preserved after multiplying by the subdivision count. -/
theorem Dirichlet.sample_mass (hf : Dirichlet m f) (hp : 0 < p) (hl : l+p*m ≤ n) :
    p*capacity m f ≤ mass₁ n (sample m l p f) := by
  rw [mass₁,by_residue p m l (Nat.le_succ_of_le hl)]
  · have he : (p:ℝ)*capacity m f = ∑ _ ∈ range p, capacity m f := by
      rw [sum_const,card_range,nsmul_eq_mul]
    rw [he]
    refine sum_le_sum fun j hj => ?_
    have ht : (∑ i ∈ range m, chord ((j:ℝ)/p) (f i^2) (f (i+1)^2)) = mass₁ m f := by
      simpa [weighted,mass₁] using hf.chords ((j:ℝ)/p) (fun _ => 1)
    rw [capacity,← ht,jumps,← sum_sub_distrib]
    refine sum_le_sum fun i hi => ?_
    rw [sample_cell hp (mem_range.mp hi) (mem_range.mp hj).le]
    exact chord_lower _ _ _
  intro i hi
  rw [hf.outer hp (show i ≤ l ∨ l+p*m ≤ i by omega)]
  norm_num

/-- Comparison of physical fine-grid coefficients with the two adjacent
coarse nodal bounds gives a bound on weighted mass. -/
theorem Dirichlet.sample_weighted (hf : Dirichlet m f) (hp : 0 < p) (hl : l+p*m ≤ n)
    (hc : ∀ i, i < m → ∀ j, j < p → 0 ≤ g (l+(p*i+j)) ∧
      g (l+(p*i+j)) ≤ c i ∧ g (l+(p*i+j)) ≤ c (i+1)) :
    weighted n g (sample m l p f) ≤ p*weighted m c f := by
  rw [weighted,by_residue p m l (Nat.le_succ_of_le hl)]
  · have he : (p:ℝ)*weighted m c f = ∑ _ ∈ range p, weighted m c f := by
      rw [sum_const,card_range,nsmul_eq_mul]
    rw [he]
    refine sum_le_sum fun j hj => ?_
    rw [← hf.chords ((j:ℝ)/p)]
    refine sum_le_sum fun i hi => ?_
    obtain ⟨ha,hb,hd⟩ := hc i (mem_range.mp hi) j (mem_range.mp hj)
    have ht : (j:ℝ) ≤ p := by exact_mod_cast (mem_range.mp hj).le
    rw [sample_cell hp (mem_range.mp hi) (mem_range.mp hj).le]
    exact chord_upper ⟨by positivity,(div_le_one (by positivity)).mpr ht⟩ ha hb hd _ _
  intro i hi
  rw [hf.outer hp (show i ≤ l ∨ l+p*m ≤ i by omega)]
  norm_num

end Qatlib.Papers.AdiabVsAnn02.MainResults.Oscillator
