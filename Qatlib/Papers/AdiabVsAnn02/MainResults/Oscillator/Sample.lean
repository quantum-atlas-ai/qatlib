/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Oscillator.Grid
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Linear interpolation on a translated integer mesh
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

/-- Linear interpolation between adjacent nodal values. -/
def chord (t a b : ℝ) := (1-t)*a+t*b

/-- Interpolated vector starting at index l with p subdivisions per interval.
The sequence vanishes outside its specified support. -/
def sample (m l p : ℕ) (f : ℕ → ℝ) (j : ℕ) :=
  if l ≤ j ∧ j ≤ l+p*m then
    chord ((((j-l)%p:ℕ):ℝ)/p) (f ((j-l)/p)) (f ((j-l)/p+1))
  else 0

/-- Interpolation is linear in the nodal data. -/
theorem sample_linear (m l p : ℕ) (f g : ℕ → ℝ) (a b : ℝ) :
    sample m l p (a • f+b • g) = a • sample m l p f+b • sample m l p g := by
  funext j
  simp only [sample,Pi.smul_apply,Pi.add_apply,smul_eq_mul]
  split
  · unfold chord;ring
  ring

private theorem inside (hp : 0 < p) (hj : j < p) (hi : p*i+j ≤ p*m) (f : ℕ → ℝ) :
    sample m l p f (l+(p*i+j)) = chord ((j:ℝ)/p) (f i) (f (i+1)) := by
  rw [sample,ite_eq_left (by omega),Nat.add_sub_cancel_left,
    Nat.mul_add_mod,Nat.mod_eq_of_lt hj,Nat.mul_add_div hp,Nat.div_eq_of_lt hj,add_zero]

/-- Interpolation takes the prescribed value at every knot. -/
theorem sample_knot (hp : 0 < p) (hi : i ≤ m) (l : ℕ) (f : ℕ → ℝ) :
    sample m l p f (l+p*i) = f i := by
  have hh : p*i+0 ≤ p*m := by simpa using Nat.mul_le_mul_left p hi
  simpa [chord] using inside (l := l) hp hp hh f

/-- The closed interval formula holds also at the right endpoint. -/
theorem sample_cell (hp : 0 < p) (hi : i < m) (hj : j ≤ p) (l : ℕ) (f : ℕ → ℝ) :
    sample m l p f (l+(p*i+j)) = chord ((j:ℝ)/p) (f i) (f (i+1)) := by
  rcases hj.eq_or_lt with rfl|h
  · rw [← Nat.mul_succ,sample_knot hp hi,chord,div_self (by positivity)]
    ring
  have hh := Nat.mul_le_mul_left p hi
  rw [Nat.mul_succ] at hh
  exact inside hp h (by omega) f

/-- The slope is constant on each subdivided interval. -/
theorem sample_step (hp : 0 < p) (hi : i < m) (hj : j < p) (l : ℕ) (f : ℕ → ℝ) :
    sample m l p f (l+(p*i+j)+1)-sample m l p f (l+(p*i+j)) = (f (i+1)-f i)/p := by
  rw [Nat.add_assoc,Nat.add_assoc (p*i),sample_cell hp hi hj,
    sample_cell hp hi hj.le,chord,chord,Nat.cast_succ]
  ring

/-- Zero boundary data make all exterior samples vanish, including both endpoints. -/
theorem Dirichlet.outer (hf : Dirichlet m f) (hp : 0 < p)
    (hj : j ≤ l ∨ l+p*m ≤ j) : sample m l p f j = 0 := by
  rcases hj with hl|hr
  · rcases hl.eq_or_lt with rfl|h
    · simpa using (sample_knot (i := 0) hp (Nat.zero_le m) j f).trans hf.1
    rw [sample,ite_eq_right (by omega)]
  rcases hr.eq_or_lt with rfl|h
  · exact (sample_knot hp le_rfl l f).trans hf.2
  rw [sample,ite_eq_right (by omega)]

end Qatlib.Papers.AdiabVsAnn02.MainResults.Oscillator
