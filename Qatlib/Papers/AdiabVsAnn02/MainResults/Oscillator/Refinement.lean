/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Oscillator.Nodal
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Kinetic energy after rounding the endpoints of all coarse intervals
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

variable {U : Ultrafilter ℕ} {S X Y : ℕ → ℝ} {I J : ℕ → ℕ}
open ActionRate (all_choices compact_limit select)

/-- The scalar physical gradient, with the local root spin suppressed. -/
def motion (n : ℕ) (s : ℝ) (f : ℕ → ℝ) :=
  ∑ i ∈ range n, tension n s i/mesh n^2*(f (i+1)-f i)^2

/-- The product of the rounded width with its inverse limiting scale
approaches one uniformly over the entire support of a fixed trial. -/
theorem Window.width_bound (w : Window U S α β) (D : Grid) (he : 0 < ε) :
    ∀ᶠ n in U, ∀ l p, Fit D n l p → ∀ i, l ≤ i → i < l+p*D.last →
      tension n (S n) i/mesh n^2 ≤ (1+ε)*(kineticRate/D.step^2)*(p:ℝ)^2 := by
  let K := (1+ε)*(kineticRate/D.step^2)
  have hD := D.positive
  have ht := kinetic_pos
  have hK : 0 ≤ K := by unfold K;positivity
  have hu := (((w.small.const_sub D.step).pow 2).const_mul K)
  rw [sub_zero,show K*D.step^2 = (1+ε)*kineticRate by unfold K;field_simp] at hu
  have hl : kineticRate+ε*kineticRate/2 < (1+ε)*kineticRate := by
    linarith only [mul_pos he ht]
  filter_upwards [w.local_estimate (R := D.radius) (half_pos (mul_pos he ht)) w.small,
    hu.eventually (lt_mem_nhds hl)] with n hh hr l p d i hi hj
  have hc := (abs_le.mp (hh i (hj.le.trans d.valid) (d.bounded hi hj.le)).1).2
  have hb : D.step-mesh n ≤ p*mesh n := by linarith only [d.width.2]
  have hp : 0 ≤ D.step-mesh n := by
    have hq : (1:ℝ) ≤ p := by exact_mod_cast d.count
    exact sub_nonneg.mpr ((le_mul_of_one_le_left (mesh_pos _).le hq).trans d.width.1)
  change kineticRate+ε*kineticRate/2 < K*(D.step-mesh n)^2 at hr
  have hv := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp hb 2) hK
  rw [mul_pow] at hv
  rw [div_le_iff₀ (sq_pos_of_pos (mesh_pos _)),mul_assoc K]
  linarith only [hc,hr,hv]

/-- The scaled kinetic energy of any compactly supported interpolation
is within a prescribed one-sided relative error of its trial bound. -/
theorem Window.sample_motion (w : Window U S α β) (D : Grid) (he : 0 < ε) :
    ∀ᶠ n in U, ∀ l p, Fit D n l p → ∀ f, Dirichlet D.last f →
      motion n (S n) (sample D.last l p f) ≤
        p*((1+ε)*(kineticRate/D.step^2*jumps D.last f)) := by
  filter_upwards [w.width_bound D he] with n hn l p d f hf
  let K := (1+ε)*(kineticRate/D.step^2)
  have hp := d.count
  have hq : 0 < (p:ℝ) := by exact_mod_cast hp
  let g := sample D.last l p f
  calc
    _ ≤ K*(p:ℝ)^2*jumps n g := by
      rw [jumps,mul_sum]
      refine sum_le_sum fun i _ => ?_
      by_cases h : l ≤ i ∧ i < l+p*D.last
      · exact mul_le_mul_of_nonneg_right (hn _ _ d i h.1 h.2) (sq_nonneg _)
      have h₀ := hf.outer hp (show i ≤ l ∨ l+p*D.last ≤ i by omega)
      have h₁ := hf.outer hp (show i+1 ≤ l ∨ l+p*D.last ≤ i+1 by omega)
      simp [g,h₀,h₁]
    _ = _ := by
      rw [show jumps n g = jumps D.last f/p from hf.sample_jumps hp d.valid]
      unfold K
      field_simp

end Qatlib.Papers.AdiabVsAnn02.MainResults.Oscillator
