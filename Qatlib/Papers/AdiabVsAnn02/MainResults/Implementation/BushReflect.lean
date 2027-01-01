/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.BushThird
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A real reflection for residual control of either low eigenstate

Ground-state and gap estimates for [AdiabVsAnn02],
arXiv:quant-ph/0201031v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation

open Qatlib.Papers.AdiabVsAnn02.MainResults
open Real Finset Filter Critical BushGap Oscillator Hermite
open scoped Topology
variable {n i j k l m p : ℕ} {s a b c h u v x y z α β d r e ε δ σ τ : ℝ}
variable {f g F G : ℕ → ℝ} {q : Bool} {E L μ T K R : ℝ}

namespace Correction

/-- The low pair lies in the quantitative range used for detuning estimates. -/
structure Regular (P : Doublet n a) : Prop where
  /-- There are at least two sites. -/
  size : 1 ≤ n
  /-- The detuning stays in the specified band. -/
  band : Band a
  /-- An upper bound separated from the harmonic barrier. -/
  upper : P.val true ≤ 0.49
  /-- A lower bound on the low splitting. -/
  gap : 0.55 ≤ P.val true-P.val false

variable {P : Doublet n a}

/-- Removing an orthogonal projection onto one normalized eigenstate. -/
def away (n : ℕ) (g f : ℕ → ℝ) := f-dot n g f • g

/-- The subtracted component vanishes from the new inner product. -/
theorem away_orth (h : mass₁ n g = 1) (f : ℕ → ℝ) : dot n g (away n g f) = 0 := by
  rw [away,dot_sub,dot_scale,dot_self,h,mul_one,sub_self]

/-- The removed squared norm is exactly the square of the inner product. -/
theorem away_mass (h : mass₁ n g = 1) (f : ℕ → ℝ) :
    mass₁ n (away n g f) = mass₁ n f-dot n g f^2 := by
  rw [away,mass_sub,mass_scale,h,dot_scale,exchange n f g]
  ring

/-- The remainder of a vector already orthogonal to one low level
is orthogonal to both after removing the other. -/
theorem Doublet.remove (P : Doublet n a) (hf : dot n (P.vec q) f = 0) (p : Bool) :
    dot n (P.vec p) (away n (P.vec (!q)) f) = 0 := by
  by_cases he : p = !q
  · rw [he]
    exact away_orth (P.unit _) _
  have hp : p = q := by cases p <;> cases q <;> simp_all
  rw [hp,away,dot_sub,dot_scale,P.flip,hf,mul_zero,sub_zero]

/-- Both levels satisfy the same upper estimate. -/
theorem Regular.ceiling (h : Regular P) (q : Bool) : P.val q ≤ 0.49 := by
  cases q
  · exact P.ordered.trans h.upper
  exact h.upper

/-- A sign choice on the opposite state keeps the tested difference positive. -/
theorem Regular.sign (h : Regular P) (hl : |L-P.val q| ≤ 0.002) :
    ∃ t : ℝ, t^2 = 1 ∧ 0.218 ≤ t*(P.val (!q)-L) := by
  obtain ⟨hu,hv⟩ := abs_le.mp hl
  cases q
  · exact ⟨1,one_pow _,by simp only [Bool.not_false]; linarith only [h.gap,hv]⟩
  exact ⟨-1,by norm_num,by simp only [Bool.not_true]; linarith only [h.gap,hu]⟩

/-- Expanding along a unit eigenstate and an orthogonal direction. -/
theorem State.reflect (hg : State n a E g) (hf : dot n g f = 0) (x t : ℝ) :
    mass₁ n (f+(t*x) • g) = mass₁ n f+(t*x)^2 ∧
    dot n (f+(t*x) • g) (f+x • g) = mass₁ n f+t*x^2 ∧
    mix n a (f+(t*x) • g) (f+x • g) = bench n a f+t*x^2*E := by
  have hh := (exchange n f g).trans hf
  have hc := (mix_comm n a g f).trans (hg.2 f)
  rw [← dot_self]
  simp only [add_dot,dot_add,dot_scale,scale_dot,add_mix,mix_add,scale_mix,mix_scale]
  simp only [dot_self,hg.1,hg.2,hc,hf,hh,mix_self]
  constructor
  · ring
  constructor <;> ring

end Correction

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
