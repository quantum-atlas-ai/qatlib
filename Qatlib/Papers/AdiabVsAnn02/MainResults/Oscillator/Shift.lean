/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Oscillator.Leading
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Independence of the common shift and the explicit limiting polynomial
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

/-- The quartic coefficient of the scalar oscillator. -/
def fourthPower := multiple critical center*(factor center rootAtSplit)^4

/-- The detuning multiplies this quadratic coefficient. -/
def secondPower :=
  2*multiple critical center*(factor center rootAtSplit)^2*detuning critical center

/-- The linear perturbation from the finite root penalty in the coordinate
which increases with ordinary Hamming weight. -/
def firstPower := -tilt critical center

/-- Additive offset created by completing the square. -/
def constantTerm (α : ℝ) := multiple critical center*(detuning critical center*α)^2

/-- The limiting potential in ordinary polynomial notation. -/
theorem polynomial (α x : ℝ) :
    potential α x = fourthPower*x^4+secondPower*α*x^2+firstPower*x+constantTerm α := by
  unfold potential localModel fourthPower secondPower firstPower constantTerm
  ring

/-- The leading coefficient of this scalar polynomial is strictly positive. -/
theorem fourth_positive : 0 < fourthPower := by
  have hu := Set.Ioo_subset_Icc_self center_in
  exact mul_pos (multiple_pos split_in hu) (pow_pos (factor_positive hu) _)

/-- Subtracting the added scalar from a variational level removes every
dependence on which sufficiently high reference energy was used. -/
theorem scalar_shift (q : Bool) (hβ : High α β) (hr : High α r) :
    scalar q α β-β = scalar q α r-r := by
  let U := Ultrafilter.of (atTop : Filter ℕ)
  have he : Tendsto (fun n => offset n (windowAt n α)) U (𝓝 α) :=
    tendsto_const_nhds.congr' (Eventually.of_forall fun _ => (offset_window _ _).symm)
  have ht (x : ℝ) (hx : High α x) :
      Tendsto (fun n => (eigen q n (windowAt n α)-baseline n (windowAt n α))/core n)
        U (𝓝 (scalar q α x-x)) := by
    have w : Window U (fun n => windowAt n α) α x := ⟨Ultrafilter.of_le _,he,hx⟩
    exact ((w.limit q).sub_const x).congr'
      (Eventually.of_forall fun n => show value q n (windowAt n α) x-x = _ from
        add_sub_cancel_right _ _)
  exact tendsto_nhds_unique (ht β hβ) (ht r hr)

/-- The splitting can be computed with any shift satisfying the reserve bound. -/
theorem shift_invariant (hβ : High α β) :
    splitting α = scalar true α β-scalar false α β := by
  rw [splitting]
  linarith only [scalar_shift true (shift_high α) hβ,scalar_shift false (shift_high α) hβ]

/-- If a stronger two-term expansion holds then its first coefficient is
necessarily the scalar minimum. No fit parameters enter this test. -/
theorem leading_unique {A B : ℝ}
    (hh : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)*bushGap n-B*core n) atTop (𝓝 A)) :
    A = leading := by
  have ht := hh.add (unit_zero.const_mul B)
  rw [mul_zero,add_zero] at ht
  exact tendsto_nhds_unique
    (ht.congr' (Eventually.of_forall fun _ => sub_add_cancel _ _)) coefficient

end Qatlib.Papers.AdiabVsAnn02.MainResults.Oscillator
