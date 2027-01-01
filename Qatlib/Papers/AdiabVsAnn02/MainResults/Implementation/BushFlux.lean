/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.BushLinkDiff
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Reducing the kinetic correction to finite raw position moments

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

variable {X Y Z S A B : ℕ → ℝ} {I J : ℕ → ℕ} {H G₁ G₂ : ℕ → ℕ → ℝ}
variable {C M : ℝ} {r₁ r₂ : ℕ}
variable {L₁ L₂ : ℕ → ℕ} {U V W Y₁ Y₂ Z₁ Z₂ : ℕ → ℕ → ℝ}
variable {F₁ F₂ : ℕ → ℕ → ℝ × ℝ}

/-- The symmetric part of testing a discrete derivative against the position times
the state consists of the first kinetic moment and two finite-step corrections. -/
theorem derivative_identity (m i : ℕ) (g : ℕ → ℝ) :
    stiffness m i*(times m 1 g (i+1)-times m 1 g i)*(g (i+1)-g i) =
      site m i*bondCost m g i+spacing m width/2*
        (bondCost m g i+stiffness m i*(g (i+1)^2-g i^2)) := by
  have ht := site_step m i
  rw [times,times,bondCost,sub_eq_iff_eq_add.mp ht]
  ring

/-- Exact weighted mean contributed by the potential. -/
theorem potential_mean (m : ℕ) (a : ℝ) (g : ℕ → ℝ) :
    (∑ i ∈ range (m+1), diagonal m a i*times m 1 g i*g i) =
      fourthPower*moment m 5 g+a*moment m 3 g-Hermite.bias*moment m 2 g+
        Hermite.slope width*weighted m (fun i => Hermite.error m i*site m i) g := by
  simp only [weighted,moment,dot,mul_sum,← sum_add_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [times,diagonal,Hermite.quartic]
  ring

/-- Complete finite correction to the kinetic moment identity. -/
def fluxError (m : ℕ) (g : ℕ → ℝ) :=
  Hermite.slope width*weighted m (fun i => Hermite.error m i*site m i) g+
  spacing m width/2*(Hermite.kinetic m width g+weighted m (imbalance m) g)

/-- Multiplication by position in the weak equation. This is an exact
finite-dimensional identity for either ordered level. -/
theorem State.flux (h : State n a E g) :
    Correction.flux n g = E*moment n 1 g-fourthPower*moment n 5 g-
      a*moment n 3 g+Hermite.bias*moment n 2 g-fluxError n g := by
  have he := h.2 (times n 1 g)
  have ht := sum_congr (rfl : range n = range n) fun i _ => derivative_identity n i g
  rw [sum_add_distrib,← mul_sum,sum_add_distrib,summation] at ht
  change (∑ i ∈ range n, stiffness n i*(times n 1 g (i+1)-times n 1 g i)*(g (i+1)-g i)) =
    Correction.flux n g+spacing n width/2*
      (Hermite.kinetic n width g+weighted n (imbalance n) g) at ht
  rw [mix,potential_mean] at he
  unfold stiffness at ht
  rw [ht] at he
  have hh : dot n (times n 1 g) g = moment n 1 g := rfl
  rw [hh] at he
  rw [fluxError]
  linarith only [he]

end Correction

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
