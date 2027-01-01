/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.BushRules
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A first-order displacement formula with polynomially bounded quadratic error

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

/-- Signed physical displacement, positive toward increasing layer index. -/
def distance (n i : ℕ) := core n*point n i

/-- A linear displacement has one power of the small parameter. -/
theorem distance_spread : Spread 1 distance := core_rate.spread.mul point_spread

/-- The critical displacement is the exact coordinate difference. -/
theorem distance_eq (n i : ℕ) : distance n i = Oscillator.center-pos n i := by
  rw [distance,point,mul_div_cancel₀ _ (core_pos _).ne']

/-- A first-order expansion in the signed displacement, uniform up to a
polynomial in scaled position on the entire physical interval. -/
def Jet (H : ℕ → ℕ → ℝ) (a b : ℝ) :=
  Spread 2 (fun n i => H n i-a-b*distance n i)

/-- A constant has no first correction. -/
theorem jet_const (a : ℝ) : Jet (fun _ _ => a) a 0 := by
  refine ⟨0,1,zero_lt_one,Eventually.of_forall fun n i _ => ?_⟩
  simp only [sub_self,zero_mul,abs_zero,pow_zero,mul_one,one_mul]
  exact sq_nonneg _

/-- The coordinate itself has signed derivative minus one. -/
theorem jet_pos : Jet pos Oscillator.center (-1) := by
  apply Spread.congr (show Spread 2 _ from jet_const Oscillator.center)
  exact Eventually.of_forall fun n i _ => by rw [distance_eq];ring

/-- A size-dependent perturbation of second order has zero linear term. -/
theorem jet_time (h : Rate 2 (fun n => S n-a)) : Jet (fun n _ => S n) a 0 :=
  h.spread.congr (Eventually.of_forall fun _ _ _ => by ring)

/-- The constant term alone has a first-order error. -/
theorem Jet.linear (h : Jet H a b) : Spread 1 (fun n i => H n i-a) := by
  unfold Jet at h
  exact ((h.lower (by decide : 1 ≤ 2)).add (distance_spread.left b)).congr
    (Eventually.of_forall fun _ _ _ => by ring)

/-- Every such array is bounded by a fixed polynomial in the scaled position. -/
theorem Jet.bound (h : Jet H a b) : Spread 0 H :=
  ((h.linear.lower (by decide : 0 ≤ 1)).add (const_spread a)).congr
    (Eventually.of_forall fun _ _ _ => by ring)

/-- Sum of linear expansions. -/
theorem Jet.add (h : Jet H a b) (g : Jet G₁ c d) :
    Jet (fun n i => H n i+G₁ n i) (a+c) (b+d) := by
  unfold Jet at *
  exact (h.add g).congr (Eventually.of_forall fun _ _ _ => by ring)

/-- Difference of linear expansions. -/
theorem Jet.sub (h : Jet H a b) (g : Jet G₁ c d) :
    Jet (fun n i => H n i-G₁ n i) (a-c) (b-d) := by
  unfold Jet at *
  exact (h.sub g).congr (Eventually.of_forall fun _ _ _ => by ring)

/-- Product rule including the product of the two first-order changes. -/
theorem Jet.mul (h : Jet H a b) (g : Jet G₁ c d) :
    Jet (fun n i => H n i*G₁ n i) (a*c) (b*c+a*d) := by
  have hh := h.linear.mul g.linear
  unfold Jet at *
  exact (((h.left c).add (g.left a)).add hh).congr
    (Eventually.of_forall fun _ _ _ => by ring)

end Correction

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
