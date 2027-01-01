/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.BushProjectWeights
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Unweighted gradient bounds through the physical endpoint layers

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

/-- The exact outgoing edge dominates half the transverse weight evaluated
at the adjacent cell midpoint, up to the last positive edge. -/
theorem edge_mid (hi : i < n) :
    Critical.span (pos n i) ≤ 2*(Coherent.edge n i/N n) := by
  have hp := size_pos n
  have ht : 1 ≤ (n:ℝ)-i := by
    have h : (i:ℝ)+1 ≤ n := by exact_mod_cast hi
    linarith only [h]
  have hq := Nat.cast_nonneg (α := ℝ) i
  rw [← mul_div_assoc,le_div_iff₀' hp]
  change middle n i ≤ _
  apply (sq_le_sq₀ (mul_nonneg hp.le (span_pos (pos_range hi.le)).le)
    (mul_nonneg zero_le_two (sqrt_nonneg _))).mp
  change middle n i^2 ≤ (2*Coherent.edge n i)^2
  rw [middle_sq hi.le,mul_pow,(edge_squares hi.le).2]
  have ha : (n:ℝ)-i+1/2 ≤ 2*((n:ℝ)-i) := by linarith only [ht]
  have hb : (i:ℝ)+1/2 ≤ 2*((i:ℝ)+1) := by linarith only [hq]
  linarith only [mul_le_mul ha hb (by positivity) (by linarith only [ht])]

/-- The inverse physical edge on the positive bonds has polynomial growth.
This estimate is needed only for the physical projection. -/
theorem inverse_tension (hs : s ∈ Set.Ioo (0:ℝ) 1) (hi : i < n) :
    1 ≤ (2*(Critical.span (pos n i))⁻¹/drive s)*tension n s i := by
  have hp := span_pos (pos_range hi.le)
  have hd : 0 < drive s := half_pos (sub_pos.mpr hs.2)
  rw [tension,← mul_assoc,div_mul_cancel₀ _ hd.ne',mul_comm (2:ℝ),mul_assoc,
    inv_mul_eq_div,one_le_div hp]
  exact edge_mid hi

/-- Forward difference per unit distance, on the physical mesh. -/
def slopeAt (n : ℕ) (f : ℕ → ℝ) (i : ℕ) := (f (i+1)-f i)/Oscillator.mesh n

/-- Exact scaling relation of the discrete derivative and the form. -/
theorem slopeAt_cost (n i : ℕ) (s : ℝ) (f : ℕ → ℝ) :
    tension n s i*slopeAt n f i^2 = conduct n s i*(f (i+1)-f i)^2 := by
  rw [slopeAt,conduct,div_pow,← mul_div_assoc,div_mul_eq_mul_div]

/-- All polynomial moments of the raw scaled gradient are bounded,
without a vanishing kinetic multiplier at either end. -/
theorem Low.derivative (h : Low q S F₁) (hs : Centered S) :
    Moments id point (fun n i => slopeAt n (projected S F₁ n) i^2) := by
  have hv : Tendsto (fun n => drive (S n)) atTop (𝓝 (drive Bifurcation.critical)) :=
    (hs.near.limit.const_sub 1).div_const 2
  have hd : 0 < drive Bifurcation.critical := half_pos (sub_pos.mpr split_in.2)
  have hu := (inverse_span.left 2).ratio (G₁ := fun n _ => drive (S n)) (half_pos hd)
    ((hv.eventually (lt_mem_nhds (half_lt_self hd))).mono fun _ h _ _ => h.le)
  refine (h.gradient hs).polynomial (fun n => Nat.le_succ n) hu ?_
  filter_upwards [hs.near.inside] with n hn i hi
  refine ⟨sq_nonneg _,?_⟩
  rw [← slopeAt_cost,← mul_assoc]
  apply le_mul_of_one_le_left (sq_nonneg _)
  exact (inverse_tension hn hi).trans
    (mul_le_mul_of_nonneg_right (le_abs_self _) (tension_nonneg hn.2.le _ _))

end Correction

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
