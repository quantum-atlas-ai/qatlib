/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.ChainDepth.Lower
public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.ChainDepth.Eligible
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Cost of preserving the original sweep in a controlled phase experiment

We use the ordered product convention in Eq. (1) of [ProdFormSpec21].
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.ChainDepth

open Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.TrotterFormula.LieStrang
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder InnerProductSpace

open PhaseCircuit

variable {D n w m r L : ℕ}
variable {σ : Fin D ≃ (Fin (n+1) → Bool)}
variable {i k : Fin n} {j q : Fin (n+1)} {x y : Fin D}
variable {us vs : List (Fin n)} {gs : List (List (Fin n))}
variable {v u : Fin D → ℂ} {A B : Matrix (Fin D) (Fin D) ℂ}
variable {t a E : ℝ}

/-- The sufficient step restriction already requires linearly many segments
for this family at t = 1, four bins, unit spectral gap and K = 64. -/
theorem many_segments (hL : 0 < L)
    (ht : 1/(L:ℝ) ≤ Real.sqrt ((1/4:ℝ)/1)*min 1 1/(10*64*(↑(n+1):ℝ))) :
    n+1 ≤ L := by
  have hr : Real.sqrt (1/4:ℝ) = 1/2 := by
    apply (Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num : (0:ℝ) < 1/2)).mpr
    norm_num
  rw [div_one, hr, min_self, mul_one, div_le_div_iff₀ (by positivity) (by positivity)] at ht
  have hh : (↑(n+1):ℝ) ≤ L := by linarith only [ht, Nat.cast_nonneg (α := ℝ) (n+1)]
  exact_mod_cast hh

/-- In the same repeated-pass circuit, using the same pulses exactly forces
quadratic depth. The hypothesis concerns equality at the actual step time. -/
theorem quadratic (hL : 0 < L)
    (ht : 1/(L:ℝ) ≤ Real.sqrt ((1/4:ℝ)/1)*min 1 1/(10*64*(↑(n+1):ℝ)))
    (hd : DisjointGroups ends w gs)
    (he : productStep (1/L) (labelledLayers (bond σ) gs) =
      productStep (1/L) (labelledLayers (bond σ) (sweep n))) :
    (n+1)*n ≤ parallelCost 4 w L gs.length := by
  have h := Nat.mul_le_mul (many_segments hL ht) (exact_unit_time hL hd he)
  unfold parallelCost
  omega

/-- At fixed resolution the depth scale in the article grows like N times √N. -/
theorem fixed_depth (n : ℕ) :
    depthScale (n+1) 1 (1/4) 1 = 8*(n+1:ℝ)*Real.sqrt (n+1:ℝ) := by
  unfold depthScale
  push_cast
  rw [show (n+1:ℝ)^3 * 1^3 / (1/4)^3 = (8*(n+1:ℝ))^2 * (n+1) by ring,
    Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity), div_one, max_self, mul_one]

/-- No fixed coefficient in (40) covers the exact schedule under these constraints. -/
theorem cost_obstruction (R : ℝ) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ D : ℕ, ∀ σ : Fin D ≃ (Fin (n+1) → Bool),
      ∀ w L : ℕ, 0 < L →
      1/(L:ℝ) ≤ Real.sqrt ((1/4:ℝ)/1)*min 1 1/(10*64*(↑(n+1):ℝ)) →
      ∀ gs : List (List (Fin n)), DisjointGroups ends w gs →
      productStep (1/L) (labelledLayers (bond σ) gs) =
        productStep (1/L) (labelledLayers (bond σ) (sweep n)) →
      R * depthScale (n+1) 1 (1/4) 1 < parallelCost 4 w L gs.length := by
  filter_upwards [large_chain (8*R)] with n hn
  intro D σ w L hL ht gs hd he
  have hu : ((n:ℝ)+1)*n ≤ parallelCost 4 w L gs.length := by
    exact_mod_cast quadratic hL ht hd he
  rw [fixed_depth]
  refine lt_of_lt_of_le ?_ hu
  linarith only [mul_lt_mul_of_pos_left hn (by positivity : 0 < (n+1:ℝ))]

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.ChainDepth
