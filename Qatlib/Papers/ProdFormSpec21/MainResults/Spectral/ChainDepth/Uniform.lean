/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.ChainDepth.Grid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Separation from the printed depth scale uniformly in the register size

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

/-- The ratio to the claimed depth scale exceeds each fixed constant for
all sufficiently long chains, uniformly in the resolution, even when it grows. -/
theorem all_grids (R : ℝ) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ D : ℕ, ∀ σ : Fin D ≃ (Fin (n+1) → Bool),
      ∀ w L m : ℕ, 2 ≤ m → 0 < L →
      1/(L:ℝ) ≤ Real.sqrt (1/(m:ℝ)/1)*min 1 1/(10*64*(↑(n+1):ℝ)) →
      ∀ gs : List (List (Fin n)), DisjointGroups ends w gs →
      productStep (1/L) (labelledLayers (bond σ) gs) =
        productStep (1/L) (labelledLayers (bond σ) (sweep n)) →
      R * depthScale (n+1) 1 (1/(m:ℝ)) 1 < parallelCost m w L gs.length := by
  filter_upwards [large_chain (2*R)] with n hn
  intro D σ w L m hm hL ht gs hd he
  have hm' : 0 < m := by omega
  have h := grid_lower hm hL ht hd he
  rw [grid_depth _ hm']
  have hh := mul_lt_mul_of_pos_right hn
    (show 0 < (↑(n+1):ℝ)*Real.sqrt m*m by positivity)
  push_cast at h hh ⊢
  linarith only [hh, h]

/-- No choice of a larger control register saves the original exact pass at
the scale (40). This statement preserves the hypothesis on segment size. -/
theorem exact_uniform (R : ℝ) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ D : ℕ, ∀ σ : Fin D ≃ (Fin (n+1) → Bool),
      ∀ r : ℕ, 2 ≤ 2^r → ∀ E : ℝ, ∀ v : EuclideanSpace ℂ (Fin D),
      ¬ OrderedReadout σ (bond σ) ends (sweep n) 64 1 R 1 (1/(2^r:ℝ)) 1 E r v := by
  filter_upwards [all_grids ((2+(10*64+1)*(R+4))*1)] with n hn
  rintro D σ r hr E v ⟨ws, L, _, hd, he, hL, _, hδ, hc, hx, _⟩
  have hh := hn D σ (slotCount (n+1)) L (2^r) hr hL (by simpa only [Nat.cast_pow, Nat.cast_ofNat] using hδ) ws hd (he _)
  rw [hc.2.1] at hx
  push_cast at hh
  exact hh.not_ge hx

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.ChainDepth
