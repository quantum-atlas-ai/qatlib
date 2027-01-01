/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.ChainDepth.Maximum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The spectral cost of any amplitude off the empty string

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

/-- Any eigenvector which is nonzero on an occupied string has energy at least two.
Use a largest such coordinate, since an exchange never reaches the vacuum. -/
theorem occupied_energy (hn : 0 < n) (he : total σ *ᵥ v = (E:ℂ) • v)
    (hu : ∃ x, x ≠ vacuum σ ∧ v x ≠ 0) : 2 ≤ E := by
  let s := Finset.univ.erase (vacuum σ)
  have hmem (x : Fin D) : x ∈ s ↔ x ≠ vacuum σ := by simp [s]
  obtain ⟨x, hx, hp, hm⟩ := maximum_on (s := s) (v := v) (by simpa only [hmem] using hu)
  have hx' := (hmem x).mp hx
  have h₁ := congrFun he x
  rw [total_action σ hn, Pi.smul_apply, smul_eq_mul] at h₁
  have h₂ : ((n + 1 + penalty σ x - E:ℝ):ℂ) * v x =
      ∑ i, v (swapBits σ i x) := by
    rw [Complex.ofReal_sub, sub_mul, ← h₁]
    ring
  have hh : ‖∑ i, v (swapBits σ i x)‖ ≤ n*‖v x‖ := by
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum (g := fun _ => ‖v x‖)
      (fun i _ => hm _ ((hmem _).mpr (swap_ne i hx')))).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← h₂, norm_mul, Complex.norm_real, Real.norm_eq_abs] at hh
  have hv := (abs_le.mp ((mul_le_mul_iff_left₀ hp).mp hh)).2
  linarith only [hv, nonempty_penalty hn hx']

/-- Any eigenvector with a nonzero vacuum coordinate has energy exactly one. -/
theorem vacuum_energy (hn : 0 < n) (he : total σ *ᵥ v = (E:ℂ) • v)
    (hx : v (vacuum σ) ≠ 0) : E = 1 := by
  have h₁ := congrFun he (vacuum σ)
  rw [vacuum_action σ hn, Pi.smul_apply, smul_eq_mul] at h₁
  have h₂ : (E:ℂ) = 1 := mul_right_cancel₀ hx (h₁.symm.trans (one_mul _).symm)
  exact_mod_cast h₂

/-- Within the eigenspace at unit energy all other coordinates vanish. -/
theorem only_vacuum (hn : 0 < n) (he : total σ *ᵥ v = (E:ℂ) • v) (hE : E = 1)
    (x : Fin D) (hx : x ≠ vacuum σ) : v x = 0 := by
  by_contra h
  have hh := occupied_energy hn he ⟨x, hx, h⟩
  linarith

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.ChainDepth
