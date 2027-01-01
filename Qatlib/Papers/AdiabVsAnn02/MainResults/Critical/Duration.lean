/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Critical.Stationary
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A polynomial physical duration for the exact linear interpolation
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Critical

open Real Coherent Tunneling Matrix Finset BushGap
variable {n i j k : ℕ} {s t u v : ℝ}

open Filter
open scoped Topology
variable {l : Filter ℕ} {U : Ultrafilter ℕ} {a b r h d z p ε δ : ℝ}
  {S : ℕ → ℝ} {I J : ℕ → ℕ}
variable {w y : ℝ}
open LinearEvolution
open Qatlib.Papers.SwitchAdiab12.MainResults Spectral
open scoped Matrix.Norms.L2Operator
variable {T : ℝ} {p : ℕ}

/-- A sufficient polynomial duration once an inverse-gap exponent is known. -/
def duration (n p : ℕ) := 444*N n^(3*p+3)

/-- This time scale is strictly positive. -/
theorem duration_pos (n p : ℕ) : 0 < duration n p := by
  have hp := size_pos n
  unfold duration;positivity

/-- The uniform leakage numerator uses the actual derivative of the
Hamiltonian. The exponent is independent of the minimizing time. -/
theorem duration_bound (hn : 1 ≤ n) (hp : 1/N n^p ≤ bushGap n) :
    Data.cost (path n).g ‖(path n).B‖ ≤ 1/N n*duration n p := by
  have hh := size_pos n
  have hg := original_bush_positive n
  have ht : (bushGap n)⁻¹ ≤ N n^p := by
    rw [← one_div,div_le_iff₀ hg,mul_comm]
    exact (div_le_iff₀ (pow_pos hh _)).mp hp
  have hv := velocity_bound hn
  change Data.cost (bushGap n) ‖velocity n‖ ≤ _
  apply le_trans (b := Data.cost (1/N n^p) (3*N n))
  · rw [Data.cost,Data.cost,one_div,inv_inv]
    apply add_le_add
    · exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ht 2)
        (by norm_num)) hv (norm_nonneg _) (by positivity)
    exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ht 3)
      (by norm_num)) (pow_le_pow_left₀ (norm_nonneg _) hv 2) (sq_nonneg _) (by positivity)
  rw [Data.cost,one_div,inv_inv,duration,one_div,← div_eq_inv_mul,le_div_iff₀ hh]
  have hl := pow_le_pow_right₀ (one_le_size n) (show p*2+2 ≤ 3*p+3 by omega)
  rw [show 3*p+3 = p*3+3 by omega] at hl ⊢
  simp only [pow_add,pow_mul] at hl ⊢
  linarith only [hl]

/-- Uniform leakage on the entire normalized path. -/
theorem leakage (hn : 1 ≤ n) (hp : 1/N n^p ≤ bushGap n)
    (hT : duration n p ≤ T) (hs : s ∈ Set.Icc (0:ℝ) 1) :
    ‖(path n).P s (run n 1 T s)-run n 1 T s‖ ≤ 1/N n := by
  have ht := (duration_pos n p).trans_le hT
  have he := (duration_bound hn hp).trans
    (mul_le_mul_of_nonneg_left hT (one_div_pos.mpr (size_pos n)).le)
  have hh := (path n).duration hs ht he (begins n) (ket_unit (uniform_unit n))
  rw [show (path n).H = generator n 1 from funext (path_eq n)] at hh
  exact hh

end Qatlib.Papers.AdiabVsAnn02.MainResults.Critical
