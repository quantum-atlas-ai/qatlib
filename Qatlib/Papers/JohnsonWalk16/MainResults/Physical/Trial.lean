/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.JohnsonWalk16.MainResults.Physical.Sizes
public import Qatlib.Papers.JohnsonWalk16.MainResults.Physical.Sum
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A corrected marked state supported on three shells

We study the continuous-time search of [Wong2016].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.JohnsonWalk16.MainResults.Physical

open Qatlib.Papers.JohnsonWalk16.GraphSearch
open Qatlib.Foundations.WalkReduction
open Matrix Filter Set Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
variable {n : ℕ} {v w : JohnsonVertex n 3} {t γ E β δ ε a b : ℝ}

/-- Common denominator of the two off-mark amplitudes. -/
def mass (n : ℕ) : ℝ := 2*(n:ℝ)^2 + n + 12

/-- The denominator stays strictly positive. -/
theorem mass_pos (n : ℕ) : 0 < mass n := by unfold mass; positivity

/-- Radial solution anchored at zero on the outermost layer.
The first coordinate is normalized to one, not to unit state norm. -/
def trial (n : ℕ) : ℕ → ℝ
  | 0 => 1
  | 1 => ((n:ℝ)+8)/mass n
  | 2 => 4/mass n
  | _ => 0

/-- A nearby state in the original physical space. -/
def corrected (w : JohnsonVertex n 3) := profile w (trial n)

/-- Its marked coordinate is exactly one. -/
theorem corrected_at (w : JohnsonVertex n 3) : corrected w w = 1 := by
  change (trial n (exchangeDistance w w):ℂ) = _
  rw [(zero_iff w w).mpr rfl,trial,Complex.ofReal_one]

/-- The squared error is the weighted contribution from shells one and two only. -/
theorem correction_exact (hn : 6 ≤ n) (w : JohnsonVertex n 3) :
    ‖corrected w - ket w‖^2 =
      (3*((n:ℝ)-3)*(n+8)^2 + 24*(n-3)*(n-4))/(mass n)^2 := by
  rw [corrected,remove_mark,profile_norm,Fin.sum_univ_four]
  obtain ⟨_,h₁,h₂,_⟩ := counts hn w
  have hw : (shellCount w 2:ℝ) = 3*((n:ℝ)-3)*(n-4)/2 := by linarith
  norm_num [trial,h₁,hw]
  ring

/-- A uniform squared bound from a polynomial with positive coefficients in n−6. -/
theorem correction_sq (hn : 6 ≤ n) (w : JohnsonVertex n 3) :
    ‖corrected w - ket w‖^2 ≤ 2/(n:ℝ) := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  have h := mass_pos n
  rw [correction_exact hn,div_le_div_iff₀ (by positivity) hp]
  let x : ℝ := n - 6
  have hx : 0 ≤ x := sub_nonneg.mpr (by exact_mod_cast hn)
  have he : 0 ≤ 5*x^4+65*x^3+308*x^2+1332*x+4752 := by positivity
  unfold mass
  dsimp only [x] at he
  linarith only [he]

/-- The corrected state approaches the target with a dimension independent constant. -/
theorem correction (hn : 6 ≤ n) (w : JohnsonVertex n 3) :
    ‖corrected w - ket w‖ ≤ 2 * ρ n := by
  have hp := rho_pos (m:=n) (by omega)
  have he : ‖corrected w - ket w‖^2 ≤ 2*(ρ n)^2 := by
    rw [rho_sq,← mul_div_assoc,mul_one]
    exact correction_sq hn w
  nlinarith only [he,hp,sq_nonneg (ρ n)]

/-- A uniform norm bound, with no normalization assumption on the trial state. -/
theorem corrected_bound (hn : 6 ≤ n) (w : JohnsonVertex n 3) :
    ‖corrected w‖ ≤ 3 := by
  have hb := norm_le_norm_sub_add (corrected w) (ket w)
  rw [ket_norm] at hb
  linarith only [hb,correction hn w,rho_le (m:=n) (by omega)]

end Qatlib.Papers.JohnsonWalk16.MainResults.Physical
