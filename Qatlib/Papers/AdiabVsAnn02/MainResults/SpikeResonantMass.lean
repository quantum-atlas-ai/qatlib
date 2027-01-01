/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.SpikeBinomial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A finite lower bound on the resonant binomial layer

The central layer mass times the square root of the number of
blocks is nondecreasing. An exact ratio between consecutive block
counts gives a polynomial inequality with positive coefficients.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.QuantumSpike

open Coherent Real
variable {m : ℕ}

private def top (x : ℝ) := 9*(4*x+1)*(4*x+2)*(4*x+3)
private def bottom (x : ℝ) := 64*(x+1)*(3*x+1)*(3*x+2)

private theorem ratio (m : ℕ) :
    bottom m * mass (4*(m+1)) (1/4) (m+1) = top m * mass (4*m) (1/4) m := by
  have e (j : ℕ) :
      (3*(m:ℝ)+j+1)*mass (4*m+j+1) (1/4) m =
      (4*(m:ℝ)+j+1)*(3/4)*mass (4*m+j) (1/4) m := by
    have h := vacant (by omega : m ≤ 4*m+j) (1/4)
    push_cast at h
    linarith only [h]
  have h : mass (4*(m+1)) (1/4) (m+1) = mass (4*m+3) (1/4) m := by
    have hh := occupied (4*m+3) m (1/4)
    rw [show 4*m+3+1=4*(m+1) by omega] at hh
    push_cast at hh
    apply mul_right_cancel₀ (by positivity : (m:ℝ)+1 ≠ 0)
    linarith only [hh]
  have a := e 0
  have b := e 1
  have c := e 2
  simp only [Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat,Nat.add_zero] at a b c
  rw [h]
  unfold top bottom
  have h₁ := congrArg (fun z => 12*(4*(m:ℝ)+2)*(4*(m:ℝ)+3)*z) a
  have h₂ := congrArg (fun z => 16*(3*(m:ℝ)+1)*(4*(m:ℝ)+3)*z) b
  have h₃ := congrArg (fun z => 64*(3*(m:ℝ)+1)*(3*(m:ℝ)+2)*z) c
  linarith only [h₁,h₂,h₃]

private theorem step (m : ℕ) :
    (m:ℝ)*mass (4*m) (1/4) m^2 ≤
      ((m:ℝ)+1)*mass (4*(m+1)) (1/4) (m+1)^2 := by
  have h : (m:ℝ)*bottom m^2 ≤ ((m:ℝ)+1)*top m^2 := by
    rw [← sub_nonneg,show ((m:ℝ)+1)*top m^2-(m:ℝ)*bottom m^2 =
      2916+29300*m+112672*(m:ℝ)^2+206096*(m:ℝ)^3+
        179712*(m:ℝ)^4+59904*(m:ℝ)^5 by unfold bottom top; ring]
    positivity
  have hp : 0 < bottom m := by unfold bottom; positivity
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hp)
  calc
    _ = ((m:ℝ)*bottom m^2)*mass (4*m) (1/4) m^2 := by ring
    _ ≤ (((m:ℝ)+1)*top m^2)*mass (4*m) (1/4) m^2 :=
      mul_le_mul_of_nonneg_right h (sq_nonneg _)
    _ = ((m:ℝ)+1)*(top m * mass (4*m) (1/4) m)^2 := by ring
    _ = _ := by rw [← ratio]; ring

/-- At the resonant bias the mass of layer m in 4m trials is at
least one quarter divided by the square root of m. The proof
uses only an exact finite recurrence. -/
theorem resonant_mass (hm : 0 < m) :
    1/4 ≤ √(m:ℝ)*mass (4*m) (1/4) m := by
  have h : 1/16 ≤ (m:ℝ)*mass (4*m) (1/4) m^2 := by
    induction m,hm using Nat.le_induction with
    | base => norm_num [mass]
    | succ k _ ih => simpa using ih.trans (step k)
  have hx := mass_pos (show (1/4:ℝ) ∈ Set.Ioo (0:ℝ) 1 by constructor <;> norm_num)
    (show m ≤ 4*m by omega)
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,sq_sqrt (by positivity)]
  exact le_trans (by norm_num) h

end Qatlib.Papers.AdiabVsAnn02.MainResults.QuantumSpike
