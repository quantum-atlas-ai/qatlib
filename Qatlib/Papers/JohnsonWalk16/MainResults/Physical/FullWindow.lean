/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.JohnsonWalk16.MainResults.Physical.PhysicalPair
public import Qatlib.Papers.JohnsonWalk16.MainResults.Physical.EnergyWindow
public import Qatlib.Papers.JohnsonWalk16.MainResults.Physical.FigureRoots
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Certified asymptotic and finite gaps of the physical search

We study the continuous-time search of [Wong2016].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.JohnsonWalk16.MainResults.Physical

open Qatlib.Papers.JohnsonWalk16.GraphSearch
open Qatlib.Foundations.WalkReduction
open Matrix Filter Set Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder


namespace Spectrum

open CubicSpectrum
variable {n : ℕ} {v w : JohnsonVertex n 3} {γ x y a b : ℝ} {ψ φ : Vec n 3}

/-- The rate of equation (7) has the required separation from the
unmarked nonuniform modes already for n at least six. -/
theorem critical_admissible (hn : 6 ≤ n) : admissible n (gammaC n) := by
  have hp : (6:ℝ) ≤ n := by exact_mod_cast hn
  have hpos : (0:ℝ) < n := by linarith
  refine ⟨by unfold gammaC; positivity,?_⟩
  unfold gammaC
  field_simp
  nlinarith [sq_nonneg (n:ℝ)]

/-- A bound on both absolute energies and their difference on the full
graph, with multiplicities and the rest of the spectrum controlled. -/
theorem physical_gap (hn : 400 ≤ n) (w : JohnsonVertex n 3) :
    ∃ a b, lowest w (gammaC n) a b ∧ located n a b := by
  obtain ⟨a,b,h,he⟩ := restriction (by exact_mod_cast hn : (400:ℝ) ≤ n)
  have h₀ : 6 ≤ n := by omega
  exact ⟨a,b,promote h₀ w (critical_admissible h₀) h,he⟩

/-- The literal reading of the absolute energies fails for the
untruncated graph too. -/
theorem shift_needed {m : ℝ} (hm : 400 ≤ m) (h : located m a b) :
    1/(4*m) < |a - (-1 - Basis.splitting m)| ∧
    1/(4*m) < |b - (-1 + Basis.splitting m)| := by
  have hp : 0 < m := by linarith
  have ht : 1 ≤ Real.sqrt m := Real.one_le_sqrt.mpr (by linarith)
  have he : 80/(m^2*Real.sqrt m) ≤ 80/m^2 :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (le_mul_of_one_le_right (sq_nonneg _) ht)
  have hc : 80/m^2 + 13/(4*m^2) < 1/(4*m) := by field_simp;linarith
  have h₁ := (abs_lt.mp h.1).2
  have h₂ := (abs_lt.mp h.2.1).2
  unfold midpoint at h₁ h₂
  have hs : 1/(2*m) = 2*(1/(4*m)) := by ring
  constructor <;> refine lt_of_lt_of_le ?_ (neg_le_abs _) <;>
    linarith only [h₁,h₂,he,hc,hs]

/-- The numerical rate in Fig. 5 obeys the same spectral cutoff. -/
theorem figure_rate : admissible 100 (691/200000) := by norm_num [admissible]

/-- The energy gap in Fig. 5 is strictly smaller than the finite
prediction, even when all 161700 vertices are included. -/
theorem finite_gap (w : JohnsonVertex 100 3) :
    ∃ a b, lowest w (691/200000) a b ∧
      4952082/10^9 < b-a ∧ b-a < 4952084/10^9 ∧ b-a < 2/Real.sqrt 161700 := by
  obtain ⟨a,b,h,he⟩ := figure_gap
  exact ⟨a,b,promote (by decide) w figure_rate h,he⟩

end Spectrum

end Qatlib.Papers.JohnsonWalk16.MainResults.Physical
