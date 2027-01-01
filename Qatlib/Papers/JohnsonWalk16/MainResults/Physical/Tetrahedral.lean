/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.JohnsonWalk16.MainResults.Physical.Tridiagonal
public import Qatlib.Papers.JohnsonWalk16.MainResults.Physical.Dynamics
public import Qatlib.Foundations.Search.Walks.WalkReduction.FourDefs
public import Qatlib.Papers.JohnsonWalk16.MainResults.Physical.Sizes
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Equation (6) on the physical tetrahedral graph

We study the continuous-time search of [Wong2016].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.JohnsonWalk16.MainResults.Physical

open Qatlib.Papers.JohnsonWalk16.GraphSearch
open Qatlib.Foundations.WalkReduction
open Matrix Filter Set Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder


namespace Layers

variable {n : ℕ} {v w : JohnsonVertex n 3} {t γ E β δ ε a b : ℝ}

/-- The three couplings obtained from the actual distance partition. -/
theorem three (hn : 6 ≤ n) (w : JohnsonVertex n 3) :
    coeff w 0 1 = Real.sqrt (3*((n:ℝ)-3)) ∧
    coeff w 1 2 = 2*Real.sqrt (2*((n:ℝ)-4)) ∧
    coeff w 2 3 = 3*Real.sqrt ((n:ℝ)-5) := by
  have h₁ := coupling hn w 0 1 (by decide)
  have h₂ := coupling hn w 1 2 (by decide)
  have h₃ := coupling hn w 2 3 (by decide)
  norm_num at h₁ h₂ h₃
  rw [h₁,h₂,h₃]
  rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 3),Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2),
    show (n:ℝ)-3-1 = n-4 by ring,show (n:ℝ)-3-2 = n-5 by ring]
  exact ⟨rfl,rfl,rfl⟩

/-- The real entry at every pair of layers matches the displayed
tridiagonal adjacency, with the corrected normalization. -/
theorem four_entries (hn : 6 ≤ n) (w : JohnsonVertex n 3) (i j : Fin 4) :
    coeff w i j = FourDefs.adjacency n i j := by
  obtain ⟨h₁,h₂,h₃⟩ := three hn w
  have a := (symmetric hn w 1 0).trans h₁
  have b := (symmetric hn w 2 1).trans h₂
  have c := (symmetric hn w 3 2).trans h₃
  fin_cases i <;> fin_cases j <;>
    first
    | exact h₁
    | exact h₂
    | exact h₃
    | exact a
    | exact b
    | exact c
    | exact far w _ _ (by decide)
    | rw [diagonal hn w]; norm_num [FourDefs.adjacency]

/-- Complexification of the real four-dimensional matrix uses the same entries. -/
theorem four (hn : 6 ≤ n) (w : JohnsonVertex n 3) :
    reduced w = (FourDefs.adjacency n).map Complex.ofReal := by
  ext i j
  change (coeff w i j:ℂ) = (FourDefs.adjacency n i j:ℂ)
  rw [four_entries hn]

/-- The compressed marked projector is the original oracle. -/
theorem oracle_four : mark (0:Fin 4) = FourDefs.oracle.map Complex.ofReal := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [mark,FourDefs.oracle,Matrix.diagonal_apply]

/-- The Hamiltonian used for the real changed-basis results is exactly
the one required for full physical propagation. -/
theorem exact_matrix (hn : 6 ≤ n) (w : JohnsonVertex n 3) (γ : ℝ) :
    generator w γ = (FourDefs.hamiltonian γ n).map Complex.ofReal := by
  rw [generator,four hn,oracle_four]
  ext i j
  simp [FourDefs.hamiltonian,Matrix.smul_apply]

/-- Arbitrary-time success can be read off the first coordinate of (6). -/
theorem exact_hit (hn : 6 ≤ n) (w : JohnsonVertex n 3) (γ t : ℝ) :
    hit w γ t = ‖walk ((FourDefs.hamiltonian γ n).map Complex.ofReal) t (input w) 0‖^2 := by
  rw [measured hn,exact_matrix hn]

/-- In particular, the normalized coefficients in (5) are the four exact
layer multiplicities, including their unity contribution at the mark. -/
theorem four_input (hn : 6 ≤ n) (w : JohnsonVertex n 3) :
    input w = WithLp.toLp 2
      (fun i : Fin 4 => (Real.sqrt (![1,3*((n:ℝ)-3),3*(n-3)*(n-4)/2,
        (n-3)*(n-4)*(n-5)/6] i):ℂ) * (ρ (n.choose 3):ℂ)) := by
  obtain ⟨h₀,h₁,h₂,h₃⟩ := counts hn w
  have he : size w = (![1,3*((n:ℝ)-3),3*(n-3)*(n-4)/2,
      (n-3)*(n-4)*(n-5)/6] : Fin 4 → ℝ) := by
    funext i
    fin_cases i <;> norm_num [size,h₀,h₁] <;> linarith
  rw [input,he]
  rfl

end Layers

end Qatlib.Papers.JohnsonWalk16.MainResults.Physical
