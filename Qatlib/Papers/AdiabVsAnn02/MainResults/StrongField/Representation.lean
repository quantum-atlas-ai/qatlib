/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.StrongField.Physical
public import Qatlib.Papers.AdiabVsAnn02.MainResults.StrongField.Branches
public import Qatlib.Papers.AdiabVsAnn02.MainResults.StrongField.Diagonal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The excitation energy is the exact physical Hamiltonian quadratic form

The equality is valid without a large-size approximation and for every
vector, including arbitrary superpositions across the two chains.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.StrongField

open Real Matrix Finset BushGap Tunneling Coherent

variable {n : ℕ} {d s : ℝ}

namespace Frame
variable (F : Frame d s)

/-- Hamiltonian expression after the leaf change alone. -/
theorem partial_turn {v : Site n → ℝ} {u w : ℕ → ℝ}
    (h₀ : branch v 0 = F.leafVec n u) (h₁ : branch v 1 = F.leafVec n w) :
    mean v (bushHLam n d s) =
      (∑ j ∈ range (n+1), F.rawDiag n j (u j) (w j)) +
      ∑ j ∈ range n, F.rawPair n j (u j) (w j) (u (j+1)) (w (j+1)) := by
  have hp : ∑ j ∈ range n, F.rawPair n j (u j) (w j) (u (j+1)) (w (j+1)) =
      s*F.r*(∑ j ∈ range n, edge n j*u j*u (j+1)) -
      (1-s)*F.P*(∑ j ∈ range n, edge n j*(u j*u (j+1)+w j*w (j+1))) := by
    rw [mul_sum,mul_sum,← sum_sub_distrib]
    exact sum_congr rfl fun j _ => by unfold rawPair; ring
  rw [bushHLam,mean_add,mean_smul,mean_smul,F.branches_driver h₀ h₁,
    F.branches_cost h₀ h₁,hp]
  simp only [rawDiag,sum_add_distrib,← mul_sum]
  ring

/-- Exact physical representation on the normalized weight sector
in Eq. (49), with the reference energy restored. -/
theorem representation (n : ℕ) (x y : ℕ → ℝ) :
    mean (F.physical n x y) (bushHLam n d s) =
      F.reference n*normSq n x y + F.energy n x y := by
  rw [F.partial_turn (F.physical_on n x y) (F.physical_off n x y)]
  simp only [F.raw_diag,F.raw_pair,energy,normSq,mass,sum_add_distrib,← mul_sum]
  ring

/-- Shifted form used simultaneously for the trial and the orthogonal
complement. -/
theorem shifted_physical (n : ℕ) (x y : ℕ → ℝ) :
    mean (F.physical n x y) (bushHLam n d s) =
      (F.reference n-F.L*F.u)*normSq n x y + F.shifted n x y := by
  rw [F.representation,shifted]
  ring

end Frame

end Qatlib.Papers.AdiabVsAnn02.MainResults.StrongField
