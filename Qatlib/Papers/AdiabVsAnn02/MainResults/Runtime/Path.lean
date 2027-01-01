/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Runtime.Box
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The exact unscaled linear interpolation in the full Hilbert space
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Runtime

open Real

open Annealing Coherent Tunneling Matrix Finset Triple Detuning Filter
open LinearEvolution WeightSector
open Qatlib.Papers.SwitchAdiab12.MainResults Spectral
open scoped Matrix.Norms.L2Operator Topology

variable {n q k : ℕ} {s t u v T ε θ φ : ℝ}

/-- The spectrum of the complex Hamiltonian has the same bounds as
the real matrix on bit strings. -/
theorem spectrum_box (hq : 3 ≤ q) (hn : 4 ≤ n) (hs : s ∈ Set.Icc (0:ℝ) 1)
    (hu : u ∈ spectrum ℝ (Hamiltonian q n s)) :
    u ∈ Set.Icc (0:ℝ) (sizeBound q n) := by
  have h := symmetric q n s
  rw [Hamiltonian,lift_spectrum,h.spectrum_real_eq_range_eigenvalues] at hu
  obtain ⟨j,rfl⟩ := hu
  exact eigen_box hq hn hs (Detuning.nonzero (eigenvector_norm h j)) (h.mulVec_eigenvectorBasis j)

/-- Norm bound for the original operator, including all spin sectors. -/
theorem operator_bound (hq : 3 ≤ q) (hn : 4 ≤ n) (hs : s ∈ Set.Icc (0:ℝ) 1) :
    ‖Hamiltonian q n s‖ ≤ sizeBound q n := by
  rw [← cfc_id ℝ (Hamiltonian q n s) (lift_self (symmetric q n s))]
  apply norm_cfc_le (by unfold sizeBound;positivity)
  intro u hu
  have he := spectrum_box hq hn hs hu
  simpa only [id_eq,Real.norm_eq_abs,abs_of_nonneg he.1] using he.2

/-- Actual derivative of the physical Hamiltonian with respect to s. -/
def speed (q n : ℕ) := Hamiltonian q n 1-Hamiltonian q n 0

/-- One polynomial bounds the norm of the constant derivative. -/
theorem speed_bound (hq : 3 ≤ q) (hn : 4 ≤ n) :
    ‖speed q n‖ ≤ 2*sizeBound q n := by
  rw [speed,two_mul]
  exact (norm_sub_le _ _).trans (add_le_add
    (operator_bound hq hn (Set.right_mem_Icc.mpr zero_le_one))
    (operator_bound hq hn (Set.left_mem_Icc.mpr zero_le_one)))

/-- Recombining the actual endpoints gives exactly the physical path. -/
theorem affine (q n : ℕ) (s : ℝ) :
    Hamiltonian q n 0+s • speed q n = Hamiltonian q n s := by
  have he : matrix q n s = matrix q n 0+s • (matrix q n 1-matrix q n 0) := by
    ext z w
    simp only [matrix,full,Matrix.add_apply,Matrix.smul_apply,Matrix.sub_apply,smul_eq_mul]
    ring
  have hh := congrArg lift he
  rw [lift_add,lift_scale,lift_sub] at hh
  exact hh.symm

/-- The execution uses the minimum full-space gap itself as isolation
constant. Its positivity is discharged for all sufficiently large n below. -/
def path (hn : 4 ≤ n) (hg : 0 < allGap q n) : Data (Whole n) where
  A := Hamiltonian q n 0
  B := speed q n
  g := allGap q n
  self := fun s => by rw [affine];exact lift_self (symmetric q n s)
  isolated := by
    intro s hs
    rw [affine]
    exact isolate (symmetric q n s) (card_cube (by omega)) hg (all_le q n hs)

/-- Identification of the affine execution data. -/
theorem path_eq (hn : 4 ≤ n) (hg : 0 < allGap q n) (s : ℝ) :
    (path hn hg).H s = Hamiltonian q n s := affine q n s

end Qatlib.Papers.AdiabVsAnn02.MainResults.Runtime
