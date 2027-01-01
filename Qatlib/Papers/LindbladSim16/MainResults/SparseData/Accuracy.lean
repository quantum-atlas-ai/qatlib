/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.SparseData.Error
public import Qatlib.Papers.LindbladSim16.MainResults.Rejection.Run

@[expose] public section

/-!
# Common schedule and total diamond error for the finite-value simulation
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.SparseData

open Matrix hiding gram
open scoped Matrix.Norms.L2Operator Kronecker
open Qatlib.Foundations.PureStateMath
open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.SparseLists (Slots)
open Qatlib.Papers.LindbladSim16.MainResults.SlotTerms (count overhead)
open Qatlib.Papers.LindbladSim16.MainResults.Euler (Spec)
open Qatlib.Papers.LindbladSim16.MainResults.Decomposition (Lists)
open Qatlib.Concepts.SchattenDiamond.DiamondNorm

variable {D d n m b a l : ℕ} {S t ε τ : ℝ}

open Qatlib.Papers.LindbladSim16.MainResults.Decomposition (Rows)

/-- A dummy zero input serves only to compute known weights and
the register schedule. It requires no query to the actual input. -/
def blank (D m d : ℕ) (hS : 0 < S) : Instance D m d S where
  spec := ⟨0,by simp [Matrix.IsHermitian],fun _ => 0⟩
  bound := by simpa [Spec.size] using hS.le
  energy := SparseLists.slots (by simp [SparseLists.Sparse])
  jumps _ := SparseLists.slots (by simp [SparseLists.Sparse])

variable (v : Fin D ≃ Reg n) (l : ℕ) (hS : 0 < S) (ω : Instance D m d S)

theorem scale_eq :
    (lists v l hS ω).scale = (lists v l hS (blank D m d hS)).scale := rfl

theorem coefficients (t : ℝ) :
    ((lists v l hS ω).rows t).coeff = ((lists v l hS (blank D m d hS)).rows t).coeff := by
  funext j x
  cases j <;> rcases x with _|_|⟨_,_,_⟩ <;> rfl

theorem root_eq (t : ℝ) :
    ((lists v l hS ω).rows t).root = ((lists v l hS (blank D m d hS)).rows t).root := by
  simp only [Rows.root,Rows.weight,Rows.mass,coefficients v l hS ω t]

/-- The finite-valued simulation spends half its error on
digit truncation and half on the compressed sampler. -/
def simulation (v : Fin D ≃ Reg n) (hS : 0 < S) (t ε : ℝ) (ω : Instance D m d S) :=
  Rejection.simulation (lists v (precision n m (t*S) ε) hS ω) t (ε/2)

theorem accuracy (ht : 0 ≤ t) (he : 0 < ε) :
    finiteDiamondNorm (simulation v hS t ε ω - ω.spec.flow t ht) ≤ ENNReal.ofReal ε := by
  have hs := Rejection.simulation_bound (lists v (precision n m (t*S) ε) hS ω)
    ht (half_pos he)
  have hu := Circuit.diamond_triangle _ _ _ (half_pos he).le (half_pos he).le hs
    (perturbation v hS ω ht he)
  rw [add_halves] at hu
  exact hu

end Qatlib.Papers.LindbladSim16.MainResults.SparseData
