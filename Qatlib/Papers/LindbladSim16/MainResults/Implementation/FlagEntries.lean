/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Implementation.FlagSize
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# An active label budget measured against the largest matrix entry

Cleve and Wang, Efficient Quantum Algorithms for Simulating Lindblad Evolution,
arXiv:1612.09512v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.LindbladSim16.MainResults.Implementation

open Qatlib.Papers.LindbladSim16.MainResults
open Matrix
open Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder
open Qatlib.Papers.LindbladSim16.MainResults.Euler
open Qatlib.Papers.LindbladSim16.MainResults.SparseLists
variable {D d m q : ℕ} {A B : Operator D} {u t ε : ℝ}
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.ChannelTheory.Stinespring
open Qatlib.Concepts.SchattenDiamond.DiamondNorm
open Qatlib.Concepts.RawChannelWord.CptpWordBound
open Qatlib.Papers.LindbladSim16.MainResults.Decomposition
open Qatlib.Papers.RepeatedLind23.MainResults.Signal (Terms)
open Qatlib.Concepts.BlockEncoding.EncodingCore
variable {γ B₀ : ℝ}


namespace Padding

/-- The number of nonzero coefficients, excluding all address padding. -/
def active (L : Terms D q) := (Finset.univ.filter fun i => L.coeff i ≠ 0).card

/-- For a nonnegative common weight the coefficient mass counts precisely the active labels. -/
theorem mass {L : Terms D q} (h : Encodes A γ L) (hg : 0 ≤ γ) :
    coefficientMass L.coeff = active L * γ := by
  have he (i : Fin q) : ‖L.coeff i‖ = if L.coeff i ≠ 0 then γ else 0 := by
    by_cases hi : L.coeff i = 0
    · simp [hi]
    · rw [ite_eq_left hi,(h.2.2 i).resolve_left hi,Complex.norm_of_nonneg hg]
  simp only [coefficientMass,he,←Finset.sum_filter,Finset.sum_const,active,nsmul_eq_mul]

/-- The entry bound is attained even when the active block is zero. -/
theorem maximum (hD : 0 < D) (A : Operator D) :
    ∃ i j, 1 ≤ ‖pad A i j‖ ∧ ∀ x y, ‖pad A x y‖ ≤ ‖pad A i j‖ := by
  let k : Fin D := ⟨0,hD⟩
  let a := address 1 k
  have hn : (Finset.univ : Finset (Fin (2*D) × Fin (2*D))).Nonempty :=
    ⟨(a,a),Finset.mem_univ _⟩
  obtain ⟨⟨i,j⟩,_,h⟩ := Finset.exists_max_image _ (fun x => ‖pad A x.1 x.2‖) hn
  refine ⟨i,j,?_,fun x y => h (x,y) (Finset.mem_univ _)⟩
  simpa only [a,dummy_entry,ite_true,norm_one] using h (a,a) (Finset.mem_univ _)

/-- One common coefficient, with entrywise price witnessed inside the matrix. -/
def Listed (d : ℕ) (γ : ℝ) (A : Operator D) (L : Terms D q) :=
  Encodes A γ L ∧ ∃ i j, (∀ x y, ‖A x y‖ ≤ ‖A i j‖) ∧
    coefficientMass L.coeff ≤ 3*d^2*‖A i j‖ ∧ (active L:ℝ) ≤ 3*d^2*‖A i j‖/γ

/-- Exact one-sparse expansion of a padded row, keeping all unused labels free of mass. -/
theorem listed (hD : 0 < D) (hs : Sparse d (pad A)) (hg : 0 < γ) (hu : γ ≤ 1)
    (hb : ‖pad A‖ ≤ B₀) :
    ∃ L : Terms (2*D) (count d γ B₀), Listed d γ (pad A) L ∧
      coefficientMass L.coeff ≤ 3*d^2*‖pad A‖ := by
  obtain ⟨i,j,hl,hh⟩ := maximum hD A
  have h := entry (pad A) i j
  obtain ⟨L,ha,hm⟩ := bounded_row hs hg (hu.trans hl) hh (h.trans hb)
  refine ⟨L,⟨ha,i,j,hh,hm,(le_div_iff₀ hg).mpr ?_⟩,hm.trans
    (mul_le_mul_of_nonneg_left h (by positivity))⟩
  rwa [← mass ha hg.le]

end Padding

end Qatlib.Papers.LindbladSim16.MainResults.Implementation
