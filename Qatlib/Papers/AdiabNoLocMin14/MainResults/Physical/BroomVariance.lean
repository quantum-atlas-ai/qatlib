/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical.BroomWitness
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The handle controls the mass of the centered trial direction

Adiabatic optimization without local minima, after Jarret and Jordan,
arXiv:1405.7552v2.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical

open Matrix Filter Set Qatlib.Papers.AdiabNoLocMin14.MainResults
open Qatlib.Papers.UnstrRandom10.MainResults Qatlib.Papers.UnstrRandom10.MainResults.Physical
variable {k : ℕ} {r E s a : ℝ}

namespace Broom

open SimpleGraph

/-- The exact variance identity for a linear ramp on the k+1 handle sites. -/
theorem ramp (k : ℕ) (c : ℝ) :
    (∑ i : Fin (k+1), ((i.val:ℝ)-c)^2) =
      (k:ℝ)*(k+1)*(k+2)/12 + ((k:ℝ)+1)*(c-k/2)^2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc,Fin.val_last,ih]
    push_cast
    ring

/-- The shifted test vector has the right leaf amplitudes at every value of c. -/
def test (k : ℕ) (c : ℝ) : Sites k → ℝ := coordinate - c • base

/-- Subtracting any multiple of the ground state leaves at least the variance of the ramp. -/
theorem test_mass (k : ℕ) (c : ℝ) :
    (k:ℝ)*(k+1)*(k+2)/12 ≤ test k c ⬝ᵥ test k c := by
  rw [dotProduct,Fintype.sum_sum_type]
  refine le_add_of_le_of_nonneg ?_ (Finset.sum_nonneg fun i _ => mul_self_nonneg _)
  have he (i : Fin (k+1)) : test k c (.inl i) = (i.val:ℝ)-c := by
    simp [test,coordinate,base]
  simp only [he,← sq,ramp]
  exact le_add_of_nonneg_right (by positivity)

/-- The mass of the positive ground direction is strictly positive. -/
theorem base_mass (hk : 1 ≤ k) : 0 < (base : Sites k → ℝ) ⬝ᵥ base :=
  Finset.sum_pos (fun i _ => mul_pos (base_pos hk i) (base_pos hk i)) Finset.univ_nonempty

/-- Center the linear coordinate using the actual ground-state weights. -/
theorem center (hk : 1 ≤ k) : ∃ c, test k c ⬝ᵥ base = 0 := by
  refine ⟨((coordinate : Sites k → ℝ) ⬝ᵥ base)/((base : Sites k → ℝ) ⬝ᵥ base),?_⟩
  rw [test,sub_dotProduct,smul_dotProduct,smul_eq_mul,div_mul_cancel₀ _ (base_mass hk).ne',sub_self]

/-- Subtracting the ground direction does not change the residue, and the two
endpoints of the ramp differ by k. -/
theorem test_energy (hk : 1 ≤ k) (c : ℝ) :
    qform (hamiltonian (graph k) (field (k-1))) (test k c) -
      (k-1:ℝ)*(test k c ⬝ᵥ test k c) = k := by
  have he := base_eq hk
  unfold IsEigenstate at he
  have h : hamiltonian (graph k) (field (k-1)) *ᵥ test k c - (k-1:ℝ) • test k c =
      (Pi.single (rod (Fin.last k)) 1 - Pi.single (rod 0) 1 : Sites k → ℝ) := by
    rw [test,mulVec_sub,mulVec_smul,he,smul_sub,smul_comm c,
      sub_sub_sub_cancel_right,residue hk]
  rw [qform,← smul_eq_mul,← dotProduct_smul,← dotProduct_sub,h,dotProduct_sub,
    dotProduct_single,dotProduct_single]
  simp [test,rod,coordinate,base]

end Broom

end Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical
