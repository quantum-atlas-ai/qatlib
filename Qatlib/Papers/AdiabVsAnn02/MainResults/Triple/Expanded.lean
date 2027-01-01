/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Triple.Line
public import Qatlib.Papers.AdiabVsAnn02.MainResults.StrongField.Sector
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# From full-space ground eigenvectors to the symmetric sector
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Triple

open Real Coherent Tunneling Matrix Finset
variable {n q : ℕ} {s u v : ℝ}

open LinearEvolution WeightSector Annealing
open Qatlib.Papers.SwitchAdiab12.MainResults Spectral
open BushGap (ket ket_unit)
open scoped Matrix.Norms.L2Operator

/-- Hilbert space on all n-bit strings. -/
abbrev Whole (n : ℕ) := EuclideanSpace ℂ (Bits n)

/-- The original unscaled, linearly interpolated matrix of Eq. (20). -/
def matrix (q n : ℕ) := full n (cost13 q n) (Nat.choose (n-1) 2)

/-- Complex physical generator without the factor of −i. -/
def Hamiltonian (q n : ℕ) (s : ℝ) := lift (matrix q n s)

/-- The real full-space matrix is symmetric at every parameter. -/
theorem symmetric (q n : ℕ) (s : ℝ) : (matrix q n s).IsHermitian :=
  hermitian _ _ _ _

/-- The energy of a symmetric eigenstate is in the spectrum of the
original full matrix. -/
theorem in_spectrum {x : Fin (n+1) → ℝ} (hx : ∑ i, (x i)^2 = 1) {μ : ℝ}
    (he : symH q n s *ᵥ x = μ • x) : μ ∈ spectrum ℝ (Hamiltonian q n s) := by
  let y := basis n *ᵥ x
  have hy : y ≠ 0 := by
    intro h
    have h₁ : y ⬝ᵥ y = 1 := (StrongField.basis_dot x x).trans
      (by simpa only [dotProduct,sq] using hx)
    rw [h,zero_dotProduct] at h₁
    exact zero_ne_one h₁
  have h₂ : matrix q n s *ᵥ y = μ • y := by
    rw [matrix,show y = basis n *ᵥ x from rfl,mulVec_mulVec,cubic,← mulVec_mulVec,he,
      mulVec_smul]
  rw [Hamiltonian,lift_spectrum,spectrum.mem_iff]
  intro hu
  apply hy
  apply mulVec_injective_iff_isUnit.mpr hu
  rw [mulVec_zero,sub_mulVec,h₂,Matrix.algebraMap_eq_diagonal]
  funext i
  simp [Pi.algebraMap_def]

/-- The full ground energy is no larger than any normalized sector
eigenvalue. Equality of spectral gaps across sectors is unnecessary. -/
theorem ground_le_sector {x : Fin (n+1) → ℝ} (hx : ∑ i, (x i)^2 = 1) {μ : ℝ}
    (he : symH q n s *ᵥ x = μ • x) : groundEnergy (Hamiltonian q n s) ≤ μ :=
  (ground_isLeast (lift_self (symmetric q n s))).2 (in_spectrum hx he)

/-- The embed operator intertwines both unscaled complex generators. -/
theorem intertwine (q n : ℕ) (s : ℝ) :
    (Hamiltonian q n s).comp (embed n) = (embed n).comp (generator q n s) := by
  ext x : 1
  exact action (cost13 q n) (Nat.choose (n-1) 2) s x

/-- The adjoint intertwines the reverse action on arbitrary states. -/
theorem compress_action (q n : ℕ) (s : ℝ) (x : Whole n) :
    generator q n s ((embed n).adjoint x) = (embed n).adjoint (Hamiltonian q n s x) := by
  have h := congrArg ContinuousLinearMap.adjoint (intertwine q n s)
  have h₁ : (Hamiltonian q n s).adjoint = Hamiltonian q n s := lift_self (symmetric _ _ _)
  have h₂ : (generator q n s).adjoint = generator q n s := lift_self (symH_isHermitian _ _ _)
  rw [ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.adjoint_comp,h₁,h₂] at h
  exact DFunLike.congr_fun h.symm x

end Qatlib.Papers.AdiabVsAnn02.MainResults.Triple
