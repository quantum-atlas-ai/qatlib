/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SwitchAdiab12.MainResults.ContourFormula
public import Qatlib.Papers.SwitchAdiab12.MainResults.Hierarchy

@[expose] public section

/-!
# Nenciu's recursion in contour form

Equations (II.3)–(II.5) of [ElgartHagedorn2012SwitchAdiab] follow for
the coefficients constructed from the Hamiltonian. The commutation of
the lower convolution with the spectral projection identifies the two
equivalent forms of the diagonal term.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.SwitchAdiab12.MainResults.Spectral.Branch

open Hierarchy

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  (A : Branch E)

/-- The first correction is the positively oriented contour integral of
the resolvent sandwich of [P,Ṗ] with the source factor 1/(2π). -/
theorem contour_first (s : ℝ) :
    A.B 1 s = (2 * (Real.pi : ℂ))⁻¹ •
      (∮ z in C((A.energy s : ℂ), A.gap / 2),
        sourceResolvent (A.H s) z * (A.P s * deriv A.P s - deriv A.P s * A.P s) *
          sourceResolvent (A.H s) z) :=
  (A.first s).trans ((A.isolated s).contour_commutator (deriv A.P s)).symm

/-- The contour recursion of (II.3) holds at every positive order.
S is the positive-index convolution of (II.4). -/
theorem contour_recursion (s : ℝ) (n : ℕ) :
    let S := interiorSum (fun j => A.B j s) n
    A.B (n + 1) s = (2 * (Real.pi : ℂ))⁻¹ •
      (∮ z in C((A.energy s : ℂ), A.gap / 2),
        sourceResolvent (A.H s) z * (A.P s * deriv (A.B n) s - deriv (A.B n) s * A.P s) *
          sourceResolvent (A.H s) z) + S - (A.P s * S * A.P s + A.P s * S * A.P s) := by
  let S := interiorSum (fun j => A.B j s) n
  have hS : S * A.P s = A.P s * S := by
    have hh := commutes (fun j => A.B j s) n (fun k _ => A.projection_equation k s)
    simpa only [B_zero] using hh
  have hp : A.P s * A.P s = A.P s := (A.isolated s).idempotent
  have hdiag : A.P s * S * A.P s = A.P s * S := by
    rw [mul_assoc, hS, ← mul_assoc, hp]
  have he := (A.isolated s).contour_commutator (deriv (A.B n) s)
  dsimp only
  rw [A.B_succ, correction]
  unfold P R
  rw [he, sub_mul, one_mul, add_mul, mul_smul_comm, smul_mul_assoc, mul_smul_comm, smul_mul_assoc,
    smul_sub]
  unfold S P at hdiag
  rw [hdiag]
  abel

end Qatlib.Papers.SwitchAdiab12.MainResults.Spectral.Branch
