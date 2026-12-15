/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Foundations.Operator.Spectrum.SpectralForms.HilbertBounds.OperatorNorm

@[expose] public section

/-!
# The half Hilbert block in the ordered-search adversary

[ChildsLee2008], Section 5.1, displays `Z_m` as a Hankel matrix. Row `i`, starting
at zero, has `m - i` nonzero entries. Scaling the matrix by the reciprocal of π
gives a contraction on complex Euclidean space.
-/

noncomputable section

open scoped Matrix.Norms.L2Operator
open Qatlib.Foundations.SpectralForms.HilbertBounds

namespace Qatlib.Papers.AdversarySrch07.AdversarySdp

/-- The source Hankel matrix `Z_m` has `m - i` reciprocal entries in row `i`. -/
def halfHilbert (m : ℕ) : Matrix (Fin m) (Fin m) ℂ := fun i j =>
  if j.val < m - i.val then 1 / ((i.val : ℂ) + j.val + 1) else 0

/-- The row lengths in the displayed Hankel matrix select exactly the first `m` anti-diagonals. -/
theorem half_hilbert_eq_truncation (m : ℕ) : halfHilbert m = truncatedHilbert m := by
  ext i j
  by_cases h : i.val + j.val < m
  · have hrow : j.val < m - i.val := by omega
    simp [halfHilbert, truncatedHilbert, h, hrow, hilbEntry]
  · have hrow : ¬ j.val < m - i.val := by omega
    simp [halfHilbert, truncatedHilbert, h, hrow]

/-- The half Hilbert matrix in Section 5.1 has complex Euclidean operator norm at most π. -/
theorem half_hilbert_norm_le_pi (m : ℕ) : ‖halfHilbert m‖ ≤ Real.pi := by
  rw [half_hilbert_eq_truncation]
  exact truncated_norm_le_pi m

/-- The normalized block `(1/π) Z_m` in the source adversary is a contraction. -/
theorem normalized_half_hilbert_le_one (m : ℕ) : ‖Real.pi⁻¹ • halfHilbert m‖ ≤ 1 := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr Real.pi_pos)]
  calc
    _ ≤ Real.pi⁻¹ * Real.pi :=
      mul_le_mul_of_nonneg_left (half_hilbert_norm_le_pi m) (inv_nonneg.mpr Real.pi_pos.le)
    _ = 1 := inv_mul_cancel₀ Real.pi_ne_zero

end Qatlib.Papers.AdversarySrch07.AdversarySdp
