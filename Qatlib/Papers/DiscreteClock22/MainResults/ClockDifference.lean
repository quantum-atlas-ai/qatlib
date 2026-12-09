/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.Module

@[expose] public section

/-!
# Symmetric clock differences on a cyclic register

The clock-controlled Hamiltonian of [DiscreteClock22], Eq. (41) applies
the system operator at the current clock index. With the symmetric generator
in Eq. (42), their commutator acts by the two cyclic forward differences of
adjacent system operators.
-/

set_option autoImplicit false

open Matrix

namespace Qatlib.Papers.DiscreteClock22.MainResults

/-- Apply the clock-dependent system matrix in the corresponding clock sector. -/
def clockControl {N : ℕ} {ι : Type*} [Fintype ι]
    (H : ZMod N → Matrix ι ι ℂ) (ψ : ZMod N → ι → ℂ) : ZMod N → ι → ℂ :=
  fun j => H j *ᵥ ψ j

/-- The symmetric finite-difference clock generator. The forward shift contributes
the input at `j-1`; the backward shift contributes the input at `j+1`. -/
noncomputable def clockDiff {N : ℕ} {ι : Type*} (δ : ℝ) (ψ : ZMod N → ι → ℂ) : ZMod N → ι → ℂ :=
  fun j => (- (Complex.I / (2 * (δ : ℂ)))) • (ψ (j - 1) - ψ (j + 1))

/-- The entrywise action of the commutator in [DiscreteClock22], Lemma 4, Eq. (45).
Both contributing matrix differences are oriented forwards around the same cyclic clock. -/
theorem clock_comm {N : ℕ} {ι : Type*} [Fintype ι]
    (H : ZMod N → Matrix ι ι ℂ) (δ : ℝ) (ψ : ZMod N → ι → ℂ) (j : ZMod N) :
    clockDiff δ (clockControl H ψ) j - clockControl H (clockDiff δ ψ) j =
      (Complex.I / (2 * (δ : ℂ))) •
        ((H j - H (j - 1)) *ᵥ ψ (j - 1) + (H (j + 1) - H j) *ᵥ ψ (j + 1)) := by
  simp only [clockDiff, clockControl, Matrix.mulVec_smul, Matrix.mulVec_sub, Matrix.sub_mulVec]
  module

end Qatlib.Papers.DiscreteClock22.MainResults
