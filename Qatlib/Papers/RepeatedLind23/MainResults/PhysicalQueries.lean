/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RepeatedLind23.MainResults.IterativeQubitization.Theorem3

@[expose] public section

/-!
# The physically normalized qubitization query budget

Equation (50) shares only the system Hamiltonian over the bath labels.
The scalar identity below separates per-pulse normalization from the
extra factor in the printed Eqs. (45) and (51).
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RepeatedLind23.MainResults.IterativeQubitization

open Matrix
open scoped Matrix.Norms.L2Operator


variable {m ν : ℕ}

/-- Eq. (50), with a nonnegative bath mass `ω`. Use the absolute value of
a signed frequency when deriving this mass from a unitary decomposition. -/
def physicalStepAlphaNorm (α₀ αI ω : ℝ) (m ν : ℕ) (t : ℝ) :=
  Real.sqrt (ν / t) * αI + (α₀ / m + ω)

/-- The legacy coefficient interface accepts the unshared bath mass after
multiplication by the label count. -/
theorem step_migration (hm : 0 < m) (α₀ αI ω t : ℝ) (ν : ℕ) :
    physicalStepAlphaNorm α₀ αI ω m ν t = stepAlphaNorm α₀ αI (m * ω) m ν t := by
  unfold physicalStepAlphaNorm stepAlphaNorm
  field_simp

/-- Maximum per-pulse expression of Eq. (48), multiplied by the number of
locations. Here `ε` is the argument of the scalar log factor. -/
def physicalQueryCount (hm : 0 < m) (α₀ αI ω : Fin m → ℝ) (ν : ℕ) (t ε : ℝ) :=
  (m : ℝ) * ν * (Finset.univ : Finset (Fin m)).sup' ⟨⟨0,hm⟩,Finset.mem_univ _⟩
    (fun i => physicalStepAlphaNorm (α₀ i) (αI i) (ω i) m ν t * (t / ν) + qsvtLogFactor ε)

theorem count_migration (hm : 0 < m) (α₀ αI ω : Fin m → ℝ) (ν : ℕ) (t ε : ℝ) :
    physicalQueryCount hm α₀ αI ω ν t ε =
      iterativeQubitizationCount hm α₀ αI (fun i => m * ω i) ν t ε := by
  simp only [physicalQueryCount,iterativeQubitizationCount,qubitizationStepQueries,
    step_migration hm]

/-- The actual expression printed in Eqs. (45) and (51). -/
def printedQueryBound (hm : 0 < m) (α₀ αI ω : Fin m → ℝ) (ν : ℕ) (t ε : ℝ) :=
  (Finset.univ : Finset (Fin m)).sup' ⟨⟨0,hm⟩,Finset.mem_univ _⟩
    (fun i => t * ν * (α₀ i + m * ω i) +
      αI i * m * (ν : ℝ) ^ (3/2 : ℝ) * Real.sqrt t + m * (ν : ℝ) * qsvtLogFactor ε)

/-- Exact assembly of the physical per-pulse expression at time `t/ν`. -/
theorem physical_assembly (hm : 0 < m) (α₀ αI ω : Fin m → ℝ)
    (hn : 0 < ν) {t : ℝ} (ht : 0 < t) (ε : ℝ) :
    physicalQueryCount hm α₀ αI ω ν t ε = theorem3QueryBound hm α₀ αI ω ν t ε := by
  rw [physicalQueryCount,theorem3QueryBound]
  refine (Finset.mul₀_sup' (by positivity : 0 ≤ m * (ν : ℝ)) _ _ _).trans ?_
  congr 1
  funext i
  have hr : Real.sqrt (ν / t) * t = Real.sqrt ((ν : ℝ) * t) := by
    rw [Real.sqrt_div (by positivity),Real.sqrt_mul (by positivity)]
    field_simp
    rw [Real.sq_sqrt ht.le]
  rw [physicalStepAlphaNorm,← hr]
  field_simp
  ring

/-- Multiplying the two nonnegative time terms by `ν ≥ 1` gives the printed
upper bound. The log term is unchanged. -/
theorem physical_le_printed (hm : 0 < m) {α₀ αI ω : Fin m → ℝ}
    (h₀ : ∀ i, 0 ≤ α₀ i) (hi : ∀ i, 0 ≤ αI i) (hw : ∀ i, 0 ≤ ω i)
    (hn : 0 < ν) {t : ℝ} (ht : 0 < t) (ε : ℝ) :
    physicalQueryCount hm α₀ αI ω ν t ε ≤ printedQueryBound hm α₀ αI ω ν t ε := by
  rw [physical_assembly hm _ _ _ hn ht ε,theorem3QueryBound,printedQueryBound]
  apply Finset.sup'_le
  intro i h
  refine le_trans ?_ (Finset.le_sup' _ h)
  have hn' : 1 ≤ (ν : ℝ) := by exact_mod_cast hn
  have h₁ : 0 ≤ (α₀ i + m * ω i) * t :=
    mul_nonneg (add_nonneg (h₀ i) (mul_nonneg (Nat.cast_nonneg _) (hw i))) ht.le
  have h₂ : 0 ≤ αI i * m * Real.sqrt ((ν : ℝ) * t) :=
    mul_nonneg (mul_nonneg (hi i) (Nat.cast_nonneg _)) (Real.sqrt_nonneg _)
  have hp := le_mul_of_one_le_left (add_nonneg h₁ h₂) hn'
  rw [show (3 / 2 : ℝ) = 1 + 1/2 by norm_num,Real.rpow_add (by positivity),
    Real.rpow_one,← Real.sqrt_eq_rpow]
  rw [Real.sqrt_mul (by positivity)] at hp ⊢
  linarith only [hp]

end Qatlib.Papers.RepeatedLind23.MainResults.IterativeQubitization
