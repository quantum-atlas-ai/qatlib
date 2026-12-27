/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.LinearAlgebra.Eigenspace.Matrix
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Complex.Module
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Maximum energy of the bush of implications

In [FarhiEtAl2000], §4.3, Fig. 8 and Eq. (4.46), the register has one central bit
and `n` leaves. Each violated clause costs one unit. The central clause and any
implication cannot both be violated. For positive `n` the maximum problem energy
is `n`, attained with centre one and all leaves zero. The value `n + 1` printed
below Fig. 9 on page 20 of arXiv:quant-ph/0001106v1 remains an upper bound.

The result concerns the endpoint problem Hamiltonian. It gives no estimate of
the gap along the interpolation or the running time.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.AdiabaticEvol00.MainResults.BushProblemSpectrum

open Matrix

/-- A computational basis label with the centre first and the leaves indexed by `Fin n`. -/
abbrev Assignment (n : ℕ) := Bool × (Fin n → Bool)

variable {n : ℕ}

/-- The unit penalty for a false centre plus one for each violated centre-to-leaf implication. -/
def violations (z : Assignment n) : ℕ :=
  (if z.1 then 0 else 1) + ∑ i : Fin n, if z.1 && !z.2 i then 1 else 0

/-- Pauli Z on the selected bit in the full computational basis, as in Eq. (2.14). -/
def bitZ (bit : Assignment n → Bool) : Matrix (Assignment n) (Assignment n) ℂ :=
  diagonal fun z => if bit z then -1 else 1

/-- Eq. (4.46) on the register of `n + 1` bits, with the centre labelled 0 in the paper. -/
def problemHamiltonian (n : ℕ) : Matrix (Assignment n) (Assignment n) ℂ :=
  (2 : ℂ)⁻¹ • (1 + bitZ Prod.fst) +
    ∑ i : Fin n, (4 : ℂ)⁻¹ • ((1 - bitZ Prod.fst) * (1 + bitZ (fun z => z.2 i)))

/-- The Pauli expression of Eq. (4.46) charges exactly the violations from Fig. 8. -/
theorem problemHamiltonian_eq_diagonal (n : ℕ) :
    problemHamiltonian n = diagonal (fun z : Assignment n => (violations z : ℂ)) := by
  let c : Assignment n → ℂ := fun z => if z.1 then -1 else 1
  let l : Fin n → Assignment n → ℂ := fun i z => if z.2 i then -1 else 1
  let d : (Assignment n → ℂ) →ₐ[ℂ] Matrix (Assignment n) (Assignment n) ℂ :=
    diagonalAlgHom ℂ
  have h : (fun z : Assignment n => (violations z : ℂ)) =
      (2 : ℂ)⁻¹ • (1 + c) + ∑ i : Fin n, (4 : ℂ)⁻¹ • ((1 - c) * (1 + l i)) := by
    funext z
    simp only [violations, Nat.cast_add, Nat.cast_sum, Pi.add_apply, Pi.one_apply, Pi.smul_apply,
      smul_eq_mul, Finset.sum_apply, Pi.mul_apply, Pi.sub_apply]
    congr 1
    · cases hz : z.1 <;> norm_num [c, hz]
    · apply Finset.sum_congr rfl
      intro i _
      cases hz : z.1 <;> cases hi : z.2 i <;> norm_num [c, l, hz, hi]
  change problemHamiltonian n = d _
  rw [h]
  simp only [map_add, map_one, map_smul, map_sum, map_mul, map_sub]
  rfl

/-- The bush problem Hamiltonian is Hermitian. -/
theorem problemHamiltonian_isHermitian (n : ℕ) : (problemHamiltonian n).IsHermitian := by
  rw [problemHamiltonian_eq_diagonal, isHermitian_diagonal_iff]
  intro z
  simp [IsSelfAdjoint]

/-- The real spectrum is precisely the set of attainable violation counts. -/
theorem problemHamiltonian_spectrum (n : ℕ) :
    spectrum ℝ (problemHamiltonian n) = Set.range (fun z : Assignment n => (violations z : ℝ)) := by
  rw [problemHamiltonian_eq_diagonal]
  apply Set.ext
  intro e
  rw [← spectrum.algebraMap_mem_iff ℂ, spectrum_diagonal]
  change (e : ℂ) ∈ Set.range (fun z : Assignment n => (violations z : ℂ)) ↔ _
  simp only [Set.mem_range, ← Complex.ofReal_natCast, Complex.ofReal_inj]

/-- With positive leaf count, at most `n` of the `n + 1` clauses can fail together. -/
theorem violations_le (hn : 0 < n) (z : Assignment n) : violations z ≤ n := by
  rcases z with ⟨b, leaves⟩
  cases b
  · simpa [violations] using Nat.succ_le_of_lt hn
  · simp only [violations, ite_true, Nat.zero_add]
    calc
      _ ≤ ∑ _ : Fin n, (1 : ℕ) := Finset.sum_le_sum fun _ _ => by split <;> simp
      _ = n := by simp

/-- Setting the centre to one and all leaves to zero violates every implication. -/
theorem violations_at_witness (n : ℕ) :
    violations (n := n) (true, fun _ => false) = n := by
  simp [violations]

/-- The exact maximum eigenvalue of the bush problem Hamiltonian for `n ≥ 1`. -/
theorem problemHamiltonian_isGreatest (hn : 0 < n) :
    IsGreatest (spectrum ℝ (problemHamiltonian n)) (n : ℝ) := by
  rw [problemHamiltonian_spectrum]
  constructor
  · exact ⟨(true, fun _ => false), congrArg (Nat.cast : ℕ → ℝ) (violations_at_witness n)⟩
  · rintro _ ⟨z, rfl⟩
    exact Nat.cast_le.mpr (violations_le hn z)

/-- The total clause count on p. 20 of [FarhiEtAl2000] is outside the spectrum for `n ≥ 1`. -/
theorem clause_count_not_mem_spectrum (hn : 0 < n) :
    (n : ℝ) + 1 ∉ spectrum ℝ (problemHamiltonian n) := by
  intro h
  exact (not_le.mpr (lt_add_one (n : ℝ))) ((problemHamiltonian_isGreatest hn).2 h)

end Qatlib.Papers.AdiabaticEvol00.MainResults.BushProblemSpectrum
