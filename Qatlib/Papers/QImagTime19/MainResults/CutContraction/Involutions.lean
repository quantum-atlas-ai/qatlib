/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.CutContraction.Input
public import Qatlib.Papers.QImagTime19.MainResults.Resource.DenseInputs
public import Qatlib.Foundations.Operator.Functions.MatrixExpTrace.ReflectionExponential
public import Mathlib.LinearAlgebra.Matrix.Reindex

@[expose] public section

/-!
# Small filters for local Hermitian involutions

For the Pauli term case of arXiv:1901.07653v3, Eqs. (1)–(3), the
local filters can be generated using two shared scalar hyperbolic
functions and a linear scan of the given coefficient tables. We count
the arithmetic scan separately from the two scalar evaluations.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.CutContraction

open Finset Matrix LocalSupport LocalFilter LatticeSupport LocalSolver
open LatticeEvolution (index)
open scoped Matrix.Norms.L2Operator

variable {N L m n w r : ℕ} [NeZero m] {S : Fin m → Finset (Fin N)}

open Resource.DenseElimination Resource.PauliTable
open LayerColoring (Incidence)

open FinalSupport

open Resource.AssembleFit

private theorem exp_square_one {I : Type} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℂ) (ha : A * A = 1) (t : ℂ) :
    NormedSpace.exp (t • A) = Complex.cosh t • (1 : Matrix I I ℂ) + Complex.sinh t • A := by
  let : NormedAlgebra ℚ (Matrix I I ℂ) := NormedAlgebra.restrictScalars ℚ ℂ _
  let : NormedAlgebra ℚ (Matrix (Fin (Fintype.card I)) (Fin (Fintype.card I)) ℂ) :=
    NormedAlgebra.restrictScalars ℚ ℂ _
  let e := Matrix.reindexAlgEquiv ℂ ℂ (Fintype.equivFin I)
  have he : e A * e A = 1 := by rw [← map_mul, ha, map_one]
  have hc : Continuous e := e.toAlgHom.toLinearMap.continuous_of_finiteDimensional
  apply e.injective
  rw [NormedSpace.map_exp e hc, map_smul, map_add, map_smul, map_one, map_smul]
  exact Qatlib.Papers.ThermalDrift26.ThermalSampling.reflection_exp _ he t

/-- Fill the local exponential matrices from the original term entries
using a common pair of scalar values, one complex multiply and one
complex addition per matrix element. -/
def fillFilters (A : Filters S) (c s : ℂ) : Run (Filters S) := by
  classical
  let fill (j : Fin m) := grid fun i k : S j → Bool =>
    ⟨(if i = k then c else 0) + s * A j i k, 8⟩
  exact ⟨fun j => (fill j).value, ∑ j, (fill j).work⟩

omit [NeZero m] in
/-- Only the original local table sizes enter the arithmetic charge. -/
theorem fill_work (A : Filters S) (c s : ℂ) :
    (fillFilters A c s).work = 8 * blockEntries S := by
  simp only [fillFilters, grid, tabulate, blockEntries, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  simp only [sum_const, card_univ, smul_eq_mul, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_coe]
  rw [show 4 = 2 * 2 by rfl, mul_pow]
  ring

omit [NeZero m] in
/-- For involutory terms the two common values cosh(−τ) and sinh(−τ)
suffice to generate the entire table of imaginary-time filters. -/
theorem fill_value (A : Filters S) (ha : ∀ j, A j * A j = 1) (τ : ℝ) :
    (fillFilters A (Complex.cosh ((-τ:ℝ):ℂ)) (Complex.sinh ((-τ:ℝ):ℂ))).value =
      filterTable A τ := by
  funext j
  rw [filterTable, FilterScale.filterOp]
  have he : (-τ) • A j = ((-τ:ℝ):ℂ) • A j := by
    ext i k
    simp [Complex.real_smul]
  rw [he, exp_square_one _ (ha j)]
  ext i k
  simp only [fillFilters, tabulate, grid, Matrix.of_apply, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, mul_ite, mul_one, mul_zero]

/-- Acquire a table at prefix L by sharing the generated local filters
between the doubled contraction and all normalized measurements. -/
def fromInvolutions (h : ∀ j, (S j).Nonempty) (a : Fin N → State Bool)
    (A : Filters S) (τ : ℝ) (L : ℕ) (T : Finset (Fin N)) : Run (Label T → ℂ) :=
  (fillFilters A (Complex.cosh ((-τ:ℝ):ℂ)) (Complex.sinh ((-τ:ℝ):ℂ))).bind fun F =>
    readout h (fun i => amp (a i)) F L T

/-- A local moment calculation requiring no matrix exponential oracle in
the involutory case. The cost counts real arithmetic given the two scalar
values and includes construction of all filter entries. -/
theorem involution_readout (h : ∀ j, (S j).Nonempty) (a : Fin N → State Bool)
    (A : Filters S) (τ : ℝ) (T : Finset (Fin N)) (ha : ∀ i, ‖a i‖ = 1)
    (hs : ∀ j, A j * A j = 1) (hw : Width S w) (hr : Incidence S r) (hL : L ≤ n*m) :
    let out := fromInvolutions h a A τ L T
    out.value = moments T (marginal T (trotterSeq (embedded A) τ (tensor a) L)) ∧
      out.work ≤ 8 * blockEntries S + readoutWork N w (n*r) T.card := by
  simp only [fromInvolutions, Run.bind, fill_work, fill_value A hs]
  exact ⟨acquire_value h a A τ ha L T, Nat.add_le_add le_rfl
    (acquire_work h a A τ hw hr hL T le_rfl)⟩

end Qatlib.Papers.QImagTime19.MainResults.CutContraction
