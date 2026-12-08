/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache License 2.0 as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabEquiv04.MainResults.GeometryPathTerms
public import Qatlib.Papers.AdiabEquiv04.MainResults.ClockSectorInput

@[expose] public section

/-!
# The legal compression of the two-dimensional Hamiltonian path

[AharonovEtAl2007Adiabatic], §4.5, includes the input term at both
endpoints. In each input sector the legal compression is the
one-dimensional clock interpolation plus a diagonal suffix
penalty. The penalty agrees with the unary input penalty at
time zero, and may remain positive at later times.
-/

set_option autoImplicit false
noncomputable section

open Matrix
open Qatlib.Papers.AdiabEquiv04.MainResults.Model

namespace Qatlib.Papers.AdiabEquiv04.MainResults.GeometryClock

/-- The lattice path before the common clock-shape penalty is added. -/
def geometryBasePath {n R : ℕ} (h : 2 ≤ n) (C : ArrangedCircuit n R) (s : ℝ) :
    Hamiltonian (Basis n R) :=
  (Hamiltonian.path (geometryClockInit (Nat.lt_of_lt_of_le (by decide : 0 < 2) h))
    (geometryPropagation h C) s).add (geometryInput n R)

/-- The physical restriction to the complete legal gamma basis. -/
def geometryLegalPath {n R : ℕ} (h : 2 ≤ n) (C : ArrangedCircuit n R) (s : ℝ) :
    Hamiltonian (HistoryCoord n R) :=
  let hn : 0 < n := Nat.lt_of_lt_of_le (by decide : 0 < 2) h
  restrict (gammaEmbed hn C) (geometryBasePath h C s) (gamma_embed_isometry hn C)

/-- The actual suffix penalty on one clock in one input sector. -/
def geometrySectorInput {n : ℕ} (L : ℕ) (x : CompBasis n) : Hamiltonian (Fin (L + 1)) :=
  ⟨diagonal fun t => (suffixWeight x t.val : ℂ),
   isHermitian_diagonal_of_self_adjoint _ (funext (fun t => by simp))⟩

/-- The affine clock path with the actual suffix penalty for the specified input. -/
def geometrySector {n : ℕ} (L : ℕ) (x : CompBasis n) (s : ℝ) : Hamiltonian (Fin (L + 1)) :=
  (HS0 L s).add (geometrySectorInput L x)

/-- At time zero the geometric suffix penalty is the full input Hamming weight. -/
theorem suffix_weight_initial {n : ℕ} (x : CompBasis n) :
    suffixWeight x 0 = inputWt x := by
  have hbit (i : Fin n) : (x i).val = if x i = 1 then 1 else 0 := by
    generalize hx : x i = b
    fin_cases b <;> decide
  simp only [suffixWeight, Nat.zero_le, ite_true, hbit]
  rw [← Finset.sum_filter]
  simp [inputWt]

/-- The zero input word has zero suffix penalty at every time. -/
theorem suffix_weight_zero {n : ℕ} (t : ℕ) :
    suffixWeight (fun _ : Fin n => (0 : Fin 2)) t = 0 := by
  simp [suffixWeight]

/-- The physical legal-space path is block diagonal with the actual suffix-weighted clock blocks. -/
theorem geometry_legal_path_entry {n R : ℕ} (h : 2 ≤ n) (hL : 1 ≤ clockLength n R)
    (C : ArrangedCircuit n R) (s : ℝ) (t u : Fin (clockLength n R + 1)) (x y : CompBasis n) :
    (geometryLegalPath h C s).mat (t, x) (u, y) =
      if x = y then (geometrySector (clockLength n R) x s).mat t u else 0 := by
  classical
  let hn : 0 < n := Nat.lt_of_lt_of_le (by decide : 0 < 2) h
  let E := gammaEmbed hn C
  change (Eᴴ * ((((1 - s : ℝ) : ℂ) • (geometryClockInit (R := R) hn).mat) +
    (s : ℂ) • (geometryPropagation h C).mat + (geometryInput n R).mat) * E) (t, x) (u, y) = _
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
  rw [show Eᴴ * (geometryClockInit (R := R) hn).mat * E = _ from gamma_clock_init hn C,
    show Eᴴ * (geometryInput n R).mat * E = _ from gamma_input hn C]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  rw [show (Eᴴ * (geometryPropagation h C).mat * E) (t, x) (u, y) = _ from
    gamma_propagation_sum h hL C t u x y]
  by_cases hxy : x = y
  · subst y
    by_cases htu : t = u
    · subst u
      simp [geometrySector, geometrySectorInput, HS0, Hamiltonian.path, Hamiltonian.add,
        Hamiltonian.realSmul, S0Init]
    · have hp : (t, x) ≠ (u, x) := fun he => htu (congrArg Prod.fst he)
      simp [geometrySector, geometrySectorInput, HS0, Hamiltonian.path, Hamiltonian.add,
        Hamiltonian.realSmul, S0Init, Matrix.diagonal_apply_ne, htu, hp]
  · have hp : (t, x) ≠ (u, y) := fun he => hxy (congrArg Prod.snd he)
    simp [Matrix.diagonal_apply_ne, hxy, hp]

/-- The physical compressed operator acts on every input sector as its corresponding clock. -/
theorem geometry_legal_path_mulVec {n R : ℕ} (h : 2 ≤ n) (hL : 1 ≤ clockLength n R)
    (C : ArrangedCircuit n R) (s : ℝ) (v : Vector (HistoryCoord n R))
    (t : Fin (clockLength n R + 1)) (x : CompBasis n) :
    ((geometryLegalPath h C s).mat *ᵥ v) (t, x) =
      ((geometrySector (clockLength n R) x s).mat *ᵥ (fun u => v (u, x))) t := by
  classical
  unfold Matrix.mulVec dotProduct
  rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single x]
  · simp only [geometry_legal_path_entry h hL C, ite_true]
  · intro y _ hy
    simp [geometry_legal_path_entry h hL C, Ne.symm hy]
  · simp

/-- The compressed Rayleigh expression is the sum of the actual input-sector Rayleigh forms. -/
theorem geometry_legal_rayleigh {n R : ℕ} (h : 2 ≤ n) (hL : 1 ≤ clockLength n R)
    (C : ArrangedCircuit n R) (s : ℝ) (v : Vector (HistoryCoord n R)) :
    rayleigh (geometryLegalPath h C s).mat v =
      ∑ x : CompBasis n, rayleigh (geometrySector (clockLength n R) x s).mat (fun u => v (u, x)) := by
  classical
  unfold rayleigh dotProduct
  rw [Fintype.sum_prod_type, Finset.sum_comm, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro x _
  simp only [Pi.star_apply, geometry_legal_path_mulVec h hL C]

/-- Squared norms decompose across the same orthogonal input sectors. -/
theorem geometry_legal_normSq {n R : ℕ} (v : Vector (HistoryCoord n R)) :
    normSq v = ∑ x : CompBasis n, normSq (fun u : Fin (clockLength n R + 1) => v (u, x)) := by
  unfold normSq
  rw [Fintype.sum_prod_type, Finset.sum_comm]

end Qatlib.Papers.AdiabEquiv04.MainResults.GeometryClock
