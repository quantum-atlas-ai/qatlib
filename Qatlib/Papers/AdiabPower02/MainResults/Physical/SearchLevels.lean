/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabPower02.MainResults.Physical.RankTwo
public import Qatlib.Papers.AdiabPower02.GapExamples.SearchGap
public import Qatlib.Papers.LocAdiabSrch01.MainResults.SearchSpectrum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Ordered search energies in the complete bit register

How Powerful is Adiabatic Quantum Computation?, arXiv:quant-ph/0206003v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabPower02.MainResults.Physical

open Qatlib.Papers.AdiabPower02.MainResults
open Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Papers.LocAdiabSrch01.MainResults
open Qatlib.Papers.LocAdiabSrch01.MainResults.GapSchedule
open Qatlib.Papers.UnstrRandom10.MainResults.Physical
open Qatlib.Papers.AdiabPower02.GapExamples
variable {N n : ℕ} {s ε : ℝ}


namespace Lookup

/-- Identify the polynomial in the paper with the square of the local-schedule gap. -/
theorem radicand {R : ℝ} (hR : 0 < R) (s : ℝ) :
    (R + 4 * (R-1) * (s^2-s)) / R = gapSq R s := by
  unfold gapSq
  field_simp
  ring

/-- Binary labels enumerate all the computational basis states without multiplicity. -/
theorem count (n : ℕ) : Fintype.card (Reg n) = 2^n := by
  simp [Reg]

/-- A choice of basis order used to run the search on the indexed space. -/
def labels (n : ℕ) : Reg n ≃ Fin (2^n) := Fintype.equivFinOfCardEq (count n)

/-- The actual two endpoint penalties on the bit-string basis. -/
def matrix (u : Reg n) (s : ℝ) : Matrix (Reg n) (Reg n) ℂ :=
  ((1-s : ℝ) : ℂ) • (1 - outerProduct (Uniform (Reg n))) +
    (s : ℂ) • (1 - outerProduct (Ket u))

/-- Relabeling the bit strings preserves the full marked-item Hamiltonian entrywise. -/
theorem label_eq (u : Reg n) (s : ℝ) :
    matrix u s = Matrix.reindex (labels n).symm (labels n).symm
      (Search.hamiltonian (labels n u) s) := by
  ext x y
  simp [matrix, Search.hamiltonian, Matrix.reindex_apply, Matrix.one_apply, outerProduct,
    Uniform, Ket]

/-- The source matrix is Hermitian, including the degenerate endpoint eigenspaces. -/
theorem self_adjoint (u : Reg n) (s : ℝ) : (matrix u s).IsHermitian := by
  rw [label_eq]
  exact (Search.hermitian _ _).submatrix _

/-- Both square-root branches are in the first two positions even at the endpoints. -/
theorem energies (hn : 0 < n) (u : Reg n) (hs : s ∈ Set.Icc (0:ℝ) 1) :
    let h := self_adjoint u s
    complexLow h = lamMinus (2^n : ℕ) s ∧
    h.eigenvalues (nextIndex (Reg n)) = lamPlus (2^n : ℕ) s ∧
    Levels.separation h = searchGap (2^n : ℕ) s := by
  have hN : (1 : ℕ) < 2^n := Nat.one_lt_pow (by omega) (by norm_num)
  have hR : (1:ℝ) < (↑(2^n : ℕ) : ℝ) := by exact_mod_cast hN
  let _ : Nontrivial (Reg n) := Fintype.one_lt_card_iff_nontrivial.mp ((count n).symm ▸ hN)
  obtain ⟨_, h, hu, hd⟩ := reduced_spectrum hR hs.1 hs.2
  have hx := Levels.rank_two (self_adjoint u s) h hu (2^n-2)
    (by rw [label_eq, Matrix.charpoly_reindex, Search.spectrum hN])
  refine ⟨hx.1, hx.2.1, hx.2.2.trans ?_⟩
  rw [hd, searchGap, radicand (by linarith : (0:ℝ) < (↑(2^n : ℕ) : ℝ))]

/-- The spectrum of the bit register throughout the path, and the attained minimum. -/
theorem minimum (hn : 0 < n) (u : Reg n) :
    Levels.separation (self_adjoint u (1/2)) = 1 / Real.sqrt (2^n : ℕ) ∧
    ∀ t ∈ Set.Icc (0:ℝ) 1, Levels.separation (self_adjoint u (1/2)) ≤
      Levels.separation (self_adjoint u t) := by
  have hN : (1:ℝ) ≤ (↑(2^n : ℕ) : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt (by positivity : (0 : ℕ) < 2^n))
  have he := (energies hn u (by norm_num : (1/2:ℝ) ∈ Set.Icc 0 1)).2.2.trans
    (searchGap_half hN)
  refine ⟨he, fun t ht => ?_⟩
  rw [he, (energies hn u ht).2.2]
  exact searchGap_ge_min hN ht.1 ht.2

end Lookup

end Qatlib.Papers.AdiabPower02.MainResults.Physical
