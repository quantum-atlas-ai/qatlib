/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Concepts.AdiabaticPaths.GapDelay.LocalGapIntegral
import Qatlib.Concepts.AdiabaticPaths.GapDelay.RankAndTailBounds
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic.FinCases

/-!
# Consumer checks for Hamiltonian gap and delay bounds

A two-level path with energies zero and `2 + 2s` exercises the minimum gap and local
inverse-square cost. A three-level example uses both a nonzero rank-one term and a nonzero
diagonal tail potential.
-/

namespace QatlibTests.AdiabaticGapDelay

open Qatlib.Concepts.AdiabaticPaths.GapDelay
open Qatlib.Concepts.SpectralSketch.SpectrumPerturb
open Matrix Module
open scoped BigOperators ComplexOrder

private def twoLevel (g : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  tailPotential {1} (fun _ => g)

/-- The two-level Hamiltonian is Hermitian for every real excited energy. -/
private theorem two_level_hermitian (g : ℝ) : (twoLevel g).IsHermitian :=
  tail_potential_hermitian _ _

/-- The two-level example meets the dimension requirement for the ground gap. -/
private theorem two_dim : 2 ≤ Fintype.card (Fin 2) := by simp

/-- Positive excited energy gives the ordered energies zero and `g`. -/
private theorem two_level_energies (g : ℝ) (hg : 0 < g) :
    energy (two_level_hermitian g) ⟨0, by decide⟩ = 0 ∧
      energy (two_level_hermitian g) ⟨1, by decide⟩ = g := by
  let h := two_level_hermitian g
  let e : Fin (Fintype.card (Fin 2)) ≃ Fin 2 :=
    Fintype.equivOfCardEq (Fintype.card_fin _)
  have hs (x : ℝ) : x ∈ spectrum ℝ (twoLevel g) ↔ x = 0 ∨ x = g := by
    rw [← spectrum.algebraMap_mem_iff ℂ]
    change (x : ℂ) ∈ spectrum ℂ (twoLevel g) ↔ _
    rw [twoLevel, tailPotential, spectrum_diagonal]
    constructor
    · rintro ⟨i, hi⟩
      fin_cases i
      · exact Or.inl (Complex.ofReal_injective (by simpa using hi.symm))
      · exact Or.inr (Complex.ofReal_injective (by simpa using hi.symm))
    · rintro (rfl | rfl)
      · exact ⟨0, by simp⟩
      · exact ⟨1, by simp⟩
  have hr (x : ℝ) : x ∈ spectrum ℝ (twoLevel g) ↔ ∃ i, energy h i = x := by
    rw [h.spectrum_real_eq_range_eigenvalues]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨(e.symm i).rev, by simp [e, energy, orderedHermitianValues,
        Matrix.IsHermitian.eigenvalues]⟩
    · rintro ⟨i, rfl⟩
      exact ⟨e i.rev, by simp [e, energy, orderedHermitianValues,
        Matrix.IsHermitian.eigenvalues]⟩
  obtain ⟨i, hi⟩ := (hr 0).mp ((hs 0).mpr (Or.inl rfl))
  obtain ⟨j, hj⟩ := (hr g).mp ((hs g).mpr (Or.inr rfl))
  have hij : i < j := by
    by_contra hlt
    have := energy_mono h (le_of_not_gt hlt)
    linarith
  have hjlt : j.val < 2 := calc
    j.val < Fintype.card (Fin 2) := j.isLt
    _ = 2 := Fintype.card_fin 2
  have hij' : i.val < j.val := hij
  have hi0 : i = ⟨0, by decide⟩ := Fin.ext (show i.val = 0 by omega)
  have hj1 : j = ⟨1, by decide⟩ := Fin.ext (show j.val = 1 by omega)
  exact ⟨hi0 ▸ hi, hj1 ▸ hj⟩

/-- The chosen interpolation has the diagonal excited energy `2 + 2s`. -/
private theorem two_level_path (s : ℝ) :
    interpolate (twoLevel 2) (twoLevel 4) s = twoLevel (2 + 2 * s) := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [interpolate, twoLevel, tailPotential, Complex.ofReal_add, Complex.ofReal_mul]
  ring

/-- The physical gap follows the excited energy on the closed interpolation interval. -/
private theorem two_level_path_gap {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    pathGap (two_level_hermitian 2) (two_level_hermitian 4) two_dim s = 2 + 2 * s := by
  have hp : 0 < 2 + 2 * s := by linarith [hs.1]
  obtain ⟨h₀, h₁⟩ := two_level_energies _ hp
  have he (i : Fin (Fintype.card (Fin 2))) :
      energy (interpolate_hermitian (two_level_hermitian 2) (two_level_hermitian 4) s) i =
        energy (two_level_hermitian (2 + 2 * s)) i := by
    let X : {A : Matrix (Fin 2) (Fin 2) ℂ // A.IsHermitian} :=
      ⟨_, interpolate_hermitian (two_level_hermitian 2) (two_level_hermitian 4) s⟩
    let Y : {A : Matrix (Fin 2) (Fin 2) ℂ // A.IsHermitian} :=
      ⟨_, two_level_hermitian (2 + 2 * s)⟩
    have hXY : X = Y := Subtype.ext (two_level_path s)
    exact congrArg (fun A : {A : Matrix (Fin 2) (Fin 2) ℂ // A.IsHermitian} => energy A.2 i) hXY
  simp only [pathGap, groundGap, he, h₁, h₀, sub_zero]

/-- The varying path has minimum gap two and strictly positive inverse-square cost on its
first half. -/
theorem two_level_minimum_and_delay :
    minGap (two_level_hermitian 2) (two_level_hermitian 4) two_dim = 2 ∧
      1 / 18 ≤ inverseGapIntegral (two_level_hermitian 2) (two_level_hermitian 4) two_dim 2 0 (1 / 2) ∧
      inverseGapIntegral (two_level_hermitian 2) (two_level_hermitian 4) two_dim 2 0 (1 / 2) ≤ 1 / 8 := by
  have hp := min_gap_le_path_gap (two_level_hermitian 2) (two_level_hermitian 4)
    two_dim (s := 0) (by norm_num)
  rw [two_level_path_gap (by norm_num)] at hp
  obtain ⟨s, hs, he⟩ := exists_path_gap_eq_min_gap (two_level_hermitian 2)
    (two_level_hermitian 4) two_dim
  rw [two_level_path_gap hs] at he
  refine ⟨by linarith [hs.1], ?_⟩
  have hb := inverse_gap_integral_bounds (two_level_hermitian 2) (two_level_hermitian 4)
    two_dim 2 (a := 0) (b := 1 / 2) (δ := 2) (D := 3) (by norm_num) (by norm_num)
    (fun t ht => by
      rw [two_level_path_gap ⟨ht.1, ht.2.trans (by norm_num)⟩]
      linarith [ht.1])
    (fun t ht => by
      rw [two_level_path_gap ⟨ht.1, ht.2.trans (by norm_num)⟩]
      linarith [ht.2])
  convert hb using 2 <;> norm_num

/-- A three-level Hamiltonian with separate unit penalties on two different coordinates
has ground gap at most one. Both perturbations are present and the rank budget is one. -/
theorem rank_one_and_nonempty_tail :
    let R := tailPotential ({0} : Finset (Fin 3)) (fun _ => 1)
    R.rank = 1 ∧
      groundGap (((show (0 : Matrix (Fin 3) (Fin 3) ℂ).IsHermitian by simp).add
        (tail_potential_hermitian {0} (fun _ => 1))).add
        (tail_potential_hermitian {2} (fun _ => 1))) (by simp) ≤ 1 := by
  classical
  let R := tailPotential ({0} : Finset (Fin 3)) (fun _ => 1)
  let T := tailPotential ({2} : Finset (Fin 3)) (fun _ => 1)
  have hr : R.rank = 1 := by
    dsimp only [R, tailPotential]
    rw [Matrix.rank_diagonal]
    apply Fintype.card_eq_one_iff.mpr
    refine ⟨⟨0, by simp⟩, ?_⟩
    rintro ⟨i, hi⟩
    apply Subtype.ext
    by_contra hn
    exact hi (by simp [hn])
  refine ⟨hr, ?_⟩
  have hpsd : ((0 : Matrix (Fin 3) (Fin 3) ℂ) + R + T).PosSemidef := by
    have hp (j : Fin 3) : (tailPotential {j} (fun _ => 1)).PosSemidef := by
      apply Matrix.posSemidef_diagonal_iff.mpr
      intro i
      split_ifs <;> simp
    simpa [R, T] using (hp 0).add (hp 2)
  have hf (i : Fin (Fintype.card (Fin 3))) : 0 ≤ energy hpsd.isHermitian i := by
    simpa [energy, orderedHermitianValues, Matrix.IsHermitian.eigenvalues] using
      hpsd.eigenvalues_nonneg ((Fintype.equivOfCardEq (Fintype.card_fin _)) i.rev)
  have h := ground_gap_le_of_rank_and_tail (R := R) (A := 0) (by simp)
    (tail_potential_hermitian {0} (fun _ => 1)) (by simp)
    {2} (fun _ => 1) ⊤ (by simp [hr, finrank_euclideanSpace])
    (E := 0) (L := 0) (W := 1) (η := 1) (by norm_num) (by simp)
    (by simp [rayleighEnergy])
    (fun v _ => by
      simp only [one_mul, EuclideanSpace.norm_sq_eq, Complex.sq_norm]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun i _ _ => Complex.normSq_nonneg (v i)))
    (hf ⟨0, by decide⟩)
  simpa [R] using h

#print axioms abs_path_energy_sub_le
#print axioms exists_path_gap_eq_min_gap
#print axioms inverse_gap_integral_le_of_min_gap_pos
#print axioms local_inverse_square_ge
#print axioms energy_add_le_rank_shift
#print axioms ground_gap_le_of_rank_and_tail
#print axioms two_level_minimum_and_delay
#print axioms rank_one_and_nonempty_tail

end QatlibTests.AdiabaticGapDelay
