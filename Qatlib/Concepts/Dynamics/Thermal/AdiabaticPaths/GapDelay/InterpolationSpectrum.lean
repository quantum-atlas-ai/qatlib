/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Linear.Sketches.SpectralSketch.SpectrumPerturb.OrderedSpectralPerturbation
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Module

@[expose] public section

/-!
# Low energies of a linear Hamiltonian path

Finite complex Hermitian matrices have ordered energies counted with multiplicity. The gap
between the first two energies is zero at a degenerate ground level. Weyl's inequality gives
pathwise Lipschitz constants in the Euclidean operator norm, including at level crossings.
-/

namespace Qatlib.Concepts.AdiabaticPaths.GapDelay

open Qatlib.Concepts.SpectralSketch.SpectrumPerturb
open scoped Matrix.Norms.L2Operator

variable {I : Type} [Fintype I] [DecidableEq I]

/-- The ordered energy at index `i`, starting at the lowest eigenvalue and counting
multiplicities. -/
noncomputable def energy {A : Matrix I I ℂ} (hA : A.IsHermitian)
    (i : Fin (Fintype.card I)) : ℝ :=
  orderedHermitianValues hA i.rev

/-- Energies are nondecreasing in their index. -/
theorem energy_mono {A : Matrix I I ℂ} (hA : A.IsHermitian) : Monotone (energy hA) :=
  fun _ _ hij => hA.eigenvalues₀_antitone (Fin.rev_le_rev.mpr hij)

/-- The difference between the two lowest energies, counted with multiplicity. -/
noncomputable def groundGap {A : Matrix I I ℂ} (hA : A.IsHermitian)
    (hd : 2 ≤ Fintype.card I) : ℝ :=
  energy hA ⟨1, by omega⟩ - energy hA ⟨0, by omega⟩

/-- The ground gap is nonnegative in dimension at least two. -/
theorem ground_gap_nonneg {A : Matrix I I ℂ} (hA : A.IsHermitian)
    (hd : 2 ≤ Fintype.card I) : 0 ≤ groundGap hA hd :=
  sub_nonneg.mpr (energy_mono hA (show (⟨0, by omega⟩ : Fin (Fintype.card I)) ≤
    ⟨1, by omega⟩ from Nat.zero_le _))

/-- The affine path from `A` to `B`, with interpolation range `[0,1]`. -/
def interpolate (A B : Matrix I I ℂ) (s : ℝ) : Matrix I I ℂ :=
  A + (s : ℂ) • (B - A)

omit [Fintype I] [DecidableEq I] in
/-- The path starts at its initial Hamiltonian. -/
@[simp] theorem interpolate_zero (A B : Matrix I I ℂ) : interpolate A B 0 = A := by
  simp [interpolate]

omit [Fintype I] [DecidableEq I] in
/-- The path ends at its final Hamiltonian. -/
@[simp] theorem interpolate_one (A B : Matrix I I ℂ) : interpolate A B 1 = B := by
  simp only [interpolate, Complex.ofReal_one, one_smul]
  abel

omit [Fintype I] [DecidableEq I] in
/-- The path through two Hermitian endpoints is Hermitian for every real parameter. -/
theorem interpolate_hermitian {A B : Matrix I I ℂ} (hA : A.IsHermitian)
    (hB : B.IsHermitian) (s : ℝ) : (interpolate A B s).IsHermitian :=
  hA.add ((hB.sub hA).smul (by rw [IsSelfAdjoint, Complex.star_def, Complex.conj_ofReal]))

/-- The operator norm of the path difference is bounded by the endpoint difference times
the parameter distance. -/
theorem interpolate_sub_norm_le (A B : Matrix I I ℂ) (s t : ℝ) :
    ‖interpolate A B s - interpolate A B t‖ ≤ |s - t| * ‖B - A‖ := by
  have he : interpolate A B s - interpolate A B t = ((s - t : ℝ) : ℂ) • (B - A) := by
    simp only [interpolate, Complex.ofReal_sub]
    module
  rw [he]
  simpa only [Complex.norm_real, Real.norm_eq_abs] using
    (norm_smul_le ((s - t : ℝ) : ℂ) (B - A))

/-- Every ordered energy is stable under a Hermitian perturbation in Euclidean operator norm. -/
theorem abs_energy_sub_le {A B : Matrix I I ℂ} (hA : A.IsHermitian)
    (hB : B.IsHermitian) (i : Fin (Fintype.card I)) :
    |energy hA i - energy hB i| ≤ ‖A - B‖ :=
  (ordered_hermitian_weyl_and_hoffman_wielandt I A B hA hB).1 i.rev

/-- Along the whole path, every energy has the same Lipschitz bound given by the
operator norm of the endpoint difference. -/
theorem abs_path_energy_sub_le {A B : Matrix I I ℂ} (hA : A.IsHermitian)
    (hB : B.IsHermitian) (i : Fin (Fintype.card I)) (s t : ℝ) :
    |energy (interpolate_hermitian hA hB s) i -
      energy (interpolate_hermitian hA hB t) i| ≤ |s - t| * ‖B - A‖ :=
  (abs_energy_sub_le _ _ i).trans (interpolate_sub_norm_le A B s t)

/-- The instantaneous ground gap along the affine interpolation. -/
noncomputable def pathGap {A B : Matrix I I ℂ} (hA : A.IsHermitian)
    (hB : B.IsHermitian) (hd : 2 ≤ Fintype.card I) (s : ℝ) : ℝ :=
  groundGap (interpolate_hermitian hA hB s) hd

/-- The gap is Lipschitz, with constant twice the operator norm of the endpoint difference. -/
theorem abs_path_gap_sub_le {A B : Matrix I I ℂ} (hA : A.IsHermitian)
    (hB : B.IsHermitian) (hd : 2 ≤ Fintype.card I) (s t : ℝ) :
    |pathGap hA hB hd s - pathGap hA hB hd t| ≤ 2 * ‖B - A‖ * |s - t| := by
  have hu := abs_path_energy_sub_le hA hB ⟨1, by omega⟩ s t
  have hl := abs_path_energy_sub_le hA hB ⟨0, by omega⟩ s t
  rw [abs_le] at hu hl ⊢
  dsimp [pathGap, groundGap]
  constructor <;> nlinarith

/-- The ground-gap function is continuous, including at degeneracies. -/
theorem continuous_path_gap {A B : Matrix I I ℂ} (hA : A.IsHermitian)
    (hB : B.IsHermitian) (hd : 2 ≤ Fintype.card I) : Continuous (pathGap hA hB hd) := by
  let L : NNReal := 2 * ‖B - A‖₊
  apply (show LipschitzWith L (pathGap hA hB hd) from ?_).continuous
  rw [lipschitzWith_iff_dist_le_mul]
  intro s t
  simpa [L, Real.dist_eq] using abs_path_gap_sub_le hA hB hd s t

/-- The minimum ground gap on the closed interpolation interval. -/
noncomputable def minGap {A B : Matrix I I ℂ} (hA : A.IsHermitian)
    (hB : B.IsHermitian) (hd : 2 ≤ Fintype.card I) : ℝ :=
  sInf (pathGap hA hB hd '' Set.Icc 0 1)

/-- The minimum gap is attained at a point of the interpolation interval. -/
theorem exists_path_gap_eq_min_gap {A B : Matrix I I ℂ} (hA : A.IsHermitian)
    (hB : B.IsHermitian) (hd : 2 ≤ Fintype.card I) :
    ∃ s ∈ Set.Icc (0 : ℝ) 1, pathGap hA hB hd s = minGap hA hB hd := by
  obtain ⟨s, hs, hmin⟩ := isCompact_Icc.exists_isMinOn
    (Set.nonempty_Icc.mpr zero_le_one) (continuous_path_gap hA hB hd).continuousOn
  have hleast : IsLeast (pathGap hA hB hd '' Set.Icc 0 1) (pathGap hA hB hd s) :=
    ⟨⟨s, hs, rfl⟩, by
      rintro _ ⟨t, ht, rfl⟩
      exact isMinOn_iff.mp hmin t ht⟩
  exact ⟨s, hs, hleast.csInf_eq.symm⟩

/-- The minimum gap is a lower bound at every point of the interpolation interval. -/
theorem min_gap_le_path_gap {A B : Matrix I I ℂ} (hA : A.IsHermitian)
    (hB : B.IsHermitian) (hd : 2 ≤ Fintype.card I) {s : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) : minGap hA hB hd ≤ pathGap hA hB hd s :=
  csInf_le ⟨0, by
    rintro _ ⟨t, _, rfl⟩
    exact ground_gap_nonneg _ hd⟩ ⟨s, hs, rfl⟩

end Qatlib.Concepts.AdiabaticPaths.GapDelay
