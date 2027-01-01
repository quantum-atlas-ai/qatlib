/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Critical.Affine
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Real minimizers and the complex ground projection
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Critical

open Real Coherent Tunneling Matrix Finset BushGap
variable {n i j k : ℕ} {s t u v : ℝ}

open Filter
open scoped Topology
variable {l : Filter ℕ} {U : Ultrafilter ℕ} {a b r h d z p ε δ : ℝ}
  {S : ℕ → ℝ} {I J : ℕ → ℕ}
variable {w y : ℝ}
open LinearEvolution
open Qatlib.Papers.SwitchAdiab12.MainResults Spectral
open scoped Matrix.Norms.L2Operator
variable {T : ℝ} {p : ℕ}

variable {x : Site n → ℝ}

/-- The variational minimum equals the spectral bottom in the complex Hilbert space. -/
theorem ground_value (hx : Ground (bushHLam n 1 s) x) :
    groundEnergy (generator n 1 s) = mean x (bushHLam n 1 s) := by
  have ha := bushHLam_isHermitian n 1 s
  have hh := ground_isLeast (lift_self ha)
  have he := ground_eigen ha hx (x := x) (by rw [hx.1,mul_one])
  unfold generator
  apply le_antisymm
  · apply hh.2
    rw [lift_spectrum,spectrum.mem_iff]
    intro hu
    have hz : x = 0 := by
      apply mulVec_injective_iff_isUnit.mpr hu
      rw [mulVec_zero,sub_mulVec,he,Matrix.algebraMap_eq_diagonal]
      funext i
      simp [Pi.algebraMap_def]
    have hn := hx.1
    simp [hz] at hn
  have ht := hh.1
  rw [lift_spectrum,ha.spectrum_real_eq_range_eigenvalues] at ht
  obtain ⟨j,hj⟩ := ht
  rw [← hj]
  exact (hx.2 _ (eigenvector_norm ha j)).trans_eq
    (mean_of_eigen (ha.mulVec_eigenvectorBasis j) (eigenvector_norm ha j))

/-- The physical ground projection fixes the normalized ket of every real minimizer. -/
theorem fixes (hs : s ∈ Set.Icc (0:ℝ) 1) (hx : Ground (bushHLam n 1 s) x) :
    (path n).P s (ket x) = ket x := by
  have h : Isolated ((path n).H s) (groundEnergy ((path n).H s)) (path n).g :=
    (path n).isolated _ hs
  apply (h.fixes_iff _).mpr
  rw [path_eq,ground_value hx,generator,ket_action,
    ground_eigen (bushHLam_isHermitian _ _ _) hx (x := x) (by rw [hx.1,mul_one])]
  apply WithLp.ofLp_injective
  funext i
  simp [ket]

/-- In particular the physical evolution starts in the ground eigenspace. -/
theorem begins (n : ℕ) : (path n).P 0 (ket (uniform n)) = ket (uniform n) :=
  fixes (Set.left_mem_Icc.mpr zero_le_one) (uniform_ground _ zero_le_one)

/-- Every projected vector is a complex multiple of a normalized real minimizer. -/
theorem projected_line (hs : s ∈ Set.Icc (0:ℝ) 1) (v : Sector n) :
    ∃ x, Ground (bushHLam n 1 s) x ∧ ∃ c : ℂ, (path n).P s v = c • ket x := by
  have hh : Isolated ((path n).H s) (groundEnergy ((path n).H s)) (path n).g :=
    (path n).isolated _ hs
  obtain ⟨u,hu,_,ht⟩ := separated (bushHLam_isHermitian n 1 s) (size n)
  have hg : 0 < lowTwoGapD (bushHLam n 1 s) (bushHLam_isHermitian n 1 s) :=
    BushGap.positive _ zero_lt_one hs
  refine ⟨u,hu,Triple.complex_line hu ht hg (ground_value hu).le ?_⟩
  have he := (hh.fixes_iff ((path n).P s v)).mp ?_
  · rw [path_eq] at he
    exact he
  have hf : (path n).P s*(path n).P s = (path n).P s := hh.idempotent
  exact DFunLike.congr_fun hf v

end Qatlib.Papers.AdiabVsAnn02.MainResults.Critical
