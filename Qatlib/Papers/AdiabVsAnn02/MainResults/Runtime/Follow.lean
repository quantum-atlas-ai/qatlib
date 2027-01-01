/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Runtime.Path
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Tracking the actual full-space spectral projection
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Runtime

open Real

open Annealing Coherent Tunneling Matrix Finset Triple Detuning Filter
open LinearEvolution WeightSector
open Qatlib.Papers.SwitchAdiab12.MainResults Spectral
open scoped Matrix.Norms.L2Operator Topology

variable {n q k : ℕ} {s t u v T ε θ φ : ℝ}

/-- The exact uniform input is fixed by the ground projection. -/
theorem begins (hn : 4 ≤ n) (hg : 0 < allGap q n) :
    (path hn hg).P 0 (uniform n) = uniform n := by
  have hi : Isolated ((path hn hg).H 0) (groundEnergy ((path hn hg).H 0)) (path hn hg).g :=
    (path hn hg).isolated _ (Set.left_mem_Icc.mpr zero_le_one)
  apply (hi.fixes_iff _).mpr
  rw [path_eq,← Complex.coe_smul]
  exact Triple.starts q n

/-- Leakage bound using the original unscaled generator and the
elapsed physical time, uniformly on the closed run. -/
theorem leakage (hn : 4 ≤ n) (hg : 0 < allGap q n) (hT : 0 < T)
    (he : Data.cost (allGap q n) ‖speed q n‖ ≤ ε*T) (ht : t ∈ Set.Icc (0:ℝ) T) :
    ‖projector q n (t/T) (elapsed q n T t)-elapsed q n T t‖ ≤ ε := by
  have hs : t/T ∈ Set.Icc (0:ℝ) 1 := ⟨div_nonneg ht.1 hT.le,(div_le_one hT).mpr ht.2⟩
  have hh := (path hn hg).duration hs hT he (begins hn hg) (uniform_norm _)
  rw [Data.P,show (path hn hg).H = Hamiltonian q n from funext (path_eq hn hg)] at hh
  exact hh

/-- In particular a comparison vector in the physical ground eigenspace
exists at every time without restricting its phase. -/
theorem follows (hn : 4 ≤ n) (hg : 0 < allGap q n) (hT : 0 < T)
    (he : Data.cost (allGap q n) ‖speed q n‖ ≤ ε*T) : Follows q n T ε := by
  intro t ht
  exact ⟨_,projected q n (t/T) (elapsed q n T t),
    (norm_sub_rev _ _).trans_le (leakage hn hg hT he ht)⟩

end Qatlib.Papers.AdiabVsAnn02.MainResults.Runtime
