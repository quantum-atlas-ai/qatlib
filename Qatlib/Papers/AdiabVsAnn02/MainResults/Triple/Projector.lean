/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Triple.Project
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The finite-dimensional ground projector without a supplied full gap
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Triple

open Real Coherent Tunneling Matrix Finset
variable {n q : ℕ} {s u v : ℝ}

open LinearEvolution WeightSector Annealing
open Qatlib.Papers.SwitchAdiab12.MainResults Spectral
open BushGap (ket ket_unit)
open scoped Matrix.Norms.L2Operator

/-- Full spectral projection onto the actual lowest eigenspace. -/
def projector (q n : ℕ) (s : ℝ) :=
  proj (Hamiltonian q n s) (groundEnergy (Hamiltonian q n s))

/-- Isolation follows from finiteness of the spectrum. No lower bound on
the gap in the full string space is required. -/
theorem isolate_full (q n : ℕ) (s : ℝ) :
    ∃ g : ℝ, Isolated (Hamiltonian q n s) (groundEnergy (Hamiltonian q n s)) g := by
  let H := Hamiltonian q n s
  let A := spectrum ℝ H \ {groundEnergy H}
  have hh : IsSelfAdjoint H := lift_self (symmetric q n s)
  have hfin : (spectrum ℝ H).Finite := by
    rw [show H = lift (matrix q n s) from rfl,lift_ordered (symmetric q n s)]
    exact Set.finite_range _
  have hA : IsCompact A := hfin.sdiff.isCompact
  by_cases h : A.Nonempty
  · obtain ⟨a,ha,hmin⟩ := hA.exists_isMinOn h continuous_id.continuousOn
    have h₀ : groundEnergy H < a :=
      lt_of_le_of_ne ((ground_isLeast hh).2 ha.1) (Ne.symm ha.2)
    refine ⟨a-groundEnergy H,isolated_ground hh (sub_pos.mpr h₀) ?_⟩
    intro b hb hne
    have hm : a ≤ b := hmin (show b ∈ A from ⟨hb,hne⟩)
    change groundEnergy H+(a-groundEnergy H) ≤ b
    linarith only [hm]
  exact ⟨1,isolated_ground hh zero_lt_one fun b hb hne => (h ⟨b,hb,hne⟩).elim⟩

/-- Projection of any complex state belongs to the physical ground space. -/
theorem projected (q n : ℕ) (s : ℝ) (x : Whole n) :
    InGround q n s (projector q n s x) := by
  obtain ⟨g,hg⟩ := isolate_full q n s
  have h := DFunLike.congr_fun hg.mul_proj x
  rw [mul_apply_eq_comp,_root_.smul_apply] at h
  unfold InGround projector
  rw [Complex.coe_smul]
  exact h

end Qatlib.Papers.AdiabVsAnn02.MainResults.Triple
