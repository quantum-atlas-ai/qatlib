/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.StrongField.Sector
public import Qatlib.Papers.AdiabVsAnn02.MainResults.StrongField.Operators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exact rotation of both spin directions in the normalized weight basis
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.StrongField

open Annealing WeightSector Finset Matrix Real

variable {n : ℕ} {d s : ℝ}

variable {p r : ℝ}

/-- Twice the longitudinal spin on the symmetric sector. -/
def polar (x : Fin (n+1) → ℝ) (i : Fin (n+1)) := ((n:ℝ)-2*i.val)*x i

/-- Twice the transverse spin on the symmetric sector. -/
def hop (x : Fin (n+1) → ℝ) := (2:ℝ) • (spinSx n *ᵥ x)

/-- Intertwining of the longitudinal observable. -/
theorem polar_embed (v : Fin (n+1) → ℝ) :
    poles n *ᵥ (basis n *ᵥ v) = basis n *ᵥ polar v := by
  funext z
  rw [poles,mulVec_diagonal,expand,expand,polar]
  simp only [index]
  ring

/-- Intertwining of the transverse observable using the original
unit-strength driver. -/
theorem hop_embed (v : Fin (n+1) → ℝ) :
    transverse n *ᵥ (basis n *ᵥ v) = basis n *ᵥ hop v := by
  have h := driver_action v
  rw [driver,unitDriver,sub_mulVec,smul_mulVec,smul_mulVec,one_mulVec,sub_mulVec,
    smul_mulVec,one_mulVec,mulVec_sub,mulVec_smul] at h
  rw [hop,mulVec_smul]
  funext z
  have hh := congrFun h z
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at hh ⊢
  linarith only [hh]

/-- Under a simultaneous orthogonal change on all ordinary bits,
the longitudinal spin has exactly the expected two components. -/
theorem turn_Z (hp : p ∈ Set.Icc (0:ℝ) 1) (hr : 0 ≤ r) (hc : p^2+r^2 = 1)
    (v : Fin (n+1) → ℝ) :
    polar (turn p v) = turn p ((-p) • polar v + r • hop v) := by
  apply basis_injective
  rw [← polar_embed,turn_embed,mulVec_mulVec,rotate_Z hp hr hc,← mulVec_mulVec,
    add_mulVec,smul_mulVec,smul_mulVec,polar_embed,hop_embed,turn_embed]
  simp only [mulVec_add,mulVec_smul]

/-- The corresponding formula for the transverse spin. -/
theorem turn_X (hp : p ∈ Set.Icc (0:ℝ) 1) (hr : 0 ≤ r) (hc : p^2+r^2 = 1)
    (v : Fin (n+1) → ℝ) :
    hop (turn p v) = turn p (r • polar v + p • hop v) := by
  apply basis_injective
  rw [← hop_embed,turn_embed,mulVec_mulVec,rotate_X hp hr hc,← mulVec_mulVec,
    add_mulVec,smul_mulVec,smul_mulVec,polar_embed,hop_embed,turn_embed]
  simp only [mulVec_add,mulVec_smul]

end Qatlib.Papers.AdiabVsAnn02.MainResults.StrongField
