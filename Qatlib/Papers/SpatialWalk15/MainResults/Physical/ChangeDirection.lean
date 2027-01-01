/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.MeasuredPair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Changing from the full uniform vector to the deleted coordinate

We study the Hamiltonian and search guarantees of [ChakrabortyEtAl2016].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.SpatialWalk15.MainResults.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
open MeasureTheory SimpleGraph
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {n k r m : ℕ} {p : unitInterval}
variable {H A B : Matrix V V ℂ} {M : Matrix V V ℝ} {s w x y z u v : EuclideanSpace ℂ V}
variable {a b c d t ε δ η σ : ℝ}

variable {G : SimpleGraph V} [DecidableRel G.Adj]

variable {l i j : V} {D : Finset V}

omit [DecidableEq V] in
/-- A change in direction acts on a rank-one term with at most twice
the unit-vector error. -/
theorem projector_change (hs : ‖s‖ = 1) (hu : ‖u‖ = 1)
    (he : ‖s-u‖ ≤ ε) (x : EuclideanSpace ℂ V) :
    ‖⟪s,x⟫_ℂ • s - ⟪u,x⟫_ℂ • u‖ ≤ 2*ε*‖x‖ := by
  have ht : ⟪s,x⟫_ℂ • s - ⟪u,x⟫_ℂ • u =
      ⟪s-u,x⟫_ℂ • s + ⟪u,x⟫_ℂ • (s-u) := by
    rw [inner_sub_left,sub_smul,smul_sub]
    abel
  have hv := norm_inner_le_norm (𝕜 := ℂ) u x
  rw [hu,one_mul] at hv
  have hy := (norm_inner_le_norm (𝕜 := ℂ) (s-u) x).trans
    (mul_le_mul_of_nonneg_right he (norm_nonneg _))
  rw [ht]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,hs,mul_one]
  linarith [mul_le_mul hv he (norm_nonneg _) (norm_nonneg _)]

/-- A near-projector estimate can be recentered on another unit ray. -/
theorem NearProjector.recenter (h : NearProjector H s b)
    (hu : ‖u‖ = 1) (he : ‖s-u‖ ≤ ε) : NearProjector H u (b+2*ε) := by
  have hb := h.2.2.1
  have hp := (norm_nonneg _).trans he
  refine ⟨h.1,hu,by positivity,?_⟩
  intro x
  refine (norm_sub_le_norm_sub_add_norm_sub _ (⟪s,x⟫_ℂ • s) _).trans ?_
  rw [add_mul]
  exact add_le_add (h.2.2.2 _) (projector_change h.2.1 hu he x)

/-- Size of the unmarked set. -/
theorem singleton_card (i : V) :
    ({i} : Finset V)ᶜ.card = Fintype.card V - 1 := by simp [Finset.card_compl]

/-- Distance between the full uniform vector and the exactly normalized
unmarked direction used for the compression. -/
theorem outside_one (i : V) (hn : 1 < Fintype.card V) :
    ‖initial V - outside {i}‖ ≤ 2*ρ (Fintype.card V) := by
  have hh : 0 < Fintype.card V := by omega
  have hu : 0 < ({i} : Finset V)ᶜ.card := by rw [singleton_card]; omega
  have hp := rho_pos hh
  have hr := rho_pos hu
  let a := ρ (Fintype.card V) / ρ ({i} : Finset V)ᶜ.card
  have ha : 0 ≤ a := (div_pos hp hr).le
  have he : (a:ℂ) • outside {i} = removed i := by
    ext1 j
    rw [outside,PiLp.smul_apply,field_at,removed_at,smul_eq_mul]
    simp only [Finset.mem_singleton]
    split
    · rw [mul_zero]
    rw [← Complex.ofReal_mul,show a * ρ ({i} : Finset V)ᶜ.card =
      ρ (Fintype.card V) from div_mul_cancel₀ _ hr.ne']
  rw [norm_sub_rev]
  apply normalize_cost (outside_norm hu) (initial_norm hh) ha
  rw [he,deletion]

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
