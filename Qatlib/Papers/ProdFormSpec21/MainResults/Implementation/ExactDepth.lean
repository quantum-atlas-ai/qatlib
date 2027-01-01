/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Implementation.OpenTime
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exact integer subdivision count for the physical scalar proxy

Product-formula estimates for the spectral setting of [ProdFormSpec21],
arXiv:2102.12655v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.ProdFormSpec21.MainResults.Implementation

open Qatlib.Papers.ProdFormSpec21.MainResults
open Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Concepts.TrotterFormula.LieStrang
open Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder InnerProductSpace Classical
variable {D N n m k L : ℕ} {s t x y h δ ε gap E : ℝ}
variable {F G A B : Matrix (Fin D) (Fin D) ℂ}
variable {i l : Fin D}
variable {e : OrthonormalBasis (Fin D) ℂ (EuclideanSpace ℂ (Fin D))}
variable {v : EuclideanSpace ℂ (Fin D)} {u : Fin D → ℝ}
variable {σ : Fin D ≃ (Fin (n+1) → Bool)} {j : Fin (n+1)}


namespace Timing

open Set Filter
open scoped Topology
variable {M d c b J H : ℝ}


/-- A strict lower threshold requires one more than the floor, also at integers. -/
def least (F G : Matrix (Fin D) (Fin D) ℂ) (gap ε : ℝ) :=
  ⌊price F G gap/ε⌋₊ + 1

/-- Exact sharp decision for whether a positive integer budget can meet the tolerance. -/
theorem possible (h : F ≠ G) (hg : 0 < gap) (he : 0 < ε) (m : ℕ) :
    (0 < m ∧ ∃ t ∈ allowed F G m, proxy F G m gap t ≤ ε) ↔ least F G gap ε ≤ m := by
  have hp := price_pos h hg
  have hh : 0 ≤ price F G gap/ε := (div_pos hp he).le
  rw [least,← Nat.lt_iff_add_one_le,Nat.floor_lt hh,div_lt_iff₀ he,mul_comm (m:ℝ)]
  constructor
  · rintro ⟨hm,t,ht,hc⟩
    exact (div_lt_iff₀ (by positivity : 0 < (m:ℝ))).mp
      ((above h (by positivity) hg ht).trans_le hc)
  intro hu
  have hm : 0 < m := Nat.pos_of_ne_zero (by
    intro hz
    rw [hz,Nat.cast_zero,mul_zero] at hu
    exact hp.not_gt hu)
  have ht : 0 < (m:ℝ) := by positivity
  obtain ⟨hs,hb⟩ := attain h ht hg ((div_lt_iff₀ ht).mpr hu)
  exact ⟨hm,_,hs,hb.le⟩

/-- Attainment at this count and impossibility at any smaller positive count. -/
theorem optimal_count (h : F ≠ G) (hg : 0 < gap) (he : 0 < ε) :
    IsLeast {m : ℕ | 0 < m ∧ ∃ t ∈ allowed F G m, proxy F G m gap t ≤ ε}
      (least F G gap ε) :=
  ⟨(possible h hg he _).mpr le_rfl,fun m hm => (possible h hg he m).mp hm⟩

end Timing

end Qatlib.Papers.ProdFormSpec21.MainResults.Implementation
