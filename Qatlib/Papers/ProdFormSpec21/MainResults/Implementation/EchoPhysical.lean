/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Implementation.EchoTerms
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Reality, Hermiticity and termwise normalization of all four layers

Product-formula estimates for the spectral setting of [ProdFormSpec21],
arXiv:2102.12655v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.ProdFormSpec21.MainResults.Implementation

open Qatlib.Papers.ProdFormSpec21.MainResults
open Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.QubitPauli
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


namespace EchoFamily

variable {a r : ℕ}
variable {ρ : Fin D ≃ (Fin (size a + 1) → Bool)} {p q : Fin D}


/-- Properties of the central flip on the full register. -/
theorem pulse_ok (ρ : Fin D ≃ (Fin (size a + 1) → Bool)) :
    (pulse ρ).IsHermitian ∧ (pulse ρ).IsSymm ∧ ‖pulse ρ‖ ≤ 1 := by
  unfold pulse
  refine ⟨?_,?_,(OneSite.bound ρ 0 pauliX).trans_eq
    (CStarRing.norm_of_mem_unitary QubitPauli.pauliX_unitary)⟩
  · rw [IsHermitian,← Matrix.star_eq_conjTranspose,← map_star,Matrix.star_eq_conjTranspose,
      pauliX_conjTranspose]
  rw [OneSite.bitFlip]
  ext i l
  simp only [Star.switch,transpose_apply,of_apply,Star.flip_iff (u:=l),eq_comm (a:=l)]

/-- The diagonal contribution on the last layer never exceeds three quarters. -/
theorem trim_bound (ρ : Fin D ≃ (Fin (size a + 1) → Bool)) (j : Fin (size a)) :
    ‖trim ρ j‖ ≤ 3/4 := by
  apply data_bound (by norm_num)
  intro i
  obtain ⟨hw,ht⟩ := weight_bounds j
  rw [Pi.sub_apply,correction,bias,Star.sign]
  split_ifs <;> rw [abs_le] <;> constructor <;> linarith

/-- Neither the growth of the banks nor the offsets introduce any unbounded term. -/
theorem drive_bound (ρ : Fin D ≃ (Fin (size a + 1) → Bool)) (b : Bool) (u : Triple a) :
    ‖drive ρ b u‖ ≤ 3/4 := by
  have hd : ‖data (fun i => tap b u (word ρ i))‖ ≤ 1/4 := by
    apply data_bound (by norm_num)
    intro i
    obtain ⟨hp,hh⟩ := tap_bound b u (word ρ i)
    rw [abs_of_nonneg hp]
    exact hh.trans (charge_bounds _ _).2.1
  have hx : ‖half b‖ = 1/2 := by cases b <;> norm_num [half]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul,hx]
  linarith only [hd,(pulse_ok ρ).2.2]

/-- Each individual summand is real symmetric Hermitian and bounded in operator norm. -/
theorem physical (ρ : Fin D ≃ (Fin (size a + 1) → Bool)) (w : Tag a) :
    (term ρ w).IsHermitian ∧ (term ρ w).IsSymm ∧ ‖term ρ w‖ ≤ 1 := by
  rcases w with (⟨b,u⟩|(_|j))
  · obtain ⟨hh,hs,_⟩ := pulse_ok ρ
    exact ⟨(hh.smul (show IsSelfAdjoint (half b) from rfl)).sub (data_hermitian _),
      (hs.smul _).sub (data_symm _),(drive_bound ρ b u).trans (by norm_num)⟩
  · refine ⟨data_hermitian _,data_symm _,?_⟩
    change ‖field ρ‖ ≤ 1
    rw [field_eq,norm_smul]
    have hz := OneSite.bound ρ 0 pauliZ
    rw [CStarRing.norm_of_mem_unitary QubitPauli.pauliZ_unitary] at hz
    norm_num
    linarith
  exact ⟨data_hermitian _,data_symm _,(trim_bound ρ j).trans (by norm_num)⟩

end EchoFamily

end Qatlib.Papers.ProdFormSpec21.MainResults.Implementation
