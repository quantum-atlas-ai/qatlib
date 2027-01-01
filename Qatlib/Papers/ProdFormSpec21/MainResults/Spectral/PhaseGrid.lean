/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.LemmaThree
public import Qatlib.Papers.ProdFormSpec21.MainResults.PhaseErrorBudget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# An integer QPE schedule with additive rounding
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.ProdFormSpec21.MainResults.Spectral

open Matrix Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {ρ P Q U V W A B H X Y : Matrix ι ι ℂ}
variable {t s x y h δ ε gap E : ℝ} {m n k L : ℕ}
open Qatlib.Concepts.TrotterFormula.LieStrang PhaseCircuit
variable {D : ℕ} {a b : ℂ}
variable {F G R S : Matrix (Fin D) (Fin D) ℂ}
variable {i j : Fin D} {J K : Finset (Fin D)}
variable {e f : OrthonormalBasis (Fin D) ℂ (EuclideanSpace ℂ (Fin D))}
variable {v w z : EuclideanSpace ℂ (Fin D)}
variable {d r : Fin D → ℂ} {u : Fin D → ℝ}
variable {layers : Fin m → Matrix (Fin D) (Fin D) ℂ}
open scoped InnerProductSpace


/-- Unrounded number of segments needed to make the
matched-energy phase bias smaller than ε. -/
def phaseTarget (N : ℕ) (K t ε gap : ℝ) :=
  10*K*stepsScale N t ε gap

/-- An integer schedule satisfying (38) and (39), including
an explicit additive term for rounding and an exact total
simulation time. -/
theorem segment_choice {N : ℕ} {K : ℝ} (hn : 0 < N) (hk : 0 < K)
    (hg : 0 < gap) (ht : 0 < t) (hε : 0 < ε) :
    ∃ L : ℕ, 0 < L ∧ (L:ℝ) < phaseTarget N K t ε gap + 1 ∧
      0 < t/L ∧ (L:ℝ)*(t/L) = t ∧
      t/L ≤ Real.sqrt (ε/t)*min 1 gap/(10*K*N) := by
  let x := phaseTarget N K t ε gap
  have hx : 0 < x := by unfold x phaseTarget stepsScale; positivity
  have hm : 0 < ⌈x⌉₊ := Nat.ceil_pos.mpr hx
  refine ⟨⌈x⌉₊,hm,Nat.ceil_lt_add_one hx.le,by positivity,by field_simp,?_⟩
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Nat.le_ceil x) (by positivity))
  unfold x phaseTarget stepsScale
  refine le_of_eq ?_
  have hx₁ : min 1 gap * max 1 (1/gap) = 1 := by
    rw [← one_div_min gap hg]
    field_simp
  have hx₂ : Real.sqrt (ε/t)*Real.sqrt (t^3/ε) = t := by
    rw [← sqrt_div_t0 t ε ht hε]
    field_simp
  calc
    t * (10*K*N) = (Real.sqrt (ε/t)*Real.sqrt (t^3/ε))*
        (min 1 gap*max 1 (1/gap))*(10*K*N) := by
          rw [hx₂,hx₁,mul_one]
    _ = _ := by ring

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
