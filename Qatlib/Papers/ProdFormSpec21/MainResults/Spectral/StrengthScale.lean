/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.StrengthBudget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Size estimates from bounded root mean square interaction strength
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.ProdFormSpec21.MainResults.Spectral

open Matrix Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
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
variable {A B H X Y Z U V W P Q V₀ R₀ P₀ : Matrix (Fin D) (Fin D) ℂ}
variable {M : ℕ} {g g₀ q α β γ : ℝ}
open Qatlib.Foundations.OperatorErrors.OperatorError
variable {τ : Type*} {N : ℕ} {J₀ : ℝ}
variable {op : τ → Matrix (Fin D) (Fin D) ℂ} {sites : τ → Finset (Fin N)}
variable {us vs : List τ} {gs : List (List τ)} {a₀ b₀ : τ}


/-- Root mean square interaction strength J suffices for a
mass budget JN and a commutator budget J²N. No bound on
the number or arity of the terms occurs in either result. -/
theorem strength_scale (hj : 0 ≤ J₀) (h : Supported op sites gs.flatten)
    (hm : ∑ j, (strength op sites j gs.flatten)^2 ≤ J₀^2*N) :
    mass (labelledLayers op gs) ≤ J₀*N ∧ budget (labelledLayers op gs) ≤ J₀^2*N :=
  ⟨(strength_budget h).1.trans (strength_total hj hm),(strength_budget h).2.trans hm⟩

/-- The weighted support hypotheses imply the uniform
normalization used in the physical energy and QPE estimates. -/
theorem strength_size (hj : 0 ≤ J₀) (h : Supported op sites gs.flatten)
    (hm : ∑ j, (strength op sites j gs.flatten)^2 ≤ J₀^2*N) :
    LinearSize (labelledLayers op gs) N (max J₀ (J₀^2)) := by
  obtain ⟨ha,hb⟩ := strength_scale hj h hm
  exact ⟨ha.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)),
    hb.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))⟩

/-- In particular a unit incidence norm at each site gives
the exact coefficient one for every grouping and layer order. -/
theorem unit_strength (h : Supported op sites gs.flatten)
    (hu : ∀ j, strength op sites j gs.flatten ≤ 1) :
    LinearSize (labelledLayers op gs) N 1 := by
  simpa using strength_size zero_le_one h (strength_uniform hu)

/-- Quantitative energy-shift scale with separate first and second
powers of the interaction strength in the two size budgets. -/
theorem strength_error (hj : 0 ≤ J₀) (h : Supported op sites gs.flatten)
    (hm : ∑ j, (strength op sites j gs.flatten)^2 ≤ J₀^2*N) (hg : 0 < gap) (t : ℝ) :
    let xs := labelledLayers op gs
    8*t^2*mass xs*budget xs + 4*t^2*(budget xs)^2/gap ≤
      (8*J₀^3 + 4*J₀^4/gap)*N^2*t^2 := by
  obtain ⟨ha,hb⟩ := strength_scale hj h hm
  have h₁ := mul_le_mul (mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ 8*t^2))
    hb (sums_nonneg _).2 (by positivity)
  have h₂ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (sums_nonneg _).2 hb 2) (by positivity : 0 ≤ 4*t^2)) hg.le
  exact (add_le_add h₁ h₂).trans_eq (by ring)

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
