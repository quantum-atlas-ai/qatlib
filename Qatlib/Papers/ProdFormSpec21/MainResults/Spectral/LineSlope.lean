/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.EnergySlope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Differentiating the two-sided projection and resolvent identities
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
variable {i j : Fin D} {J : Finset (Fin D)}
variable {e f : OrthonormalBasis (Fin D) ℂ (EuclideanSpace ℂ (Fin D))}
variable {v w z : EuclideanSpace ℂ (Fin D)}
variable {d r : Fin D → ℂ} {u : Fin D → ℝ}
variable {layers : Fin m → Matrix (Fin D) (Fin D) ℂ}
open scoped InnerProductSpace
variable {A B H X Y Z U V W P Q V₀ R₀ P₀ : Matrix (Fin D) (Fin D) ℂ}
variable {M : ℕ} {g g₀ q α β γ : ℝ}
open Qatlib.Foundations.OperatorErrors.OperatorError
open Set Filter
open scoped Topology
variable {K K₁ K₂ P₁ R₁ A₁ U₁ : ℝ → Matrix (Fin D) (Fin D) ℂ} {η : ℝ → ℝ}


/-- Projection derivative in terms of the centered
Hamiltonian derivative. -/
def lineRate (P R Y : Matrix (Fin D) (Fin D) ℂ) := -(P*Y*R+R*Y*P)

/-- Resolvent derivative, including the change in its
kernel. -/
def inverseRate (R Y J : Matrix (Fin D) (Fin D) ℂ) := -(R*Y*R+R*J+J*R)

/-- Exact difference quotient version of the two-sided
projector variation formula. -/
theorem projector_slope (hs : Complement (A₁ s) (P₁ s) (R₁ s) g)
    (ht : Complement (A₁ t) (P₁ t) (R₁ t) g) :
    slope P₁ s t = -(P₁ t*slope A₁ s t*R₁ s+R₁ t*slope A₁ s t*P₁ s) := by
  rw [slope_def_module,slope_def_module,projector_change ht hs,
    ← neg_sub (A₁ t) (A₁ s)]
  simp only [Matrix.mul_smul,Matrix.smul_mul,mul_neg,neg_mul,smul_add,smul_neg,neg_add]

/-- Exact difference quotient of the complementary
inverse, allowing for motion of its kernel. -/
theorem inverse_slope (hs : Complement (A₁ s) (P₁ s) (R₁ s) g)
    (ht : Complement (A₁ t) (P₁ t) (R₁ t) g) :
    slope R₁ s t =
      -(R₁ t*slope A₁ s t*R₁ s+R₁ t*slope P₁ s t+slope P₁ s t*R₁ s) := by
  rw [slope_def_module,slope_def_module,slope_def_module,resolvent_change ht hs,
    ← neg_sub (A₁ t) (A₁ s),← neg_sub (P₁ t) (P₁ s)]
  simp only [Matrix.mul_smul,Matrix.smul_mul,mul_neg,neg_mul,smul_add,smul_neg,neg_add]

/-- Taking limits in the exact difference quotients gives
both derivatives on any isolated spectral line. -/
theorem complementary_derivatives
    (hc : ∀ᶠ t in 𝓝 s, Complement (A₁ t) (P₁ t) (R₁ t) g)
    (hp : ContinuousAt P₁ s) (hr : ContinuousAt R₁ s) (hd : HasDerivAt A₁ Y s) :
    let J := lineRate (P₁ s) (R₁ s) Y
    HasDerivAt P₁ J s ∧ HasDerivAt R₁ (inverseRate (R₁ s) Y J) s := by
  intro J
  have hp' : Tendsto P₁ (𝓝[≠] s) (𝓝 (P₁ s)) := hp.continuousWithinAt
  have hr' : Tendsto R₁ (𝓝[≠] s) (𝓝 (R₁ s)) := hr.continuousWithinAt
  have ht := hc.filter_mono (nhdsWithin_le_nhds (s := {s}ᶜ))
  have hs := hc.self_of_nhds
  have h₁ : Tendsto (slope P₁ s) (𝓝[≠] s) (𝓝 J) := by
    refine (((hp'.mul hd.tendsto_slope).mul_const (R₁ s)).add
      ((hr'.mul hd.tendsto_slope).mul_const (P₁ s))).neg.congr' ?_
    exact ht.mono (fun t h => (projector_slope hs h).symm)
  refine ⟨hasDerivAt_iff_tendsto_slope.mpr h₁,hasDerivAt_iff_tendsto_slope.mpr ?_⟩
  refine ((((hr'.mul hd.tendsto_slope).mul_const (R₁ s)).add (hr'.mul h₁)).add
    (h₁.mul_const (R₁ s))).neg.congr' ?_
  exact ht.mono (fun t h => (inverse_slope hs h).symm)

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
