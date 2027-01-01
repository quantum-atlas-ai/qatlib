/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.LineDerivative
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Differentiating the actual ordered line and complementary resolvent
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


/-- Derivative of the actual ordered projection and an
existence and norm bound for the derivative of its reduced
resolvent. Neither smooth eigenvectors nor their derivatives
are input data. -/
theorem spectral_rates (hk : ∀ s, (K s).IsHermitian)
    (hg : 0 < g) (hs : EnergyGap (hk s).eigenvalues {i} g)
    (hd : HasDerivAt K H s) :
    HasDerivAt (line hk i) (lineRate (line hk i s) (resolvent hk i s) H) s ∧
      ∃ J, HasDerivAt (resolvent hk i) J s ∧ ‖J‖ ≤ 6*‖H‖/g^2 := by
  have hc := line_data hk hg hs
  obtain ⟨hp,hr⟩ := line_continuity hk hg hs hd.continuousAt
  have hE := energy_derivative hk hp hd
  let a := trace (line hk i s*H*line hk i s)
  have hA : HasDerivAt (shifted hk i) (center H a) s :=
    hd.sub (hE.smul_const (1 : Matrix (Fin D) (Fin D) ℂ))
  have h₀ : Tendsto (fun t => ‖K t-K s‖) (𝓝 s) (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp hd.continuousAt
  have he : ∀ᶠ t in 𝓝 s,
      Complement (shifted hk i t) (line hk i t) (resolvent hk i t) (g/2) :=
    (h₀.eventually (gt_mem_nhds (by positivity : 0 < g/4))).mono
      (fun t ht => line_data hk (half_pos hg) (nearby_line hk hg hs (t := t) ht))
  obtain ⟨h₁,h₂⟩ := complementary_derivatives he hp hr hA
  rw [line_rate_center hc] at h₁ h₂
  exact ⟨h₁,_,h₂,inverse_rate_bound hc (shifted_derivative_bound hk hd hA)⟩

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
