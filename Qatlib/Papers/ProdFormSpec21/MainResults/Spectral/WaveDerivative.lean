/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.WaveCorrection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Differentiating the continuous commutator solution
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


/-- The full rate of the commutator solution, including
the derivative of each factor in the squared resolvent. -/
def waveRate (P R Y P' R' Y' : Matrix (Fin D) (Fin D) ℂ) :=
  tripleRate P Y (R*R) P' Y' (R'*R+R*R') -
    tripleRate (R*R) Y P (R'*R+R*R') Y' P'

/-- The three-factor derivative formula yields the true
derivative of the commutator solution. -/
theorem wave_rate (hp : HasDerivAt P₁ P s) (hr : HasDerivAt R₁ R s)
    (hd : HasDerivAt K₁ Y s) :
    HasDerivAt (fun t => waveCorrection (P₁ t) (R₁ t) (K₁ t))
      (waveRate (P₁ s) (R₁ s) (K₁ s) P R Y) s :=
  ((hp.mul hd).mul (hr.mul hr)).sub (((hr.mul hr).mul hd).mul hp)

/-- A uniform rate estimate with the powers of the
instantaneous gap appearing in (22). -/
theorem wave_rate_bound (h : Complement A P R g)
    (hp' : ‖Q‖ ≤ 2*‖Y‖/g) (hr' : ‖S‖ ≤ 6*‖Y‖/g^2)
    (Z : Matrix (Fin D) (Fin D) ℂ) :
    ‖waveRate P R Y Q S Z‖ ≤ 2*‖Z‖/g^2+28*‖Y‖^2/g^3 := by
  obtain ⟨_,hp,hr,_⟩ := h
  have hs := mul_bound hr hr
  have hs' := (norm_add_le _ _).trans (add_le_add (mul_bound hr' hr) (mul_bound hr hr'))
  have h₁ := triple_rate_bound hp (le_refl ‖Y‖) hs hp' (le_refl ‖Z‖) hs'
  have h₂ := triple_rate_bound hs (le_refl ‖Y‖) hp hs' (le_refl ‖Z‖) hp'
  exact (norm_sub_le _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))

/-- The actual correction to a moving spectral line is
differentiable with norm controlled by the first two
derivatives of the Hamiltonian alone. -/
theorem wave_derivative (hk : ∀ s, (K s).IsHermitian)
    (hg : 0 < g) (hs : EnergyGap (hk s).eigenvalues {i} g)
    (hd : HasDerivAt K (K₁ s) s) (he : HasDerivAt K₁ Z s) :
    ∃ Y, HasDerivAt (fun t => waveCorrection (line hk i t) (resolvent hk i t) (K₁ t)) Y s ∧
      ‖Y‖ ≤ 2*‖Z‖/g^2+28*‖K₁ s‖^2/g^3 := by
  obtain ⟨hp,_,hr,hb⟩ := spectral_rates hk hg hs hd
  have h := line_data hk hg hs
  exact ⟨_,wave_rate hp hr he,wave_rate_bound h (line_rate_bound h _) hb Z⟩

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
