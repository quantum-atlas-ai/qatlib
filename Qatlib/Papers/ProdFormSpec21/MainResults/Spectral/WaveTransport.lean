/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.Propagator
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Cancellation in the evolution of a corrected spectral line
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


/-- First adiabatic correction to an instantaneous
spectral projection. -/
def correctedLine (hk : ∀ s, (K s).IsHermitian) (i : Fin D)
    (K₁ : ℝ → Matrix (Fin D) (Fin D) ℂ) (t s : ℝ) :=
  line hk i s + (speed t)⁻¹ • waveCorrection (line hk i s) (resolvent hk i s) (K₁ s)

/-- The inverse-time size of the endpoint correction. -/
theorem line_endpoint (hk : ∀ s, (K s).IsHermitian) (ht : 0 < t)
    (hg : 0 < g) (hs : EnergyGap (hk s).eigenvalues {i} g)
    (K₁ : ℝ → Matrix (Fin D) (Fin D) ℂ) :
    ‖correctedLine hk i K₁ t s - line hk i s‖ ≤ 1/t*(2*‖K₁ s‖/g^2) := by
  rw [correctedLine,add_sub_cancel_left,norm_smul,reciprocal_speed ht]
  exact mul_le_mul_of_nonneg_left (wave_bound (line_data hk hg hs) _) (by positivity)

/-- The commutator term cancels the instantaneous
projection derivative exactly in the propagator frame. -/
theorem corrected_comm (hk : ∀ s, (K s).IsHermitian) (ht : 0 < t)
    (hg : 0 < g) (hs : EnergyGap (hk s).eigenvalues {i} g)
    (K₁ : ℝ → Matrix (Fin D) (Fin D) ℂ) :
    speed t • pfComm (K s) (correctedLine hk i K₁ t s) =
      lineRate (line hk i s) (resolvent hk i s) (K₁ s) := by
  have he := line_eigen hk i s
  have hz : speed t ≠ 0 := by unfold speed; simp [ht.ne']
  have hh : Complement (center (K s) (energy hk i s)) (line hk i s) (resolvent hk i s) g :=
    line_data hk hg hs
  have hc := wave_commutator hh (K₁ s)
  rw [correctedLine,pfComm,mul_add,add_mul,he.1,he.2,Matrix.mul_smul,Matrix.smul_mul,
    add_sub_add_left_eq_sub,← smul_sub,smul_inv_smul₀ hz]
  exact hc

/-- Observable in the instantaneous initial-state frame
with the adiabatic correction included. -/
def transported (hk : ∀ s, (K s).IsHermitian) (i : Fin D)
    (K₁ U₁ : ℝ → Matrix (Fin D) (Fin D) ℂ) (t s : ℝ) :=
  (U₁ s)ᴴ * correctedLine hk i K₁ t s * U₁ s

/-- Exact derivative after cancellation of the moving
projection. The sole remaining term is the rate of the
first correction divided by the total time. -/
theorem transported_derivative (hk : ∀ s, (K s).IsHermitian) (ht : 0 < t)
    (hg : 0 < g) (hs : EnergyGap (hk s).eigenvalues {i} g)
    (hd : HasDerivAt K (K₁ s) s)
    (hu : HasDerivAt U₁ (speed t • (K s*U₁ s)) s)
    (hy : HasDerivAt (fun u => waveCorrection (line hk i u) (resolvent hk i u) (K₁ u)) Y s) :
    HasDerivAt (transported hk i K₁ U₁ t)
      ((U₁ s)ᴴ*((speed t)⁻¹ • Y)*U₁ s) s := by
  have hp := (spectral_rates hk hg hs hd).1
  have hx : HasDerivAt (correctedLine hk i K₁ t)
      (lineRate (line hk i s) (resolvent hk i s) (K₁ s) + (speed t)⁻¹ • Y) s :=
    hp.add (hy.const_smul ((speed t)⁻¹))
  have he := moving_observable hu (hk s) hx
  rw [corrected_comm hk ht hg hs,add_sub_cancel_left] at he
  exact he

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
