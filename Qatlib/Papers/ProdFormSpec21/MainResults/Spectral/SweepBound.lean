/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.OrderedMesh
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Uniform discrete error at a fixed spectral rank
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
variable {Y₀ P₁ R₁ : ℕ → Matrix (Fin D) (Fin D) ℂ} {b₀ : ℕ → ℂ}


/-- The first and second finite-difference bounds that the
two sampling prescriptions in (23) and (25) will satisfy. -/
def Variation (Y : ℕ → Matrix (Fin D) (Fin D) ℂ) (M : ℕ) (δ x : ℝ) :=
  (∀ n, n+1 ≤ M → ‖Y (n+1)-Y n‖ ≤ δ*(1/(M:ℝ))*x) ∧
  (∀ n, n+2 ≤ M →
    ‖(Y (n+2)-Y (n+1))-(Y (n+1)-Y n)‖ ≤ δ*(1/(M:ℝ))^2*x)

/-- First differences on the adiabatic scale. -/
theorem Variation.first (h : Variation Y₀ M δ x) (hg : 0 < gap)
    (hn : n+1 ≤ M) :
    6*‖Y₀ (n+1)-Y₀ n‖ ≤ δ*gap/2*meshSize M x gap := by
  refine (mul_le_mul_of_nonneg_left (h.1 _ hn) (by norm_num : (0:ℝ) ≤ 6)).trans_eq ?_
  have hm : 0 < M := by omega
  unfold meshSize
  field_simp
  ring

/-- Second differences obey the required quadratic bound
once the endpoint distance exceeds the uniform gap. -/
theorem Variation.second (h : Variation Y₀ M δ x) (hδ : 0 < δ) (hg : 0 < gap)
    (hx : gap ≤ x) (hn : n+2 ≤ M) :
    ‖(Y₀ (n+2)-Y₀ (n+1))-(Y₀ (n+1)-Y₀ n)‖ ≤ δ*gap/2*(meshSize M x gap)^2 := by
  refine (h.2 _ hn).trans ?_
  have hm : 0 < M := by omega
  have hp := hg.trans_le hx
  unfold meshSize
  field_simp
  linarith only [hx,hp]

/-- Right-endpoint evolution at an ordered, isolated level.
The uniform bound requires only sampled gaps and a direct
finite-difference check on the physical steps. -/
theorem ordered_sweep {F : ℕ → Matrix (Fin D) (Fin D) ℂ}
    (hm : 0 < M) (ht : 0 < t) (hg : 0 < gap) (hx : gap ≤ x) (hsz : t/M*x ≤ 1)
    (hf : ∀ n, (F n).IsHermitian) (ha : ∀ n ≤ M, t/M*‖F n‖ ≤ 5/12)
    (hs : ∀ n ≤ M, EnergyGap (hf n).eigenvalues {i} gap)
    (he : ∀ n ≤ M, HamiltonianEvolution (F n) (t/M) = Y₀ n)
    (hv : Variation Y₀ M (t/M) x) :
    adiabaticError (sweep Y₀ M) (level (hf 0) i) (level (hf M) i) ≤
      124800*x^2/(t*gap^3) := by
  have hδ : 0 < t/M := by positivity
  have hb : t/M*gap/2 ≤ 1 := by
    linarith only [(mul_le_mul_of_nonneg_left hx hδ.le).trans hsz]
  have hd := ordered_mesh hf hδ ha hg hs he (fun _ => hv.first hg)
    (fun _ => hv.second hδ hg hx)
  exact (hd.discrete hm (by positivity) hb).trans (mesh_scale hm ht hg hx)

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
