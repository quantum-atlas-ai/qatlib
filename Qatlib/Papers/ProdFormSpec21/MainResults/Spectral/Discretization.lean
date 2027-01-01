/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.ContinuousCell
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Discretization of continuous Schrödinger propagation in operator norm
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


/-- Errors from freezing a path accumulate at most additively
through every prefix of the physical right-endpoint product. -/
theorem prefix_discretization (h : ControlledPath K) (hu : Propagates K U₁ t)
    (ht : 0 ≤ t) (hm : 0 < M) (hn : n ≤ M) :
    ‖U₁ (sampleAt M n) -
      sweep (fun j => HamiltonianEvolution (K (sampleAt M j)) (t/M)) n‖ ≤
      n*(12*t*(1/(M:ℝ))^2) := by
  induction n with
  | zero => simp [sampleAt,sweep,hu.1]
  | succ n ih =>
    let X := HamiltonianEvolution (K (sampleAt M (n+1))) (t/M)
    have hx : X ∈ unitaryGroup (Fin D) ℂ := hamiltonianEvolution_unitary (h.1 _) _
    rw [sweep]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (X*U₁ (sampleAt M n)) _).trans ?_
    rw [← mul_sub,CStarRing.norm_mem_unitary_mul _ hx]
    exact (add_le_add (grid_cell h hu ht hm hn) (ih (by omega))).trans_eq (by push_cast;ring)

/-- Uniform discretization error in operator norm. The path can
depend on the sample count, provided the same control holds. -/
theorem full_discretization (h : ControlledPath K) (hu : Propagates K U₁ t)
    (ht : 0 ≤ t) (hm : 0 < M) :
    ‖U₁ 1-sampled K t M‖ ≤ 12*t/M := by
  have hh := prefix_discretization h hu ht hm le_rfl
  rw [show sampleAt M M = 1 by rw [sampleAt,div_self (by positivity : (M:ℝ) ≠ 0)]] at hh
  refine hh.trans_eq ?_
  have : (M:ℝ) ≠ 0 := by positivity
  field_simp

/-- A short propagator moves by at most four times its duration. -/
theorem short_distance (h : ControlledPath K) (hu : Propagates K U₁ t)
    (ht : 0 ≤ t) :
    ‖U₁ 1-1‖ ≤ 4*t := by
  have hb (s : ℝ) (hs : s ∈ Ico (0:ℝ) 1) :
      ‖speed t • (K s*U₁ s)‖ ≤ 4*t := by
    have hi : s ∈ Icc (0:ℝ) 1 := ⟨hs.1,hs.2.le⟩
    rw [norm_smul,speed_norm ht,CStarRing.norm_mul_mem_unitary _ (hu.unitary h.1 hi),mul_comm]
    exact mul_le_mul_of_nonneg_right (h.2.1 s hi) ht
  have hh := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun s hs => (hu.2 s hs).hasDerivWithinAt) (C := 4*t) hb 1 ⟨zero_le_one,le_rfl⟩
  rwa [hu.1,sub_zero,mul_one] at hh

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
