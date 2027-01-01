/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.ContinuousBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Matching the continuous comparison to both physical sampled products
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


/-- The right-endpoint product of any continuous path,
with instantaneous exponentials at duration t/M. -/
def sampled (K : ℝ → Matrix (Fin D) (Fin D) ℂ) (t : ℝ) (M : ℕ) :=
  sweep (fun n => HamiltonianEvolution (K (sampleAt M n)) (t/M)) M

/-- A principal effective path for the exact two-pulse
matrix in equation (26). -/
def EffectivePath (F G : Matrix (Fin D) (Fin D) ℂ) (δ : ℝ)
    (K : ℝ → Matrix (Fin D) (Fin D) ℂ) :=
  ∀ s ∈ Icc (0:ℝ) 1, Effective (pulse F G δ (δ*s)) (K s) δ

/-- Each matrix in the sampled effective path is exactly
the split physical pulse. Equality persists after ordered
multiplication, on all data inputs. -/
theorem EffectivePath.samples (h : EffectivePath F G (t/M) K) (hm : 0 < M) :
    sampled K t M = splitSweep F G t M := by
  suffices hs : ∀ n ≤ M, sweep (fun k => HamiltonianEvolution (K (sampleAt M k)) (t/M)) n =
      sweep (splitStep F G (t/M) M) n from hs M le_rfl
  intro n hn
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sweep,sweep,ih (by omega)]
    exact congrArg (fun A => A*sweep (splitStep F G (t/M) M) n)
      (h _ (sample_interval hm hn)).2.1

/-- The affine path has constant derivative and vanishing
second derivative. The only separate spectral assumption
here is the physical energy gap. -/
theorem drive_regular (hf : F.IsHermitian) (hg : G.IsHermitian)
    (hc : ContinuousOn η (Icc (0:ℝ) 1))
    (hs : ∀ s ∈ Icc (0:ℝ) 1, 0 < η s ∧
      EnergyGap (drive_hermitian hf hg s).eigenvalues {i} (η s)) :
    SmoothGap (drive_hermitian hf hg) i (fun _ => G-F) (fun _ => 0) η := by
  refine ⟨hc,continuousOn_const,fun s h => ⟨?_,hasDerivAt_const _ _,hs s h⟩⟩
  simpa only [one_smul] using! ((hasDerivAt_id' s).smul_const (G-F)).const_add F

/-- The lines of the continuous affine interpolation
specialize to the prescribed initial and final spectral
projectors. -/
theorem drive_lines (hf : F.IsHermitian) (hg : G.IsHermitian) (i : Fin D) :
    line (drive_hermitian hf hg) i 0 = level hf i ∧
    line (drive_hermitian hf hg) i 1 = level hg i := by
  exact ⟨level_agrees _ _ (show drive F G 0 = F by simp [drive]) i,
    level_agrees _ _ (show drive F G 1 = G by simp [drive]) i⟩

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
