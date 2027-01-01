/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.ContinuousSamples
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The relative discretization estimate and the common endpoint condition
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


/-- Equation (34) on the two actual products. Continuous
solutions satisfy the Schrödinger equation. The effective
path exponentiates to the split pulse, and the tracked lines
share their endpoints. Both conditions of (33) are required
only with relative error at most one. -/
theorem relative_bound {V₁ : ℝ → Matrix (Fin D) (Fin D) ℂ} {θ : ℝ → ℝ}
    (hf : F.IsHermitian) (hg : G.IsHermitian) (ht : 0 < t) (hm : 0 < M)
    (hc : ContinuousOn η (Icc (0:ℝ) 1))
    (hs : ∀ s ∈ Icc (0:ℝ) 1, 0 < η s ∧
      EnergyGap (drive_hermitian hf hg s).eigenvalues {i} (η s))
    (hk : ∀ s, (K s).IsHermitian) (hp : EffectivePath F G (t/M) K)
    (hr : SmoothGap hk j K₁ K₂ θ)
    (h₀ : line hk j 0 = level hf i) (h₁ : line hk j 1 = level hg i)
    (hu : Propagates (drive F G) U₁ t) (hv : Propagates K V₁ t)
    (hd : Discretized (U₁ 1) (idealSweep F G t M) (level hf i) (level hg i))
    (he : Discretized (V₁ 1) (sampled K t M) (level hf i) (level hg i)) :
    totalTrotterError (idealSweep F G t M) (splitSweep F G t M) (level hf i) ≤
      8*(pathBudget t (fun _ => G-F) (fun _ => 0) η + pathBudget t K₁ K₂ θ) := by
  obtain ⟨hi,hf'⟩ := drive_lines hf hg i
  have ha := sampled_continuous (drive_hermitian hf hg) (drive_regular hf hg hc hs)
    ht hu (B := idealSweep F G t M) (by rw [hi,hf'];exact hd)
  have hb := sampled_continuous hk hr ht hv (B := sampled K t M) (by rw [h₀,h₁];exact he)
  rw [hi,hf'] at ha
  rw [h₀,h₁,hp.samples hm] at hb
  rw [mul_add]
  exact (proposition1_triangle _ _ _ (level hg i)).trans (add_le_add ha hb)

/-- For a short pulse the endpoint condition in the
continuous comparison follows from the matrices themselves.
It is enough to track the same ordered rank on both paths. -/
theorem effective_lines (hf : F.IsHermitian) (hg : G.IsHermitian)
    (ht : 0 < t) (hm : 0 < M) (hk : ∀ s, (K s).IsHermitian)
    (hp : EffectivePath F G (t/M) K) (hs : ShortPulse F G (t/M)) (i : Fin D) :
    line hk i 0 = level hf i ∧ line hk i 1 = level hg i := by
  have hδ : 0 < t/M := by positivity
  have he (n : ℕ) (hn : n ≤ M) : K (sampleAt M n) = sampleGenerator hf hg hδ M n := by
    have ha : Effective (splitStep F G (t/M) M n) (K (sampleAt M n)) (t/M) :=
      hp _ (sample_interval hm hn)
    have hb := sample_effective hf hg hδ M n
    exact inverse_equal ha.1 hb.1 hδ (ha.quarter hδ (hs.split hδ hf hg hm hn))
      (hb.quarter hδ (hs.split hδ hf hg hm hn)) (ha.2.1.trans hb.2.1.symm)
  obtain ⟨h₀,h₁⟩ := split_levels hf hg hδ hs hm i
  have ha := he 0 (Nat.zero_le _)
  have hb := he M le_rfl
  simp only [sampleAt,Nat.cast_zero,zero_div,div_self (by positivity : (M:ℝ) ≠ 0)] at ha hb
  exact ⟨(level_agrees _ _ ha i).trans h₀,(level_agrees _ _ hb i).trans h₁⟩

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
