/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.SpinGap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Uniform control of the continuous interpolations underlying both sweeps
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


/-- A generator in the unit interval with a uniform norm and
Lipschitz bound. The constants suffice for both paths in the
fixed-time test and are independent of the grid. -/
def ControlledPath (K : ℝ → Matrix (Fin D) (Fin D) ℂ) :=
  (∀ s, (K s).IsHermitian) ∧
    (∀ s ∈ Icc (0:ℝ) 1, ‖K s‖ ≤ 4) ∧
    ∀ s ∈ Icc (0:ℝ) 1, ∀ u ∈ Icc (0:ℝ) 1, s ≤ u → ‖K u - K s‖ ≤ 12*(u-s)

/-- The ordinary drive between any Hermitian contractions
satisfies the grid-independent bounds. -/
theorem drive_control (hf : F.IsHermitian) (hg : G.IsHermitian)
    (ha : ‖F‖ ≤ 1) (hb : ‖G‖ ≤ 1) : ControlledPath (drive F G) := by
  refine ⟨drive_hermitian hf hg,?_,?_⟩
  · intro s hs
    rw [drive_weights]
    exact (norm_add_le _ _).trans ((weighted_norms ha hb hs.1 hs.2).trans (by norm_num))
  intro s _ t _ hst
  rw [drive,drive,add_sub_add_left_eq_sub,← sub_smul,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr hst),mul_comm]
  exact mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans
    (show ‖G‖+‖F‖ ≤ 12 by linarith only [ha,hb])) (sub_nonneg.mpr hst)

/-- Control of every principal effective path for short pulses
follows from the inverse exponential estimate and the pulse
variation bound, uniformly in the pulse duration. -/
theorem effective_control (hf : F.IsHermitian) (hg : G.IsHermitian)
    (ha : ‖F‖ ≤ 1) (hb : ‖G‖ ≤ 1) (hδ : 0 < δ) (h' : δ ≤ 1/256)
    (hk : ∀ s, (K s).IsHermitian) (he : EffectivePath F G δ K) :
    ControlledPath K := by
  have hn (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) : ‖K s‖ ≤ 4 :=
    (short_effective hf hg ha hb hδ h' hs.1 hs.2 (he s hs)).1
  have hq (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) : δ*‖K s‖ ≤ 5/12 := by
    linarith only [h',mul_le_mul_of_nonneg_left (hn s hs) hδ.le]
  refine ⟨hk,hn,?_⟩
  intro s hs u hu hsu
  have h := inverse_lipschitz (hk u) (hk s) hδ (hq u hu) (hq s hs)
  rw [(he u hu).2.1,(he s hs).2.1] at h
  have hd := mul_nonneg hδ.le (sub_nonneg.mpr hsu)
  have hv := pulse_first hf hg δ (δ*s) hd
  rw [show δ*s+δ*(u-s) = δ*u by ring] at hv
  have hx := mul_le_mul_of_nonneg_left ((norm_sub_le F G).trans (add_le_add ha hb)) hd
  apply le_of_mul_le_mul_left _ hδ
  linarith only [h,hv,hx]

/-- The principal generators exist simultaneously over the
whole real parameter line. Only [0,1] is used by the sweeps. -/
theorem effective_path_exists (hf : F.IsHermitian) (hg : G.IsHermitian) (hδ : 0 < δ) :
    ∃ K : ℝ → Matrix (Fin D) (Fin D) ℂ, (∀ s, (K s).IsHermitian) ∧ EffectivePath F G δ K := by
  choose K hK using fun s => effective_exists (pulse_unitary hf hg δ (δ*s)) hδ
  exact ⟨K,fun s => (hK s).1,fun s _ => hK s⟩

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
