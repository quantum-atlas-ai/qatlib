/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.LogNeighborhood
public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.BoundedPath
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Twice differentiable principal generators without a postulated smooth logarithm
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


/-- Unitary paths in a neighborhood of the identity have a smooth
principal generator if they are smooth themselves. The pointwise
principal-phase condition chooses the same inverse at nearby points. -/
theorem effective_c2_at {r : ℝ}
    {L : Matrix (Fin D) (Fin D) ℂ → Matrix (Fin D) (Fin D) ℂ}
    (hl : ∀ X, ‖X‖ < r → L (NormedSpace.exp X) = X ∧
      ContDiffAt ℝ 2 L (NormedSpace.exp X))
    (hδ : 0 < δ) (he : ∀ u, Effective (U₁ u) (K u) δ)
    (hc : ContDiffAt ℝ 2 U₁ s) (hn : 4*‖U₁ s - 1‖ < r) :
    ContDiffAt ℝ 2 K s := by
  have hr (u : ℝ) (hu : 4*‖U₁ u-1‖ < r) :
      L (U₁ u) = speed δ • K u ∧ ContDiffAt ℝ 2 L (U₁ u) := by
    have ha := (le_div_iff₀ hδ).mp ((he u).norm_le hδ)
    have hh : ‖speed δ • K u‖ < r := by
      rw [norm_smul,speed_norm hδ.le,mul_comm]
      exact lt_of_le_of_lt ha hu
    have hx : NormedSpace.exp (speed δ • K u) = U₁ u := (he u).2.1
    simpa only [hx] using hl _ hh
  have hd := ((hr s hn).2.comp s hc).const_smul (speed δ)⁻¹
  have hh : ContinuousAt (fun u => 4*‖U₁ u-1‖) s :=
    continuousAt_const.mul (hc.continuousAt.sub continuousAt_const).norm
  apply hd.congr_of_eventuallyEq
  filter_upwards [hh.eventually (gt_mem_nhds hn)] with u hu
  have hz : speed δ ≠ 0 := norm_pos_iff.mp (by rw [speed_norm hδ.le];exact hδ)
  rw [Function.comp_apply,(hr u hu).1,inv_smul_smul₀ hz]

/-- A positive duration radius, uniform over all Hermitian contractions
in the fixed dimension, suffices for a twice continuously differentiable
principal path on the full closed interpolation interval. -/
theorem effective_c2 (D : ℕ) :
    ∃ r > (0:ℝ), ∀ (F G : Matrix (Fin D) (Fin D) ℂ), F.IsHermitian → G.IsHermitian →
      ‖F‖ ≤ 1 → ‖G‖ ≤ 1 → ∀ δ : ℝ, 0 < δ → δ < r →
      ∃ K : ℝ → Matrix (Fin D) (Fin D) ℂ, (∀ u, (K u).IsHermitian) ∧
        EffectivePath F G δ K ∧ ∀ s ∈ Icc (0:ℝ) 1, ContDiffAt ℝ 2 K s := by
  obtain ⟨r,L,hr,hl⟩ := exp_neighborhood D
  refine ⟨r/4,by positivity,?_⟩
  intro F G hf hg ha hb δ hδ h'
  choose K he using fun u => effective_exists (pulse_unitary hf hg δ (δ*u)) hδ
  refine ⟨K,fun u => (he u).1,fun u _ => he u,?_⟩
  intro s hs
  apply effective_c2_at hl hδ he (pulse_c2 F G δ s)
  linarith only [h',(cell_distances hf hg ha hb hδ.le hs.1 hs.2).2]

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
