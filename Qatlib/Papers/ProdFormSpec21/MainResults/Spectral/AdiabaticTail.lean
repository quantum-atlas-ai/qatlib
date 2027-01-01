/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.AdiabaticConditions
public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.SpinMesh
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The two continuous and two sampled evolutions on every sufficiently fine grid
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
open Qatlib.Foundations.PureStateMath.QubitPauli

/-- Every sufficiently fine mesh has both relative distortions
bounded by 1/M, both smooth spectral paths and both actual
propagators. The first propagator works for the entire tail. -/
theorem adiabatic_tail (hf : F.IsHermitian) (hg : G.IsHermitian)
    (ha : ‖F‖ ≤ 1) (hb : ‖G‖ ≤ 1) (ht : 0 < t) (h' : t ≤ 1/256)
    (hx : 32*t ≤ ‖level hf i - level hg i‖) (hl : 0 < gap) (hd : gap ≤ ‖F-G‖)
    (hs : ∀ s ∈ Icc (0:ℝ) 1, EnergyGap (drive_hermitian hf hg s).eigenvalues {i} (2*gap)) :
    ∃ U L, 2 ≤ L ∧ ∀ M ≥ L, AdiabaticConditions hf hg U t M i gap := by
  have h := drive_control hf hg ha hb
  obtain ⟨U,hu⟩ := h.propagator ht.le h'
  obtain ⟨N,hN,hK⟩ := smooth_tail hf hg ha hb ht
  obtain ⟨J,hJ⟩ := exists_nat_gt (12*t/gap)
  refine ⟨U,N+J,by omega,?_⟩
  intro M hm
  have hM : 0 < M := by omega
  have hM' : (1:ℝ) ≤ M := by exact_mod_cast hM
  have hδ : 0 < t/M := by positivity
  have hδ' := (div_le_self ht.le hM').trans h'
  have hv : 12*(t/M) ≤ gap := by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity),mul_comm gap]
    exact (div_le_iff₀ hl).mp (hJ.le.trans (by exact_mod_cast (show J ≤ M by omega)))
  have hp : ‖level hf i‖ ≤ 1 := region_contracts _ _
  have hc := contraction_cutoff ha hb ht h' hM
  refine ⟨ht,hM,hl,hd,hc,drive_regular hf hg continuousOn_const ?_,hu,
    duration_relative h hu ht hM hp hx,?_⟩
  · exact fun s hs' => ⟨hl,fun j hj k hk =>
      le_trans (by linarith only [hl] : gap ≤ 2*gap) (hs s hs' j hj k hk)⟩
  obtain ⟨K,hk,he,hr⟩ := hK M (by omega)
  have hv' := effective_control hf hg ha hb hδ hδ' hk he
  obtain ⟨V,hV,hd'⟩ := relative_flow hv' ht h' hM hp hx
  obtain ⟨hi,hj⟩ := effective_lines hf hg ht hM hk he (short_pulse hM hc) i
  refine ⟨K,V,hk,he,smooth_derivatives hk hr hl ?_,hi,hj,hV,he.samples hM,?_⟩
  · exact fun s hs' => transfer_drive_gap hf hg ha hb hδ hδ' hs' hv (he s hs') (hs s hs')
  rwa [he.samples hM] at hd'

/-- Both the ordinary and principal split-path adiabatic hypotheses
are nonvacuous for the same Z to X example at each sufficiently
fine mesh, for either ordered rank. -/
theorem spin_tail (hz : pauliZ.IsHermitian) (hx : pauliX.IsHermitian)
    (ht : 0 < t) (h' : t ≤ 1/256) (hl : 0 < gap) (hg : gap ≤ 1/2) (i : Fin 2) :
    ∃ U L, 2 ≤ L ∧ ∀ M ≥ L, AdiabaticConditions hz hx U t M i gap := by
  refine adiabatic_tail hz hx (l2_norm_unitary_le_one QubitPauli.pauliZ_unitary)
    (l2_norm_unitary_le_one QubitPauli.pauliX_unitary) ht h' ?_ hl ?_ ?_
  · linarith only [h',spin_lines hz hx i i]
  · linarith only [hg,spin_distance.1]
  exact fun s _ j hj k hk => le_trans (by linarith only [hg] : 2*gap ≤ 1)
    (spin_gap hz hx i s j hj k hk)

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
