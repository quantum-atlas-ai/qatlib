/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.FewWitnesses
public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.EnergyDifference
public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.BlindInput
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The zero rate and the entire low-rate interval

We study the Hamiltonian and search guarantees of [ChakrabortyEtAl2016].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.SpatialWalk15.MainResults.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
open MeasureTheory
open SimpleGraph hiding degree
open scoped Classical
namespace Forest
open Common

variable {V : Type} [Fintype V] [DecidableEq V] {i j k v w u z : V}
variable {G A : SimpleGraph V} {r n m R L : ℕ} {p : unitInterval}
variable {a b c d ε δ η σ : ℝ}
open Sparse (degree degree_pos small small_pos small_pow small_limit window)
variable {S D : Finset V} {x y z₀ f g : V → ℝ} {q t B M K C L₀ : ℝ}
variable {E : ℝ}
variable {γ e T : ℝ} {ψ Z : EuclideanSpace ℂ V}


/-- In the low-rate interval the marked state and the uniform mode
remain detuned. The estimate does not use a bound on time. -/
theorem slow_uniform {H : Matrix V V ℂ} {s w : EuclideanSpace ℂ V}
    (h : NearProjector H s (2*η)) (hw : ‖w‖ = 1) (he : ‖⟪s,w⟫_ℂ‖ ≤ η)
    (ha : |a| ≤ 1/4) (T : ℝ) :
    ‖⟪w,walk (plusOracle H a w) T s⟫_ℂ‖ ≤ 16*η := by
  have hp := (norm_nonneg _).trans he
  have hs := h.2.1
  have ht := h.2.2.2 s
  rw [unit_inner hs,one_smul,hs,mul_one] at ht
  have h₁ : ‖op (shifted (plusOracle H a w) 1) w‖ ≤ 3*η := by
    rw [shifted_eval,apply_plus,unit_inner hw,one_smul,Complex.ofReal_one,one_smul,
      add_sub_cancel_right,scale_norm]
    linarith [mul_le_mul ha (h.at_mark hw he) (norm_nonneg _) (by norm_num)]
  have h₂ : ‖op (shifted (plusOracle H a w) a) s‖ ≤ 3*η := by
    rw [shifted_eval,apply_plus,add_sub_right_comm,← smul_sub]
    refine (norm_add_le _ _).trans ?_
    rw [scale_norm,norm_smul,hw,mul_one,← inner_conj_symm w s,Complex.norm_conj]
    linarith [mul_le_mul ha ht (norm_nonneg _) (by norm_num)]
  have hu := detuned_weight (oracle_hermitian h.1 a w) (by rw [hw]; norm_num)
    (by rw [hs]; norm_num) h₁ h₂ T
  have hf : 3/4 ≤ |1-a| := by linarith [le_abs_self (1-a),(abs_le.mp ha).2]
  linarith [mul_le_mul_of_nonneg_right hf (norm_nonneg ⟪w,walk (plusOracle H a w) T s⟫_ℂ)]

/-- From a general input at a tiny rate, the only potentially large
term is the original mark coordinate of that same input. -/
theorem slow_amplitude (h : NearProjector (scaledGraph G d) (initial V) (2*η))
    (hd : 0 < d) (he : ρ (Fintype.card V) ≤ η) (hψ : ‖ψ‖ = 1)
    (ha : |γ*d| ≤ 1/4) (T : ℝ) (i : V) :
    amplitude G γ T ψ i ≤ ‖ψ i‖ + 20*η := by
  have hl : ‖⟪initial V,ket i⟫_ℂ‖ ≤ η := by
    rw [initial_overlap,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (rho_pos (Fintype.card_pos_iff.mpr ⟨i⟩))]
    exact he
  have ht := h.blind (ket_norm i) hψ hl (γ*d) (-T)
  rw [read_ket i ψ] at ht
  have hs := slow_uniform h (ket_norm i) hl ha (-T)
  have hp := (norm_nonneg _).trans hl
  have hh := graphWalk_eq G i d (γ*d)
  rw [mul_div_cancel_right₀ _ hd.ne',Complex.ofReal_neg,Complex.ofReal_one,neg_one_smul] at hh
  unfold amplitude
  change ‖⟪ket i,walk (graphWalk G i γ) T ψ⟫_ℂ‖ ≤ _
  rw [hh,reverse_clock]
  linarith [mul_le_mul_of_nonneg_right ha hp]

end Forest

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
