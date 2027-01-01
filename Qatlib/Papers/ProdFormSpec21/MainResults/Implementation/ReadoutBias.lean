/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Implementation.ReadoutMatched
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Quadratic angular bias for the two-probability readout on the product circuit

Product-formula estimates for the spectral setting of [ProdFormSpec21],
arXiv:2102.12655v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.ProdFormSpec21.MainResults.Implementation

open Qatlib.Papers.ProdFormSpec21.MainResults
open Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Concepts.TrotterFormula.LieStrang
open Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder InnerProductSpace Classical
variable {D N n m k L : ℕ} {s t x y h δ ε gap E : ℝ}
variable {F G A B : Matrix (Fin D) (Fin D) ℂ}
variable {i l : Fin D}
variable {e : OrthonormalBasis (Fin D) ℂ (EuclideanSpace ℂ (Fin D))}
variable {v : EuclideanSpace ℂ (Fin D)} {u : Fin D → ℝ}
variable {σ : Fin D ≃ (Fin (n+1) → Bool)} {j : Fin (n+1)}


namespace Readout

open PhaseCircuit
variable {U V P Q : Matrix (Fin D) (Fin D) ℂ}
variable {p q a b : ℂ} {w : EuclideanSpace ℂ (Fin D)}
variable {f : OrthonormalBasis (Fin D) ℂ (EuclideanSpace ℂ (Fin D))}
variable {r : Fin D → ℝ} {z : ℝ} {xs : List (Matrix (Fin D) (Fin D) ℂ)}
variable {α β γ η ξ : ℂ}
variable {v₀ v₁ w₀ w₁ r₀ r₁ : EuclideanSpace ℂ (Fin D)}
variable {j k₀ k₁ : Fin D}


/-- The coefficient separates phase variation from the weight of the other lines. -/
def coefficient (xs : List (Matrix (Fin D) (Fin D) ℂ)) (gap t : ℝ) :=
  512*(budget xs/gap)^2 +
    |t| * (64*mass xs*budget xs+32*(budget xs)^2/gap)

/-- Appendix G with both mismatch terms and both energy shifts retained. The
measured pair is nonzero for every repetition count, including at quadrature. -/
theorem bias (hl : HermitianLayers xs) (hδ : 0 < δ)
    (hm : δ*mass xs ≤ 1/10) (he : Energies xs.sum e u) (hg : 0 < gap)
    (hij : i ≠ j) (hi : EnergyGap u {i} gap) (hj : EnergyGap u {j} gap)
    (hb : δ*budget xs ≤ gap/16)
    (hc : Cancels xs (e i)) (hd : Cancels xs (e j)) (L : ℕ) :
    let t := (L:ℝ)*δ
    let a := signal (productStep δ xs ^ L) (e i) (e j)
    a ≠ 0 ∧ |(a*phase (-(t*(u j-u i)))).arg| ≤ δ^2*coefficient xs gap t := by
  obtain ⟨F,hf⟩ := effective_exists (product_step_unitary δ xs hl) hδ
  have hp : ‖xs.sum-F‖ ≤ δ*budget xs := by
    rw [norm_sub_rev]
    exact generator_difference hl hδ hm hf
  have hu : δ*budget xs ≤ gap/4 := by linarith only [hg,hb]
  have hr := hermitian_basis hf.1
  obtain ⟨k,hk,_⟩ := Spectral.matched he hr hg hi (hp.trans hu)
  obtain ⟨l,hl',_⟩ := Spectral.matched he hr hg hj (hp.trans hu)
  have h₁ := matched_bound hl hδ hm he hg hi hu hf hr hc hk
  have h₂ := matched_bound hl hδ hm he hg hj hu hf hr hd hl'
  let t := (L:ℝ)*δ
  have ht := true_angle hf.1 he hr hg hij hi hj hk hl' (hp.trans hb) t
  have hx := pow_le_pow_left₀ (by positivity : 0 ≤ ‖xs.sum-F‖/gap)
    (div_le_div_of_nonneg_right hp hg.le) 2
  dsimp only
  rw [← hf.2.1,pf_evolution_pow]
  refine ⟨ht.1,ht.2.trans ?_⟩
  change 4*(128*(‖xs.sum-F‖/gap)^2+|t| * _) ≤ δ^2*coefficient xs gap t
  unfold coefficient
  have hy := mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (abs_nonneg t)
  simp only [div_eq_mul_inv] at hx hy ⊢
  linarith only [hx,hy]

/-- At a fixed positive base time, the unwrapped local energy-difference
bias has a second-order estimate which includes the state error term. -/
theorem gap_bias (hl : HermitianLayers xs) (hδ : 0 < δ)
    (hm : δ*mass xs ≤ 1/10) (he : Energies xs.sum e u) (hg : 0 < gap)
    (hij : i ≠ j) (hi : EnergyGap u {i} gap) (hj : EnergyGap u {j} gap)
    (hb : δ*budget xs ≤ gap/16) (hc : Cancels xs (e i)) (hd : Cancels xs (e j))
    (ht : 0 < t) (htL : (L:ℝ)*δ=t) :
    let a := signal (productStep δ xs ^ L) (e i) (e j)
    |(a*phase (-(t*(u j-u i)))).arg / t| ≤ δ^2*(coefficient xs gap t/t) := by
  have hh := (bias hl hδ hm he hg hij hi hj hb hc hd L).2
  rw [htL] at hh
  dsimp only
  rw [abs_div,abs_of_pos ht,← mul_div_assoc]
  exact div_le_div_of_nonneg_right hh ht.le

end Readout

end Qatlib.Papers.ProdFormSpec21.MainResults.Implementation
