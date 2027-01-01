/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.RealResidual
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Converting a common physical energy witness to real layer data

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


/-- Uniform rescaling outside the range of tiny hopping rates.
The potential can have either sign. -/
theorem rescale_rate (hm : 0 < m) (hw : widthAt m ≤ 1/2)
    (hγ : 1/4 ≤ |γ*degree m|) :
    ∃ B K : ℝ, 0 < B ∧ B^2 = degree m ∧ K*γ = 1/B ∧
      |K| * widthAt m^2 ≤ 4 ∧ |K| * resolution m ≤ widthAt m^4 := by
  let B := (m:ℝ)^8
  have hb : 0 < B := by unfold B; positivity
  have hd : B^2 = degree m := by unfold B degree; rw [← pow_mul]
  have hn : γ ≠ 0 := fun hz => by rw [hz,zero_mul,abs_zero] at hγ; norm_num at hγ
  let K := 1/(γ*B)
  have hk : K*γ = 1/B := by unfold K; field_simp
  have hp : |K| * |γ*degree m| = B := by
    rw [← abs_mul,← mul_assoc,hk,← hd,one_div,sq,inv_mul_cancel_left₀ hb.ne',abs_of_pos hb]
  have hl : |K| ≤ 4*B := by
    linarith [mul_le_mul_of_nonneg_left hγ (abs_nonneg K)]
  have hu : B*widthAt m^2 ≤ 1 := by
    rw [widthAt,← pow_mul,small_pow,one_div,← div_eq_mul_inv,div_le_one (by positivity)]
    exact pow_le_pow_right₀ (by exact_mod_cast hm : 1 ≤ (m:ℝ)) (by decide : 8 ≤ 6*2)
  have ht : |K| * widthAt m^2 ≤ 4 := by
    linarith [mul_le_mul_of_nonneg_right hl (sq_nonneg (widthAt m))]
  refine ⟨B,K,hb,hd,hk,ht,?_⟩
  have hf : resolution m = widthAt m^2 * widthAt m^2 * widthAt m^4 := by
    rw [widthAt,resolution,← pow_add,← pow_add,← pow_mul]
  have hs : 4*widthAt m^2 ≤ 1 := by
    nlinarith [tolerance_pos hm]
  rw [hf,← mul_assoc,← mul_assoc]
  refine mul_le_of_le_one_left (by positivity) ?_
  exact (mul_le_mul_of_nonneg_right ht (sq_nonneg _)).trans hs

/-- Extract a real approximate eigenvector on a good tree ball
without altering the model, energy center or vertex. -/
theorem to_compatible {G : Sample m} {i : Site m} (hg : Ready m G a)
    (ht : LocalTree G i (reach m)) (hb : 0 < B) (hd : B^2 = degree m)
    (hk : K*γ = 1/B) (hy : |K| * resolution m ≤ widthAt m^4)
    (hu : 6*widthAt m*reach m ≤ 1)
    (hl : Localized (driver G γ) i e (resolution m) c) :
    Compatible m G B (-e*K) K c i := by
  obtain ⟨Z,⟨hz,hr⟩,hx⟩ := hl
  let u := op (shifted (driver G γ-mark i) e) Z
  refine ⟨(fun v => (Z v).re),(fun v => K*(u v).re),?_,hx⟩
  refine ⟨⟨hb,by rw [hd]; exact hg.localData,ht,hu⟩,(real_norm Z).trans hz,?_,
    rescaled_equation hk G i e Z⟩
  exact (mass_mul (abs_nonneg K) (fun _ _ => le_rfl) (fun v => (u v).re)).trans
    ((mul_le_mul_of_nonneg_left ((real_norm u).trans hr) (abs_nonneg K)).trans hy)

end Forest

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
