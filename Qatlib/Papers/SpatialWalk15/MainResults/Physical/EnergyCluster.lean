/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.DifferentMarks
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Concentration of successful targets in a common energy interval

We study the Hamiltonian and search guarantees of [ChakrabortyEtAl2016].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.SpatialWalk15.MainResults.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
open MeasureTheory SimpleGraph
open scoped Classical
namespace Common

variable {V : Type} [Fintype V] [DecidableEq V] {i j k : V} {n m : ℕ}
variable {H A B : Matrix V V ℂ} {x y z s w u v : EuclideanSpace ℂ V}
variable {a b c d t r p q T C K L M R ε δ η σ Δ : ℝ}
open intervalIntegral
variable {E f : V → ℝ} {S D : Finset V}
variable {Y : V → EuclideanSpace ℂ V}

/-- A uniform bound on the number of close energy pairs yields an
upper bound on the total absolute Gram mass. -/
theorem gram_upper (hh : H.IsHermitian)
    (hy : ∀ i ∈ S, Mode (H-mark i) (E i) σ (Y i))
    (hd : 0 ≤ Δ) (hm : 0 ≤ M) (hn : (Fintype.card V:ℝ) ≤ M^2)
    (hb : ∀ a, ((around E S a Δ).card:ℝ) ≤ b) :
    Δ*gramMass Y S ≤ (S.card:ℝ)*(b*Δ + S.card*(2*σ) + 2*M) := by
  have hu : ∑ i ∈ S, ∑ j ∈ S, (if |E i-E j| ≤ Δ then Δ else 0) ≤ (S.card:ℝ)*(b*Δ) := by
    refine le_trans (b := ∑ _i ∈ S, b*Δ) ?_ (by rw [Finset.sum_const,nsmul_eq_mul])
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (hb (E i)) hd
  have hc : ∑ i ∈ S, ∑ j ∈ S, ‖Y i j‖ ≤ S.card*M := by
    refine le_trans (b := ∑ _i ∈ S, M) ?_ (by rw [Finset.sum_const,nsmul_eq_mul])
    exact Finset.sum_le_sum fun i hi => coordinates_le (hy i hi).1 _ hm hn
  have hf : ∑ i ∈ S, ∑ j ∈ S, ‖Y j i‖ ≤ S.card*M := by rwa [Finset.sum_comm]
  rw [gramMass]
  simp only [Finset.mul_sum]
  refine le_trans (Finset.sum_le_sum (s := S) fun i hi => Finset.sum_le_sum (s := S)
    (fun j hj => charged_product hh (hy i hi) (hy j hj) hd)) ?_
  simp only [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul]
  linarith

/-- Witnesses on many sites overlapping either of two common inputs
force a cluster. The width and minimum size are explicit. -/
theorem gram_cluster (hh : H.IsHermitian) (hs : ‖s‖ = 1) (hx : ‖x‖ = 1)
    (hy : ∀ i ∈ S, Mode (H-mark i) (E i) σ (Y i))
    (hco : ∀ i ∈ S, q ≤ ‖⟪Y i,s⟫_ℂ‖ ∨ q ≤ ‖⟪Y i,x⟫_ℂ‖)
    (hq : 0 ≤ q) (hd : 0 ≤ Δ) (hm : 0 ≤ M) (hn : (Fintype.card V:ℝ) ≤ M^2)
    (hp : 0 < (S.card:ℝ))
    (hr : 4*(b*Δ+S.card*(2*σ)+2*M) < Δ*S.card*q^4) :
    ∃ a, b < ((around E S a Δ).card:ℝ) := by
  by_contra! hf
  have hu := gram_upper hh hy hd hm hn hf
  have hl := mul_le_mul_of_nonneg_left (gram_two hs hx hq (fun i hi => (hy i hi).1) hco) hd
  linarith [mul_lt_mul_of_pos_left hr hp]

/-- A small center displacement enlarges the energy residual by at
most that amount. -/
theorem Mode.shift (h : Mode H a σ y) (he : |b-a| ≤ Δ) : Mode H b (σ+Δ) y := by
  have hx : op (shifted H b) y =
      op (shifted H a) y - ((b-a:ℝ):ℂ) • y := by
    rw [shifted_eval,shifted_eval,Complex.ofReal_sub,sub_smul]
    abel
  refine ⟨h.1,?_⟩
  rw [hx]
  refine (norm_sub_le _ _).trans (add_le_add h.2 ?_)
  rw [scale_norm]
  exact (mul_le_of_le_one_right (abs_nonneg _) h.1).trans he

/-- All sites of the cluster have a large local amplitude and an
approximate mode at one and the same energy. -/
theorem local_cluster (hh : H.IsHermitian) (hs : ‖s‖ = 1)
    (h : ∀ i ∈ S, ∃ a, Localized H i a σ (q^2) ∧ Coherent H s i T a σ q)
    (hq : 0 ≤ q) (hd : 0 ≤ Δ) (hm : 0 ≤ M) (hn : (Fintype.card V:ℝ) ≤ M^2)
    (hp : 0 < (S.card:ℝ))
    (hr : 4*(b*Δ+S.card*(2*σ)+2*M) < Δ*S.card*q^4) :
    ∃ (a : ℝ) (D : Finset V), D ⊆ S ∧ b < D.card ∧
      ∀ i ∈ D, Localized H i a (σ+Δ) (q^2) := by
  have hw (i : V) (hi : i ∈ S) : ∃ a y, Localized H i a σ (q^2) ∧
      Mode (H-mark i) a σ y ∧ (q ≤ ‖⟪y,s⟫_ℂ‖ ∨ q ≤ ‖⟪y,walk H T s⟫_ℂ‖) := by
    obtain ⟨a,ha,y,hy,hx⟩ := h i hi
    exact ⟨a,y,ha,hy,hx⟩
  choose! E Y hf hg hk using hw
  obtain ⟨a,ha⟩ := gram_cluster hh hs ((walk_norm hh _ _).trans hs) hg hk hq hd hm hn hp hr
  refine ⟨a,around E S a Δ,Finset.filter_subset _ _,ha,?_⟩
  intro i hi
  obtain ⟨hi',he⟩ := Finset.mem_filter.mp hi
  obtain ⟨z,hz,hu⟩ := hf i hi'
  exact ⟨z,hz.shift he,hu⟩

end Common

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
