/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.Occupation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Selecting sites with little unmarked occupation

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


/-- Trimming a finite set at a threshold controlled by the sum over
the entire domain, keeping at least half of the original set. -/
theorem trim {V : Type} [Fintype V] (S : Finset V) (f : V → ℝ)
    (hf : ∀ i, 0 ≤ f i) (hp : 0 < p)
    (hs : 2*(∑ i, f i) ≤ p*(S.card:ℝ)) :
    ∃ D : Finset V, D ⊆ S ∧ (S.card:ℝ) ≤ 2*D.card ∧ ∀ i ∈ D, f i ≤ p := by
  classical
  let D := S.filter (fun i => f i ≤ p)
  let E := S.filter (fun i => ¬ f i ≤ p)
  have he : E.card + D.card = S.card := by
    rw [add_comm]
    exact Finset.card_filter_add_card_filter_not (s := S) _
  have hu (i : V) (hi : i ∈ E) : p ≤ f i := (lt_of_not_ge (Finset.mem_filter.mp hi).2).le
  have hv := (Finset.sum_le_sum hu).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ E) (fun i _ _ => hf i))
  rw [Finset.sum_const,nsmul_eq_mul] at hv
  refine ⟨D,Finset.filter_subset _ _,?_,fun _ h => (Finset.mem_filter.mp h).2⟩
  apply le_of_mul_le_mul_left _ hp
  have hh : (E.card:ℝ)+D.card = S.card := by exact_mod_cast he
  linarith [congrArg (fun z => p*z) hh]

/-- Selection using the time scale M, later taken as the square root of the
vertex count. D is the fixed occupation budget independent of the order. -/
theorem light_sites (hh : H.IsHermitian) (hs : ‖s‖ = 1) (ht : 0 ≤ T)
    (hm : 0 < M) (hc : T ≤ C*M)
    (hd : 0 < d) (he : 0 < ε) (hu : d/M^2 ≤ (ε/2)^2)
    (S : Finset V) (hb : 2*(C+1)*M^2 ≤ d*(S.card:ℝ)) :
    ∃ D : Finset V, D ⊆ S ∧ (S.card:ℝ) ≤ 2*D.card ∧ ∀ i ∈ D,
      occupation H s i T ≤ d/M ∧ ‖⟪ket i,walk H T s⟫_ℂ‖ ≤ ε/2 := by
  let f (i : V) := occupation H s i T / M + ‖⟪ket i,walk H T s⟫_ℂ‖^2
  have h₀ (i : V) : 0 ≤ f i :=
    add_nonneg (div_nonneg (occupation_nonneg H s i ht) hm.le) (sq_nonneg _)
  have hv : 2*(∑ i, f i) ≤ d/M^2*(S.card:ℝ) := by
    unfold f
    rw [Finset.sum_add_distrib,← Finset.sum_div,occupation_total hh hs,free_mass hh hs,
      div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    have hx := (div_le_iff₀ hm).mpr hc
    exact le_trans (mul_le_mul_of_nonneg_right (by linarith : 2*(T/M+1) ≤ 2*(C+1))
      (sq_nonneg M)) hb
  obtain ⟨D,hD,hn,hk⟩ := trim S f h₀ (by positivity) hv
  refine ⟨D,hD,hn,?_⟩
  intro i hi
  have hi' := hk i hi
  unfold f at hi'
  have hp := occupation_nonneg H s i ht
  constructor
  · have hq := (le_add_of_nonneg_right (sq_nonneg _)).trans hi'
    field_simp at hq ⊢
    exact hq
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    ((le_add_of_nonneg_left (div_nonneg hp hm.le)).trans (hi'.trans hu))

/-- A large marked amplitude at a light site requires an amplitude
change of at least half that size. -/
theorem light_change (h : ε ≤ ‖⟪ket i,walk (H-mark i) T s⟫_ℂ‖)
    (he : ‖⟪ket i,walk H T s⟫_ℂ‖ ≤ ε/2) : ε/2 ≤ ‖changeAt H i s (ket i) T‖ := by
  rw [changeAt,inner_sub_right]
  linarith [norm_le_norm_sub_add ⟪ket i,walk (H-mark i) T s⟫_ℂ ⟪ket i,walk H T s⟫_ℂ]

end Common

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
