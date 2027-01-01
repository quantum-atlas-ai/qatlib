/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical.Congestion
public import Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical.TransitionGap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The canonical-path spectral gap with and without the Markov energy scale

Adiabatic optimization without local minima, after Jarret and Jordan,
arXiv:1405.7552v2.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical

open Matrix Filter Set Qatlib.Papers.AdiabNoLocMin14.MainResults
open Qatlib.Papers.UnstrRandom10.MainResults Qatlib.Papers.UnstrRandom10.MainResults.Physical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {W u v w f g ψ : V → ℝ} {a b c d E F s t : ℝ} {x y z : V}


namespace Canonical

open SimpleGraph

variable [Nontrivial V] (Γ : Routes G)

/-- Maximum load κ′ in (61). The added nonedges have zero load. -/
def kappa (ψ : V → ℝ) := Finset.univ.sup' Finset.univ_nonempty (load Γ ψ)

omit [DecidableRel G.Adj] in
/-- Every edge load is at most the maximum. -/
theorem load_le (ψ : V → ℝ) (e : V × V) : load Γ ψ e ≤ kappa Γ ψ :=
  Finset.le_sup' (load Γ ψ) (Finset.mem_univ e)

/-- For doubly counted endpoint pairs, the tighter constant 2 holds. -/
theorem doubled (he : IsEigenstate G W ψ E) (hp : ∀ i, 0 < ψ i)
    (hn : ∑ i, ψ i^2 = 1) (ha : 0 ≤ a) (hb : ∀ e, load Γ ψ e ≤ a) :
    2 ≤ a*separation G W := by
  obtain ⟨u,hu,hm,ht⟩ := second_direction G W ψ
  have h := compare Γ hp hn hu hb
  rw [reweighted he hp,lowest_of_pos he hp] at h
  apply le_of_mul_le_mul_right _ hm
  rw [mul_assoc]
  exact h.trans (mul_le_mul_of_nonneg_left ht ha)

/-- Equations (60) and (61), without a shift or any assumption on mixing. -/
theorem equation_60 (he : IsEigenstate G W ψ E) (hp : ∀ i, 0 < ψ i)
    (hn : ∑ i, ψ i^2 = 1) :
    0 < kappa Γ ψ ∧ 1/kappa Γ ψ ≤ separation G W := by
  have ha : 0 ≤ kappa Γ ψ := by
    obtain ⟨i,j,_⟩ := exists_pair_ne V
    exact le_trans (Finset.sum_nonneg fun p _ => via_nonneg Γ hp (i,i) p)
      (load_le Γ ψ (i,i))
  have ht := doubled Γ he hp hn ha (load_le Γ ψ)
  have hb : 0 < kappa Γ ψ := ha.lt_of_ne fun e => by rw [← e,zero_mul] at ht; norm_num at ht
  exact ⟨hb,(div_le_iff₀ hb).mpr (by linarith)⟩

/-- Multiplication by −E converts the geometric path resistance into the walk resistance. -/
def walkResistance (W ψ : V → ℝ) (E : ℝ) (p : G.Walk x y) :=
  tally p (fun e => (walkFlux G W ψ E e.1 e.2)⁻¹)

omit [Nontrivial V] in
/-- On all occupied edges, the conversion of equation (59) holds term by term. -/
theorem walk_length (W ψ : V → ℝ) (E : ℝ) (p : G.Walk x y) :
    walkResistance W ψ E p = -E*resistance ψ p := by
  rw [walkResistance,resistance,tally,tally,← mul_div_assoc,Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun e _ => ?_
  split
  · rename_i h
    have ha := p.adj_of_mem_edges h
    rw [walkFlux_cut G ha.ne,ite_eq_left ha,inv_div,div_eq_mul_inv,inv_neg]
    ring
  · exact (mul_zero _).symm

/-- Maximum weighted load κ using the original Q-based length. -/
def walkKappa (W ψ : V → ℝ) (E : ℝ) :=
  Finset.univ.sup' Finset.univ_nonempty (fun e : V × V =>
    ∑ p : V × V, if s(e.1,e.2) ∈ (Γ.go p.1 p.2).edges then
      ψ p.1^2 * ψ p.2^2 * walkResistance W ψ E (Γ.go p.1 p.2) else 0)

/-- The factor −E cancels between the algebraic gap and the path resistance. -/
theorem equation_59 (W ψ : V → ℝ) (hE : E < 0) :
    walkKappa Γ W ψ E = -E*kappa Γ ψ := by
  let L := fun e : V × V => ∑ p : V × V, if s(e.1,e.2) ∈ (Γ.go p.1 p.2).edges then
      ψ p.1^2 * ψ p.2^2 * walkResistance W ψ E (Γ.go p.1 p.2) else 0
  have he (e : V × V) : L e = -E*load Γ ψ e := by
    unfold L load
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [via,traffic,walk_length]
    split <;> ring
  apply le_antisymm
  · apply (Finset.sup'_le_iff _ _).mpr
    intro e _
    exact (he e).le.trans (mul_le_mul_of_nonneg_left (load_le Γ ψ e) (neg_pos.mpr hE).le)
  obtain ⟨e,he',heq⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (load Γ ψ)
  unfold kappa
  rw [heq,← he e]
  exact Finset.le_sup' L he'

end Canonical

end Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical
