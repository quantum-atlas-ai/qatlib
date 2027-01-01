/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.RegularEscape
public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.EscapedSites
public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.BlindClock
public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.FewDefects
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# High-probability failure of the specified rate from all common inputs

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
namespace Regular
open Forest Common

variable {V : Type} [Fintype V] [DecidableEq V] {i j u v w x y z : V}
variable {G A : SimpleGraph V} {k r n m R L : ℕ}
variable {a b c d ε δ η σ E B K C M T q : ℝ}
variable {H : Matrix V V ℂ} {ψ χ Z : EuclideanSpace ℂ V} {S F : Finset V}
variable {Y : V → EuclideanSpace ℂ V} {e p t : ℝ}


/-- The regular graph free driver at the specified rate is a contraction. -/
theorem contract (hg : UniformDegree G k) (hk : 0 < k) (v : EuclideanSpace ℂ V) :
    ‖op (driver G (1/k)) v‖ ≤ ‖v‖ := by
  have he : driver G (1/k) = -scaledGraph G k := by
    rw [driver,scaledGraph,one_div,neg_smul]
  rw [he,map_neg,_root_.neg_apply,norm_neg]
  exact scaled_contraction ((uniform_iff _ _).mp hg) hk v

/-- For large orders the current fraction of successful tree roots
is small, uniformly over the common input and measurement time. -/
theorem good_marks (hk : 2 ≤ k) (hc : 0 < C) (he : 0 < ε) (ha : 0 < a) :
    ∃ R : ℕ, ∀ᶠ n : ℕ in atTop, ∀ (G : SimpleGraph (Fin n)) (ψ : EuclideanSpace ℂ (Fin n))
      (T : ℝ), UniformDegree G k → ‖ψ‖ = 1 → 0 ≤ T → T ≤ C*Real.sqrt n →
      tally (fun i => LocalTree G i R ∧ ε ≤ Forest.amplitude G (1/k) T ψ i) < a*n := by
  obtain ⟨d,p,t,b,h⟩ := budgets hc he ha
  have hp := h.scale
  have ht := h.mass
  obtain ⟨R,δ,η,hd,hη,hout⟩ := escape hk (show 0 < (ε/16*t)^2 by positivity)
  let σ := min η (δ*(ε/16*t)/4)
  have hs : 0 < σ := by unfold σ; positivity
  have hv : 4*σ ≤ δ*(ε/16*t) := by
    linarith [show σ ≤ δ*(ε/16*t)/4 from min_le_right _ _]
  have hn := tendsto_natCast_atTop_atTop (R := ℝ)
  have hr := Real.tendsto_sqrt_atTop.comp hn
  refine ⟨R,?_⟩
  filter_upwards [eventually_gt_atTop 0,(hn.const_div_atTop d).eventually_le_const
    (show 0 < (ε/2)^2 by positivity),
    hr.eventually (eventually_ge_atTop (8/(p*ε*σ))),
    hr.eventually (eventually_gt_atTop (8/(δ*(ε/16*t)*a)))] with n hn' hl hu hw
  intro G ψ T hg hψ hT hcT
  rw [tally_filter]
  by_contra! hf
  let S := Finset.univ.filter (fun i => LocalTree G i R ∧ ε ≤ Forest.amplitude G (1/k) T ψ i)
  have hM : Real.sqrt n ^ 2 = n := Real.sq_sqrt (by positivity)
  have hi : 8 ≤ p*ε*σ*Real.sqrt n := by
    rw [mul_comm,← div_le_iff₀ (by positivity)]
    exact hu
  have hj : 8 < δ*(ε/16*t)*a*Real.sqrt n := by
    rw [mul_comm,← div_lt_iff₀ (by positivity)]
    exact hw
  have hgood (i) (hi : i ∈ S) := (Finset.mem_filter.mp hi).2
  exact external_impossible (S := S) h (driver_hermitian G (1/k))
    (contract hg (by omega)) hψ (by positivity) (by rw [Fintype.card_fin,hM]) hT hcT
    hs hd (by rwa [hM]) hi hv hj (by rwa [hM]) (fun i h' => (hgood i h').2)
    (fun i h' _ => hout hg (hgood i h').1 (min_le_left _ _))

omit [DecidableEq V] in
/-- If the set of nontree roots is small, no common state succeeds
on more than twice the bound in the preceding estimate. -/
theorem all_marks (G : SimpleGraph V) (P : V → Prop) (R : ℕ)
    (h : tally (fun i => ¬ LocalTree G i R) < a)
    (g : tally (fun i => LocalTree G i R ∧ P i) < a) : tally P < 2*a := by
  have ht : tally P ≤ tally (fun i => ¬ LocalTree G i R) +
      tally (fun i => LocalTree G i R ∧ P i) := by
    refine le_trans (tally_mono ?_) (tally_or _ _)
    intro i hi
    by_cases hs : LocalTree G i R
    · exact Or.inr ⟨hs,hi⟩
    exact Or.inl hs
  linarith

end Regular

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
