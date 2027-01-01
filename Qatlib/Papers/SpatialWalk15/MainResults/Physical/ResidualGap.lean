/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.EnergyBand
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The spectral separation in the final paragraph of supplement IV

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
variable {V : Type} [Fintype V] [DecidableEq V] {n k r m : ℕ} {p : unitInterval}
variable {H A B : Matrix V V ℂ} {M : Matrix V V ℝ} {s w x y z u v : EuclideanSpace ℂ V}
variable {a b c d t ε δ η σ : ℝ}

variable {G : SimpleGraph V} [DecidableRel G.Adj]

variable {l i j : V} {D : Finset V}

/-- Signed difference of the two free levels, already in units
of np. In these units the difference in the printed order is negative. -/
theorem Aligned.free_difference (h : Aligned H s v a t b)
    (hx : ‖x‖ = 1) (he : op H x = (c:ℂ) • x) (ho : ⟪v,x⟫_ℂ = 0) :
    |c-a+1| ≤ 6*b := by
  have hf := h.off ho
  rw [he,scale_norm,hx,mul_one,mul_one] at hf
  obtain ⟨hl,hu⟩ := abs_le.mp h.2.2.2.1
  rw [abs_le] at hf ⊢
  constructor <;> linarith

/-- The actual positive gap compares the lowest residual energy to
the second-lowest search energy. The free difference in the quoted
order converges to −1, while this gap converges to +1. -/
def GapComparison (G : SimpleGraph V) [DecidableRel G.Adj] (p : unitInterval) (η : ℝ) :=
  ∃ v a d, Principal (free p G) v a ∧
    BottomEnergy (-(cutTop (free p G) v a)) d ∧
    (∀ (c : ℝ) (x : EuclideanSpace ℂ V), ‖x‖ = 1 → op (free p G) x = (c:ℂ) • x →
      ⟪v,x⟫_ℂ = 0 → |c-a+1| ≤ 6*η ∧ c-a < 0) ∧
    ∀ i : V, let H := graphWalk G i (1/scale (Fintype.card V) p)
             Doublet H η ∧ ∃ z, SecondEnergy H z ∧ |d-z-1| ≤ 12*η ∧ 1/2 ≤ d-z

/-- Quantitative comparison on a single graph, uniform in the target. -/
theorem Aligned.gap_comparison [Nonempty V] (h : Aligned (free p G) (initial V) v a t b)
    (hs : ρ (Fintype.card V)+b ≤ 1/64) : GapComparison G p (ρ (Fintype.card V)+b) := by
  obtain ⟨d,hd,hu⟩ := h.cut_bottom
  have hp := rho_pos (show 0 < Fintype.card V from Fintype.card_pos)
  refine ⟨v,a,d,h.2.1,hd,?_,?_⟩
  · intro c y hy he ho
    have hv := h.free_difference hy he ho
    exact ⟨hv.trans (by linarith),by linarith [(abs_le.mp hv).2]⟩
  intro i
  have hk := search_doublet (G := G) (d := scale (Fintype.card V) p) h.1 hs i
  obtain ⟨z,hz,hv⟩ := hk.second
  refine ⟨hk,z,hz,?_,?_⟩
  · rw [abs_le] at hu hv ⊢
    constructor <;> linarith
  linarith [(abs_le.mp hu).1,(abs_le.mp hv).2]

/-- Under the full lower threshold the pair and the residual bulk
are separated by order one. This conclusion alone does not control
the clock or internal splitting of the pair. -/
theorem supplement_gap {f : ℕ → unitInterval} (h : PaperRange f) :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
      Whp f (fun n G => GapComparison G (f n) (e n)) := by
  let e := fun n => ρ n + radius n (f n)
  have he : Tendsto e atTop (𝓝 0) := by simpa using rho_limit.add h.high.radius_limit
  refine ⟨e,he,h.high.aligned.mono ?_⟩
  filter_upwards [eventually_gt_atTop 0,he.eventually_le_const
    (by norm_num : (0:ℝ)<1/64)] with n hn hu
  rintro G ⟨v,a,q,hv⟩
  have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  simpa only [Fintype.card_fin] using hv.gap_comparison (by rwa [Fintype.card_fin])

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
