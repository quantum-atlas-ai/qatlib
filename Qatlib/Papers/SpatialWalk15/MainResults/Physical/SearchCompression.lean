/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.ActualEntries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Quadratic accuracy on a graph with controlled free operator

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

/-- The graph supplies all the hypotheses of the compression estimates. -/
theorem measured_data (h : NearProjector (scaledGraph G d) (initial V) b)
    (hn : 1 < Fintype.card V) (i : V) :
    CompressionData (offPlane G i d) (ket i) (outside {i}) (measuredRate G i d)
      (measuredShift G i d) (b+4*ρ (Fintype.card V)) := by
  have hc : 0 < ({i} : Finset V)ᶜ.card := by rw [singleton_card]; omega
  have hu := outside_norm hc
  have he : ⟪ket i,outside {i}⟫_ℂ = 0 := by rw [read_ket,outside_zero (by simp)]
  have hv : ⟪outside {i},ket i⟫_ℂ = 0 := by rw [← inner_conj_symm,he,map_zero]
  have hf := h.recenter hu (outside_one i hn)
  rw [show b+2*(2*ρ (Fintype.card V)) = b+4*ρ (Fintype.card V) by ring] at hf
  refine ⟨h.1.sub (target_hermitian _),hf.2.2.1,hf.remainder_bound,
    ket_norm _,hu,he,?_,?_,?_⟩
  · rw [offPlane,remainder,map_sub,_root_.sub_apply,apply_target,hv,zero_smul,sub_zero,
      read_site,(graph_support G d).diagonal]
  · rw [offPlane,remainder,map_sub,_root_.sub_apply,apply_target,unit_inner hu,one_smul,
      inner_sub_right,he,sub_zero,measured_cross]
  rw [offPlane,remainder,map_sub,_root_.sub_apply,apply_target,unit_inner hu,one_smul,
    inner_sub_right,unit_inner hu,measured_diagonal]
  push_cast
  ring

/-- Positive coupling to every target under the same event as before. -/
theorem Adequate.measured_pos (h : Adequate G d b) (hn : 1 < Fintype.card V) (i : V) :
    0 < measuredRate G i d := by
  have hp := rho_pos (show 0 < Fintype.card V - 1 by omega)
  exact mul_pos (mul_pos hp (inv_pos.mpr h.1)) ((half_pos h.1).trans_le (h.2.2.2.2 i).2.1)

/-- The two measured predictions have quadratic spectral error and
the corresponding time-dependent trajectory error. -/
def Measured (G : SimpleGraph V) [DecidableRel G.Adj] (i : V) (d b : ℝ) :=
  let g := measuredRate G i d
  let c := measuredShift G i d
  let r := halfGap g c
  let H := graphWalk G i (1/d)
  0 < g ∧
  LevelWithin H (-1+c-r) (8*b^2) ∧ LevelWithin H (-1+c+r) (8*b^2) ∧
  ∀ t : ℝ, 0 ≤ t →
    |hit G i (1/d) t - (g/r)^2 * Real.sin (r*t)^2| ≤
      2*(2*ρ (Fintype.card V)+3*b+8*t*b^2)

/-- A finite deterministic comparison for the original Hamiltonian. -/
theorem Adequate.measure (h : Adequate G d b) (hn : 1 < Fintype.card V)
    (hb : b+4*ρ (Fintype.card V) ≤ 1/2) (i : V) :
    Measured G i d (b+4*ρ (Fintype.card V)) := by
  have : Nonempty V := ⟨i⟩
  have he := h.measured_pos hn i
  have hu := measured_data h.2.2.1 hn i
  obtain ⟨hl,hr⟩ := hu.levels he hb
  rw [← measured_matrix] at hl hr
  refine ⟨he,hl,hr,?_⟩
  intro t ht
  rw [hit,← read_ket,measured_matrix]
  exact hu.curve he (initial_norm (by omega)) (outside_one i hn) ht

/-- Throughout the paper's range, all vertices obey these estimates
with high probability. The time factor in the trajectory bound is retained. -/
theorem measured_search {f : ℕ → unitInterval} (h : PaperRange f) :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
      Whp f (fun n G => ∀ i : Fin n, Measured G i (scale n (f n)) (e n)) := by
  let e := fun n => sizeError n (f n)+4*ρ n
  have he : Tendsto e atTop (𝓝 0) := by
    simpa using h.high.size_limit.add (rho_limit.const_mul 4)
  refine ⟨e,he,h.high.adequate.mono ?_⟩
  filter_upwards [he.eventually_le_const (by norm_num : (0:ℝ)<1/2),
    eventually_gt_atTop 1] with n hl hn
  intro G hg i
  simpa only [Fintype.card_fin] using hg.measure (by rwa [Fintype.card_fin])
    (by rwa [Fintype.card_fin]) i

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
