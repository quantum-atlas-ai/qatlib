/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.LocalDegrees
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# One simultaneous event for the sparse graph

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
namespace Sparse

variable {m n k : ℕ} {a b c d t x ε δ η σ : ℝ}
variable {G : Sample m} {v y z : EuclideanSpace ℂ (Site m)} {i j : Site m}


/-- The actual free operator in units of np. -/
def bulk (G : Sample m) := free (density m) G

/-- The spectral information used in the sparse obstruction, all on
the same sample. -/
def Controls (G : Sample m) (v : EuclideanSpace ℂ (Site m)) (a t : ℝ) :=
  0 < m ∧ small m ≤ 1/100 ∧
    radius (order m) (density m) ≤ 2*small m^7 ∧
    UniformTop (density m) G v a t ∧
    ∀ i, |valence G i-degree m| ≤ 2*small m^7*degree m

/-- The polynomial error terms can all be taken small on the same tail. -/
theorem radius_small (hm : 0 < m) (hu : small m ≤ 1/100)
    (hr : radius (order m) (density m) ≤ 2*small m^7) :
    radius (order m) (density m) ≤ 1/40 := by
  have hs := small_pos hm
  have he := pow_le_pow_left₀ hs.le hu 7
  linarith

/-- The controls are deduced from the operator and all-coordinate test
without any further random-matrix hypotheses. -/
theorem controls : Likely (fun _ G => ∃ v a t, Controls G v a t) := by
  apply typical.mono
  filter_upwards [eventually_small (by norm_num : (0:ℝ)<1/100),radius_bound,
    order_limit.eventually depth_eventually,spread_bound] with m hm hr hk hb
  obtain ⟨hm,hs,hu⟩ := hm
  have h₀ : Fintype.card (Site m) = order m := Fintype.card_fin _
  have hd : 0 < scale (Fintype.card (Site m)) (density m) := by
    rw [h₀,scale_eq hm]
    exact degree_pos hm
  have hw := radius_small hm hu hr
  have hl : spread (Fintype.card (Site m)) (density m) ≤ 1/8 := by
    rw [h₀]
    linarith [pow_le_pow_left₀ hs.le hu 7]
  intro G hg
  have hG : Typical (density m) (depth (Fintype.card (Site m))) G := by rwa [h₀]
  have hc : 0 < depth (Fintype.card (Site m)) := by rwa [h₀]
  obtain ⟨v,a,t,ha⟩ := hG.leading (by rw [h₀]; exact order_pos hm) hc hd (by rw [h₀]; linarith)
  refine ⟨v,a,t,hm,hu,hr,⟨ha,ha.pointwise hG hc hd hl⟩,?_⟩
  intro i
  have he := hG.degree_bound hc hd i
  rw [h₀,scale_eq hm] at he
  exact he.trans (mul_le_mul_of_nonneg_right hr (degree_pos hm).le)

/-- The actual operator is adjacency divided by the chosen scale. -/
theorem bulk_eq (G : Sample m) (hm : 0 < m) :
    bulk G = scaledGraph G (degree m) := by
  rw [bulk,free,show Fintype.card (Site m) = order m from Fintype.card_fin _,scale_eq hm]

/-- The principal profile in the units of the sparse family. -/
theorem Controls.aligned (h : Controls G v a t) :
    Aligned (bulk G) (initial (Site m)) v a t (radius (order m) (density m)) := by
  simpa only [bulk,Site,Fintype.card_fin] using h.2.2.2.1.1

/-- True local degrees are within a fixed fraction of the mean. -/
theorem Controls.degree_interval (h : Controls G v a t) (i : Site m) :
    (9/10)*degree m ≤ valence G i ∧ valence G i ≤ (11/10)*degree m := by
  have hh := abs_le.mp (h.2.2.2.2 i)
  have hc := (degree_pos h.1).le
  have hu := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (small_pos h.1).le h.2.1 7) hc
  constructor <;> linarith

end Sparse

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
