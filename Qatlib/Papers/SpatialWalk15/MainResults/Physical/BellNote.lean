/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.BellBlock
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Uniform control of the antisymmetric channel in note 23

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

/-- Relative errors in the two degrees bound the imbalance. -/
theorem Adequate.difference (h : Adequate G d b) (i j : V) :
    |d⁻¹*(valence G i - valence G j)| ≤ 2*b := by
  rw [abs_mul,abs_of_pos (inv_pos.mpr h.1),inv_mul_le_iff₀ h.1]
  have hi := abs_le.mp (h.2.2.2.2 i).1
  have hj := abs_le.mp (h.2.2.2.2 j).1
  rw [abs_le]
  constructor <;> linarith

/-- The antisymmetric entry is already small compared with the
single-vertex amplitude, uniformly over choices of receivers. -/
theorem Adequate.dark (h : Adequate G d b) (ht : Triple G l i j)
    (hn : 3 < Fintype.card V) :
    ‖⟪outside {l,i,j},op (bellMatrix G l i j d) (antisymmetric i j)⟫_ℂ‖ ≤
      ρ (Fintype.card V - 3)*(2*b) := by
  have hw : 0 < valence G l := (half_pos h.1).trans_le (h.2.2.2.2 l).2.1
  have hu := rho_pos (show 0 < Fintype.card V - 3 by omega)
  have he := rho_pos (by decide : 0 < 2)
  rw [ht.dark h.1 hw,Complex.norm_real,Real.norm_eq_abs,mul_assoc _ (-d⁻¹),neg_mul,
    abs_mul,abs_neg,abs_of_pos (mul_pos he hu)]
  have hs := h.difference i j
  exact mul_le_mul (mul_le_of_le_one_left hu.le (rho_le (by decide : 0 < 2)))
    hs (abs_nonneg _) hu.le

/-- Under the entire high-degree hypothesis on the random graph the
entry in question vanishes, even after division by the one-site scale.
The diagonal in that channel equals −1 on exactly the same event. -/
theorem note_twenty_three {f : ℕ → unitInterval} (h : HighDegree f) :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
      Whp f (fun n G => ∀ l i j, Triple G l i j →
        let H := bellMatrix G l i j (scale n (f n))
        let z := antisymmetric i j
        ⟪z,op H z⟫_ℂ = -1 ∧
        ‖⟪outside {l,i,j},op H z⟫_ℂ‖ ≤ ρ (n-3)*e n) := by
  refine ⟨fun n => 2 * sizeError n (f n),?_,h.adequate.mono ?_⟩
  · simpa using h.size_limit.const_mul 2
  filter_upwards [eventually_gt_atTop 3] with n hn
  intro G hg l i j ht
  refine ⟨(ht.channels hg.1).2.2.2.2.1,?_⟩
  simpa only [Fintype.card_fin] using hg.dark ht (by rwa [Fintype.card_fin])

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
