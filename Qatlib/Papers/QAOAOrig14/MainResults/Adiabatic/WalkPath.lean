/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Adiabatic.Network
public import Qatlib.Papers.QAOAOrig14.MainResults.Adiabatic.Readout
public import Qatlib.Papers.QAOAOrig14.MainResults.Independent.Endpoints
public import Qatlib.Papers.QAOAOrig14.MainResults.Independent.Connected

@[expose] public section

/-!
# The two simple segments for independent sets

Walk in the register of legal strings only. The empty set is the unique
maximizer of the negative cost, and the connected walk controls all
interior times of the two-stage schedule.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults.Adiabatic

open scoped InnerProductSpace Topology
open Filter Set Metric

open Matrix
open scoped Matrix.Norms.L2Operator

namespace LegalWalk

open Independent
open Qatlib.Papers.SwitchAdiab12.MainResults.Evolution (U)

variable {V : Type} [Fintype V] (G : SimpleGraph V)

/-- The walk has a real nonnegative matrix with strictly positive entries
on the edges of the connected legal-state graph. -/
theorem walk_weights (i j : Legal G) :
    ∃ w : ℝ, 0 ≤ w ∧ mixer G i j = (w:ℂ) ∧ ((walkGraph G).Adj i j → 0 < w) := by
  by_cases h : (walkGraph G).Adj i j
  · exact ⟨1,zero_le_one,by rw [(move_iff G i j).mp h,Complex.ofReal_one],
      fun _ => zero_lt_one⟩
  · refine ⟨0,le_rfl,?_,fun h' => False.elim (h h')⟩
    change ¬ distance G i j = 1 at h
    simp [mixer,h]

/-- The initial Hamiltonian is the score table of negative cardinality. -/
theorem negative_driver : -driver G = table (fun i => -cost G i) := by
  ext i j
  by_cases h : i = j <;> simp [driver,table,h]

/-- Self-adjointness of the first endpoint. -/
theorem initial_self : IsSelfAdjoint (op (-driver G)) := by
  rw [negative_driver]
  exact table_self _

/-- Simplicity of the first endpoint follows from uniqueness of the empty set. -/
theorem initial_simple : SimpleTop (op (-driver G)) := by
  rw [negative_driver]
  apply simple_table _ (Independent.empty G)
  intro j hj
  rw [(cost_zero_iff G _).mpr rfl,neg_lt_neg_iff]
  exact lt_of_le_of_ne (cost_range G j).1 (Ne.symm (mt (cost_zero_iff G j).mp hj))

/-- The first run has a simple top on the full closed segment, including
the midpoint of the physical evolution. -/
theorem first_simple (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
    SimpleTop (line (op (-driver G)) (op (mixer G)) s) := by
  rcases hs.1.eq_or_lt with h|h
  · rw [← h,(endpoints _ _).1]
    exact initial_simple G
  rw [line_op,negative_driver,add_comm]
  exact simple_mix (mixer_hermitian G) (walk_connected G) (walk_weights G)
    (fun i => -cost G i) h (1-s)

/-- The second run has a simple top until the final cost Hamiltonian. -/
theorem second_simple (s : ℝ) (hs : s ∈ Ico (0 : ℝ) 1) :
    SimpleTop (line (op (mixer G)) (op (driver G)) s) := by
  rw [line_op]
  exact simple_mix (mixer_hermitian G) (walk_connected G) (walk_weights G)
    (cost G) (sub_pos.mpr hs.2) s

/-- The two schedules are exactly (46) and (47), each run for half the
physical time. Both formulas hold at the joining instant. -/
theorem path_halves {τ : ℝ} (hτ : 0 < τ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    op (path G (2*τ) (s*τ)) = line (op (-driver G)) (op (mixer G)) s ∧
    op (path G (2*τ) ((1+s)*τ)) = line (op (mixer G)) (op (driver G)) s := by
  obtain ⟨hl,hr⟩ := hs
  rw [equation46 G (by nlinarith : s*τ ≤ 2*τ/2),
    equation47 G (by positivity : 0 < 2*τ) (by nlinarith : 2*τ/2 ≤ (1+s)*τ),
    line_op,line_op,show 2*(s*τ)/(2*τ) = s by field_simp,
    show 2*((1+s)*τ)/(2*τ) = 1+s by field_simp]
  rw [show 2-(1+s) = 1-s by ring,add_sub_cancel_left]
  exact ⟨rfl,rfl⟩

end LegalWalk

end Qatlib.Papers.QAOAOrig14.MainResults.Adiabatic
