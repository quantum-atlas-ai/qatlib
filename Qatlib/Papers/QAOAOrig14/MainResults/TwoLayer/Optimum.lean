/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.TwoLayer.Readout
public import Qatlib.Papers.QAOAOrig14.MainResults.Optimization.Maximum

@[expose] public section

/-!
# The exact four-angle optimization problem in Figure (36)

The finite tree response attains its maximum on the original angular
box. Keep the real optimum separate from the displayed decimal.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults

open Qatlib.Papers.QAOADepthCut22.MainResults.Circuit
open Matrix

namespace TwoLayer

open Filter Topology
open Qatlib.Papers.QAOADepthCut22.MainResults

variable {V : Type} [DecidableEq V] {G : SimpleGraph V}

open Graph Optimization
open scoped Matrix.Norms.L2Operator

variable [Fintype V] {p : ℕ}

/-- Measuring any marked edge in a fixed-cost experiment gives an
expectation in the unit interval. -/
theorem value_range (β γ : Fin p → ℝ) (E : Finset (Sym2 V)) (e : Sym2 V) :
    (value β γ E e).re ∈ Set.Icc (0 : ℝ) 1 := by
  rw [value,expectation_born,Complex.re_sum]
  simp only [← Complex.ofReal_mul,Complex.ofReal_re]
  refine ⟨Finset.sum_nonneg (fun x _ =>
    mul_nonneg (probability_nonneg _ _ _ _) (score_range e x).1),?_⟩
  exact (Finset.sum_le_sum (s := Finset.univ) fun x _ =>
    mul_le_of_le_one_right (probability_nonneg β γ (cut E) x) (score_range e x).2).trans_eq
    (probability_total _ _ _)

/-- Same interval for one edge in the input graph. -/
theorem edge_range [Fintype G.edgeSet] (β γ : Fin p → ℝ) (e : Sym2 V) :
    edgeScore G β γ e ∈ Set.Icc (0 : ℝ) 1 := by
  rw [← edge_expect,← Complex.ofReal_re ((distribution β γ G).expect _),
    Graph.read]
  have h := value_range β γ G.edgeFinset e
  rw [value,heisenberg] at h
  exact h

/-- The marked readout varies continuously with all circuit angles. -/
theorem value_continuous (E : Finset (Sym2 V)) (e : Sym2 V) :
    Continuous (fun a : Angles p => (value a.1 a.2 E e).re) := by
  let f : Matrix (V → Bool) (V → Bool) ℂ →L[ℝ] ℂ := LinearMap.toContinuousLinearMap
    { toFun := fun A => star (plus V) ⬝ᵥ (A *ᵥ plus V)
      map_add' := by intros; rw [Matrix.add_mulVec,dotProduct_add]
      map_smul' := by intros; rw [Matrix.smul_mulVec,dotProduct_smul]; rfl }
  have hc : Continuous (fun a : Angles p => circuit p a.1 a.2 (cut E)) :=
    (Sensitivity.circuit_diff (cut E) differentiable_fst differentiable_snd).continuous
  have hd := (hc.star.mul (continuous_const (y := driver (score e)))).mul hc
  simp only [value,heisenberg]
  exact Complex.continuous_re.comp (f.continuous.comp hd)

/-- The true maximized response, without decimal rounding. -/
def optimum := sSup ((fun a : Angles 2 => response a.1 a.2) '' box 2)

/-- The optimum on the fourteen-site tree is attained by real angles. -/
theorem optimum_attained :
    IsGreatest ((fun a : Angles 2 => response a.1 a.2) '' box 2) optimum := by
  let f := fun a : Angles 2 => response a.1 a.2
  have hc : Continuous f := value_continuous _ _
  obtain ⟨a,ha,hm⟩ := (isCompact_Icc : IsCompact (box 2)).exists_isMaxOn
    ⟨0,zero_in_box⟩ hc.continuousOn
  have h : IsGreatest (f '' box 2) (f a) := by
    refine ⟨⟨a,ha,rfl⟩,?_⟩
    rintro _ ⟨b,hb,rfl⟩
    exact hm hb
  change IsGreatest (f '' box 2) (sSup (f '' box 2))
  rw [h.csSup_eq]
  exact h

/-- Every feasible setting yields a lower bound on the optimized response. -/
theorem le_optimum {a : Angles 2} (ha : a ∈ box 2) : response a.1 a.2 ≤ optimum :=
  optimum_attained.2 ⟨a,ha,rfl⟩

end TwoLayer

end Qatlib.Papers.QAOAOrig14.MainResults
