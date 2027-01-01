/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Ring.Readout
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Approximation arbitrarily close to one

For every positive tolerance, choose one depth and one physical
angle vector before specifying the graph. On all rings in range,
the probability guarantee uses only that depth and the desired
confidence to determine the repetition count.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults.Ring

open Optimization Sampling
open Qatlib.Papers.QAOADepthCut22.MainResults.Circuit

private theorem threshold {p : ℕ} {ε : ℝ} (hε : 1/((p:ℝ)+1) ≤ ε)
    {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [G.LocallyFinite] [Fintype G.edgeSet] (hd : G.IsRegularOfDegree 2) (hc : G.Connected)
    (hn : 2*p+2 ≤ Fintype.card V) :
    best (Graph.instanceOf G) * (1-ε) ≤ Fintype.card V * (1 - 1/((p:ℝ)+1)) := by
  have hv : (1:ℝ) ≤ Fintype.card V := by exact_mod_cast (by omega : 1 ≤ Fintype.card V)
  have hb : best (Graph.instanceOf G) ∈ Set.Icc (0:ℝ) (Fintype.card V) := by
    rw [best_eq hd hc]
    split <;> constructor <;> linarith
  exact (mul_le_mul_of_nonneg_left (sub_le_sub_left hε 1) hb.1).trans
    (mul_le_mul_of_nonneg_right hb.2 (sub_nonneg.mpr (by
      rw [div_le_one (by positivity)]; exact le_add_of_nonneg_left (Nat.cast_nonneg _))))

/-- The same angles work on every sufficiently long ring. Repeating
at least (2p+3) log s times yields a (1−ε) approximation to the
true classical optimum with probability at least 1−1/s. -/
theorem near_one {ε : ℝ} (hε : 0 < ε) :
    ∃ p : ℕ, 0 < p ∧ ∃ a ∈ box p,
      ∀ {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
        [G.LocallyFinite] [Fintype G.edgeSet], G.IsRegularOfDegree 2 → G.Connected →
        2*p+2 ≤ Fintype.card V → ∀ {s : ℝ}, 0 < s → ∀ {r : ℕ},
        Real.log s * (2*(p:ℝ)+3) ≤ r →
        1 - 1/s ≤ (law (Graph.instanceOf G) a.1 a.2).probEvent
          (fun ω : Fin r → V → Bool => ∃ i,
            best (Graph.instanceOf G) * (1-ε) ≤ cut G.edgeFinset (ω i)) := by
  obtain ⟨p,hp⟩ := exists_nat_gt (1/ε)
  have hp' : 0 < p := by exact_mod_cast (lt_trans (by positivity : (0:ℝ) < 1/ε) hp)
  have h : 1/((p:ℝ)+1) ≤ ε := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [(div_lt_iff₀ hε).mp hp,hε]
  obtain ⟨a,ha,he⟩ := path_attained hp'
  refine ⟨p,hp',a,ha,?_⟩
  intro V _ _ G _ _ hd hc hn s hs r hr
  refine (size_free hd hc hn (a := a) he hs hr).trans ?_
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro ω hω
    obtain ⟨i,hi⟩ := (Finset.mem_filter.mp hω).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,i,(threshold h hd hc hn).trans hi⟩
  · exact fun _ _ _ => Finset.prod_nonneg fun _ _ => (law (Graph.instanceOf G) a.1 a.2).nonneg _

end Qatlib.Papers.QAOAOrig14.MainResults.Ring
