/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.WeakCuts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Constant edge expansion with high probability at fixed regular degree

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
namespace Boundary
open Regular Forest

variable {V : Type} [Fintype V] [DecidableEq V] {G A : SimpleGraph V} {S T U : Finset V}
variable {i u v w x y : V} {k r n m j s l t L : ℕ} {a b c d h p q ε δ : ℝ}
variable {x₀ Z : ℝ} {N : ℕ → ℝ}


/-- Unnormalized edge expansion in the convention counting each
crossing edge once. -/
def Expands (G : SimpleGraph V) (h : ℝ) :=
  ∀ S : Finset V, 2*S.card ≤ Fintype.card V → h*S.card ≤ cut G S

/-- The constant used for the entire uniform-regular argument. -/
def expansion : ℝ := 1/10000

/-- The expansion constant is strictly positive. -/
theorem expansion_pos : 0 < expansion := by norm_num [expansion]

/-- Any regular sample violating expansion occurs in at least
one of the counted layers. -/
theorem covered (V : Type) [Fintype V] [DecidableEq V] (k : ℕ) :
    ((family V k).filter fun G => ¬Expands G expansion) ⊆
      (Finset.range (Fintype.card V+1)).biUnion (layerBad V k) := by
  intro G hg
  obtain ⟨h,hg⟩ := Finset.mem_filter.mp hg
  unfold Expands at hg
  push Not at hg
  obtain ⟨S,hs,hc⟩ := hg
  have hl : 10000*cut G S < S.card := by
    unfold expansion at hc
    exact_mod_cast (show (10000:ℝ)*cut G S < S.card by linarith)
  refine Finset.mem_biUnion.mpr ⟨S.card,Finset.mem_range.mpr (by omega),?_⟩
  refine Finset.mem_biUnion.mpr ⟨cut G S,Finset.mem_range.mpr (by omega),?_⟩
  exact Finset.mem_biUnion.mpr ⟨S,Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,rfl⟩,
    Finset.mem_filter.mpr ⟨in_stratum.mpr ⟨in_family.mp h,rfl⟩,by omega,hs,hl.le⟩⟩

/-- Finite upper bound under the exact uniform measure on labelled
simple regular graphs. -/
theorem rare (hk : 3 ≤ k) (hn : 200*k^2 ≤ Fintype.card V) :
    (draw V k).real {G | ¬Expands G expansion} ≤ priceSum/Fintype.card V := by
  have hp : 0 < (Fintype.card V:ℝ) := by
    have hu : 0 < k := by omega
    exact_mod_cast lt_of_lt_of_le (by positivity : 0 < 200*k^2) hn
  have hu := Finset.sum_le_sum (s := Finset.range (Fintype.card V+1)) fun s _ =>
    layer_bound hk hn s
  rw [← Finset.mul_sum,← Nat.cast_sum,← Finset.mul_sum] at hu
  apply probability_le (div_nonneg priceSum_nonneg hp.le)
  rw [div_mul_eq_mul_div,le_div_iff₀ hp,mul_comm _ (Fintype.card V:ℝ),mul_comm priceSum]
  rw [Finset.filter_congr_decidable (family V k) (fun G => ¬Expands G expansion)]
  have ht := (Finset.card_le_card (covered V k)).trans Finset.card_biUnion_le
  exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ht) hp.le).trans
    (hu.trans (mul_le_mul_of_nonneg_left (priceSum_le _) (by positivity)))

/-- For each fixed k≥3, the probability of violating the constant
edge expansion bound tends to zero. At inadmissible sizes the measure
is zero and no conditioning on an empty event is used. -/
theorem expansion_law (hk : 3 ≤ k) :
    Tendsto (fun n => (draw (Fin n) k).real {G | ¬Expands G expansion}) atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_
    ((tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop priceSum)
  filter_upwards [eventually_ge_atTop (200*k^2)] with n hn
  simpa using rare (V := Fin n) hk (by simpa using hn)

end Boundary

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
