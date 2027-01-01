/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.UniformDraw
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Most vertices of a uniform regular graph have tree neighborhoods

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


/-- Total number of root defects by summing the count for each label. -/
theorem double_count (V : Type) [Fintype V] [DecidableEq V] (k R : ℕ) :
    ∑ G ∈ family V k, tally (fun i => ¬ LocalTree G i R) =
      ∑ i : V, ((defective k i R).card:ℝ) := by
  unfold tally
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [LocalTree,not_not]
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
  rfl

/-- A first-moment bound using labelled counts, allowing the sample
space to be empty at inadmissible orders. -/
theorem few_defects (hk : 0 < k) (ha : 0 < a) (hb : 0 < b)
    (hn : 0 < Fintype.card V) (hl : guardSize k R < Fintype.card V)
    (hr : recordSize k R ≤ a*b*(Fintype.card V-guardSize k R)) :
    (draw V k).real {G | a*Fintype.card V ≤ tally (fun i => ¬ LocalTree G i R)} ≤ b := by
  have hd (i : V) :
      ((defective k i R).card:ℝ) ≤ (family V k).card*(a*b) := by
    apply le_of_mul_le_mul_right _ (sub_pos.mpr hl)
    rw [mul_assoc _ (a*b)]
    exact (defective_bound hk i R).trans (mul_le_mul_of_nonneg_left hr (by positivity))
  have ht := Finset.sum_le_sum (s := Finset.univ) fun i _ => hd i
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← double_count] at ht
  let P (G : SimpleGraph V) := a*Fintype.card V ≤ tally (fun i => ¬ LocalTree G i R)
  have hh (G : SimpleGraph V) (hG : G ∈ (family V k).filter P) :
      a*Fintype.card V ≤ tally (fun i => ¬ LocalTree G i R) := (Finset.mem_filter.mp hG).2
  have hs := (Finset.sum_le_sum hh).trans
    ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset P (family V k))
      (fun _ _ _ => tally_nonneg _)).trans ht)
  rw [Finset.sum_const,nsmul_eq_mul] at hs
  apply probability_le hb.le
  exact le_of_mul_le_mul_right (hs.trans_eq (by ring)) (by positivity)

/-- Uniform random regular graphs have only a vanishing proportion
of bad roots at any fixed radius. -/
theorem local_law (hk : 0 < k) (ha : 0 < a) (R : ℕ) :
    Tendsto (fun n : ℕ => (draw (Fin n) k).real
      {G | a*(n:ℝ) ≤ tally (fun i => ¬ LocalTree G i R)}) atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun b hb => Eventually.of_forall
    fun _ => hb.trans_le measureReal_nonneg,?_⟩
  intro b hb
  have hp := half_pos hb
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [eventually_gt_atTop 0,ht.eventually (eventually_gt_atTop (guardSize k R)),
    ht.eventually (eventually_ge_atTop (guardSize k R+recordSize k R/(a*(b/2))))]
    with n hn hl hu
  have hd : recordSize k R ≤ a*(b/2)*((n:ℝ)-guardSize k R) := by
    rw [mul_comm,← div_le_iff₀ (by positivity)]
    linarith
  refine lt_of_le_of_lt ?_ (half_lt_self hb)
  simpa using few_defects (V := Fin n) hk ha hp (by simpa using hn)
    (by simpa using hl : guardSize k R < Fintype.card (Fin n)) (by simpa using hd)

end Regular

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
