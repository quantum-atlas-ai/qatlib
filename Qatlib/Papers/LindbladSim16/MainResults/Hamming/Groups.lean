/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Hamming.Linear
public import Qatlib.Papers.LindbladSim16.MainResults.Syndrome.Digits

@[expose] public section

/-!
# All group counts in linear total cost
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Hamming

open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.Wires (Net Signals)
open Qatlib.Papers.LindbladSim16.MainResults.Boolean (Digits Has Constants available)

variable {I J K : Type} {d n k b : ℕ} {A B : Signals I}
  {x y : I → ℕ} {p : I → Bool}

open Qatlib.Papers.LindbladSim16.MainResults.Syndrome (active count)

variable [Fintype J] [DecidableEq K]

private def members (f : J → K) (k : K) := Finset.univ.filter (fun j => f j = k)

private theorem count_weight (f : J → K) (z : I → J → Bool) (r : K × Bool) (i : I) :
    weight (members f r.1) (fun j i => decide (z i j = r.2)) i = count f (z i) r := by
  have he : (members f r.1).filter (fun j => z i j = r.2) =
      Finset.univ.filter (fun j => (f j,z i j) = r) := by
    ext j
    simp [members,Prod.ext_iff]
  rw [count,←he,weight,Finset.card_filter]
  exact Finset.sum_congr rfl fun j _ => by by_cases h : z i j = r.2 <;> simp [h]

private theorem per_group (hc : Constants A) (f : J → K) (z : I → J → Bool)
    (hz : ∀ j, (fun i => z i j) ∈ A) (hj : Fintype.card J ≤ 2^d) (r : K × Bool) :
    ∃ B, Net A B (25*(members f r.1).card) ∧
      Digits B (d+1) (fun i => count f (z i) r) := by
  let S := members f r.1
  let t := fun j i => decide (z i j = r.2)
  let U := ⋃ j : ↥S, ({t j.val} : Signals I)
  have hU : Net A U (Fintype.card ↥S * 1) := Net.all
    (fun j : ↥S => {t j.val}) (fun j => (available (hz j.val)).unary
      (fun b => decide (b = r.2)))
  have ht (j : J) (hj : j ∈ S) : t j ∈ A ∪ U :=
    .inr (Set.mem_iUnion.mpr ⟨⟨j,hj⟩,rfl⟩)
  obtain ⟨B,hB,hb⟩ := linear (hc.mono Set.subset_union_left)
    S t ((Finset.card_le_univ _).trans hj) ht
  refine ⟨B,(hU.chain hB).increase ?_,?_⟩
  · rw [Fintype.card_coe]
    change _ ≤ 25*S.card
    omega
  · have he : weight S t = fun i => count f (z i) r := funext (count_weight f z r)
    exact he ▸ hb

/-- The known partition is wired once. Each parity enters exactly
two counters, one for each possible value of the bit. -/
theorem groups [Fintype K] (hc : Constants A) (f : J → K) (z : I → J → Bool)
    (hz : ∀ j, (fun i => z i j) ∈ A) (hj : Fintype.card J ≤ 2^d) :
    ∃ B, Net A B (50*Fintype.card J) ∧
      ∀ r : Syndrome.Slot K (d+1), (fun i => active f (z i) r) ∈ B := by
  choose U hU hu using per_group hc f z hz hj
  have he : (∑ k, (members f k).card) = Fintype.card J := by
    simpa [members] using Finset.sum_fiberwise Finset.univ f (fun _ => (1:ℕ))
  have hp : (∑ r : K × Bool, 25*(members f r.1).card) = 50*Fintype.card J := by
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_bool,smul_eq_mul,
      ←Finset.mul_sum,he]
    ring
  rw [←hp]
  refine ⟨_,combine U _ hU,fun r => ?_⟩
  exact Set.mem_iUnion.mpr ⟨r.1,(hu r.1).2 r.2.val r.2.isLt⟩

end Qatlib.Papers.LindbladSim16.MainResults.Hamming
