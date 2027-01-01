/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOACSP16.MainResults.UniformArity.Envelope
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exact probability generating function of the active count

For incident clauses that meet only at the marked variable,
their auxiliary sets are disjoint. Expanding the product reduces
independence to counts of prescribed bits on the disjoint unions.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults.Holes

open Greedy PredicateFour.Typicality

variable {V : Type} [DecidableEq V] {m h : ℕ} (B : Fin m → Finset V)

/-- Those labels for which every auxiliary site is frozen. -/
def frozen (S : Finset (Fin m)) (r : V → Bool) :=
  S.filter fun i => matchOn (B i) (fun _ => false) r

/-- Indicator product for a list of prescribed auxiliary rows. -/
theorem all_rows (T : Finset (Fin m)) (r : V → Bool) :
    (∏ i ∈ T, row (B i) (fun _ => false) r) =
      row (T.biUnion B) (fun _ => false) r := by
  by_cases h : matchOn (T.biUnion B) (fun _ => false) r
  · rw [row,ite_eq_left h]
    refine Finset.prod_eq_one fun i hi => ?_
    exact ite_eq_left (fun v hv => h v (Finset.mem_biUnion.mpr ⟨i,hi,hv⟩))
  have hh : ∃ i ∈ T, ¬ matchOn (B i) (fun _ => false) r := by
    by_contra! hn
    apply h
    intro v hv
    obtain ⟨i,hi,hv⟩ := Finset.mem_biUnion.mp hv
    exact hn i hi _ hv
  obtain ⟨i,hi,hn⟩ := hh
  rw [show row (T.biUnion B) (fun _ => false) r = 0 from ite_eq_right h]
  exact Finset.prod_eq_zero hi (ite_eq_right hn)

omit [DecidableEq V] in
/-- Generating polynomial before averaging. -/
theorem generating (S : Finset (Fin m)) (c : ℝ) (r : V → Bool) :
    c^(frozen B S r).card =
      ∑ T ∈ S.powerset, (c-1)^T.card * ∏ i ∈ T, row (B i) (fun _ => false) r := by
  have he (i : Fin m) :
      (if matchOn (B i) (fun _ => false) r then c else 1) =
        1+(c-1)*row (B i) (fun _ => false) r := by
    unfold row
    split <;> ring
  rw [← Finset.prod_const,frozen,Finset.prod_filter]
  simp only [he,Finset.prod_one_add,Finset.prod_mul_distrib,Finset.prod_const]

variable [Fintype V]

/-- Exact average for every real moment parameter c. -/
theorem mask_moment (S : Finset (Fin m)) (hw : ∀ i ∈ S, (B i).card = h)
    (hd : (S : Set (Fin m)).PairwiseDisjoint B) (c : ℝ) :
    (uniformCube.expect fun r => c^(frozen B S r).card) =
      (1+(c-1)/size h)^S.card := by
  have hc (T : Finset (Fin m)) (ht : T ∈ S.powerset) :
      (T.biUnion B).card = h*T.card := by
    have he := Finset.mem_powerset.mp ht
    have ht' : (T : Set (Fin m)).PairwiseDisjoint B :=
      fun _ ha _ hb hne => hd (he ha) (he hb) hne
    rw [Finset.card_biUnion ht',
      Finset.sum_congr rfl (fun i hi => hw i (he hi)),Finset.sum_const,
      smul_eq_mul,mul_comm]
  have hx (T : Finset (Fin m)) (ht : T ∈ S.powerset) :
      uniformCube.expect (fun r => (c-1)^T.card * row (T.biUnion B) (fun _ => false) r) =
        ((c-1)/size h)^T.card * 1^(S.card-T.card) := by
    rw [Avg.mul,probability,hc T ht,pow_mul,div_pow,size,one_pow]
    ring
  simp only [generating,all_rows]
  rw [Avg.collect uniformCube S.powerset (fun T r =>
    (c-1)^T.card * row (T.biUnion B) (fun _ => false) r),
    Finset.sum_congr rfl hx,Finset.sum_pow_mul_eq_add_pow,add_comm]

end Qatlib.Papers.QAOACSP16.MainResults.Holes
