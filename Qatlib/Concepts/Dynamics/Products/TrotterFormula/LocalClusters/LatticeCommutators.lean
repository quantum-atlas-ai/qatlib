/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Dynamics.Products.TrotterFormula.GeneralOrder.TrotterCommutatorCombinatorics
public import Qatlib.Concepts.Dynamics.Products.TrotterFormula.GeneralOrder.TrotterSupportRouting

/-!
# Nested commutators of finite-range interactions

Sites and term labels are independent finite sets. Supports certify commutation of disjoint
terms. On a finite lattice, uniform bounds on support cardinality and site occupancy supply
the locality constants. This model applies to bounded matrix realizations after a local cutoff.
The estimates use the operator norm induced by the Euclidean norm on the state space.
-/

@[expose] public section

set_option autoImplicit false

open scoped Classical BigOperators Finset Matrix.Norms.L2Operator
open Qatlib.Concepts.TrotterFormula.GeneralOrder
open Qatlib.Concepts.TrotterFormula.GeneralOrder.TrotterCommutatorCoreDefs
open Qatlib.Concepts.TrotterFormula.GeneralOrder.TrotterSupportRouting
open Qatlib.Concepts.TrotterFormula.LieStrang

namespace Qatlib.Concepts.TrotterFormula.LocalClusters

variable {S I : Type} [DecidableEq S] [Fintype I] {m : ℕ}

/-- The nested commutator of an ordered tuple, starting at its first entry. -/
noncomputable def tupleCommutator (H : Fin m → Matrix I I ℂ) {q : ℕ}
    (w : Fin q → Fin m) : Matrix I I ℂ :=
  pfNestedCommList (List.ofFn (H ∘ w))

/-- Appending a matrix commutes it with the accumulated commutator of a nonempty list. -/
private theorem nested_append_singleton (xs : List (Matrix I I ℂ)) (h : xs ≠ [])
    (X : Matrix I I ℂ) :
    pfNestedCommList (xs ++ [X]) = pfComm X (pfNestedCommList xs) := by
  cases xs with
  | nil => contradiction
  | cons Y ys => simp [pfNestedCommList, List.foldl_append]

/-- Every nonzero tuple commutator is connected in its commutation order. -/
theorem support_chain_of_tuple_commutator_ne_zero
    (support : Fin m → Finset S) (H : Fin m → Matrix I I ℂ)
    (hlocal : ∀ i j, Disjoint (support i) (support j) → H i * H j = H j * H i)
    {q : ℕ} (w : Fin q → Fin m) (hw : tupleCommutator H w ≠ 0) :
    SupportChain support w := by
  induction q with
  | zero => exact fun j => Fin.elim0 j
  | succ q ih =>
    by_cases hq : q = 0
    · subst q
      intro j
      have hj := j.isLt
      exact Or.inl (by omega)
    let v := Fin.init w
    let b := w (Fin.last q)
    have hsplit : List.ofFn (H ∘ w) = List.ofFn (H ∘ v) ++ [H b] :=
      List.ofFn_succ_last
    have hsv : List.ofFn (H ∘ v) ≠ [] := by
      intro he
      exact hq (by simpa using congrArg List.length he)
    have hn : pfComm (H b) (tupleCommutator H v) ≠ 0 := by
      simpa only [tupleCommutator, hsplit, nested_append_singleton _ hsv] using hw
    have hprefix := ih v (fun hz => hn (by simp [hz, pfComm]))
    have hinter : ∃ i : Fin q, (support (v i) ∩ support b).Nonempty := by
      by_contra hd
      apply hn
      apply (pfComm_eq_zero_iff_commute _ _).mpr
      apply pfNestedCommList_commute_of_forall
      intro X hX
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hX
      have hdisj : Disjoint (support (v i)) (support b) :=
        Finset.disjoint_iff_inter_eq_empty.mpr
          (Finset.not_nonempty_iff_eq_empty.mp (fun hi => hd ⟨i, hi⟩))
      exact hlocal b (v i)
        hdisj.symm
    intro j
    rcases Fin.eq_castSucc_or_eq_last j with ⟨i, rfl⟩ | rfl
    · rcases hprefix i with hzero | ⟨a, ha, hab⟩
      · exact Or.inl hzero
      · exact Or.inr ⟨a.castSucc, ha, hab⟩
    · obtain ⟨i, hi⟩ := hinter
      obtain ⟨s, hs⟩ := hi
      refine Or.inr ⟨i.castSucc, i.isLt, s, ?_⟩
      simp only [Finset.mem_inter] at hs ⊢
      exact hs

/-- Each term overlapping a fixed support can be counted among the terms incident to one of
its sites. -/
private theorem card_incident_union_le (support : Fin m → Finset S)
    (occ : ℕ) (hocc : ∀ s, #{i ∈ Finset.univ | s ∈ support i} ≤ occ) (A : Finset S) :
    #{i ∈ Finset.univ | (A ∩ support i).Nonempty} ≤ A.card * occ := by
  have hsub : {i ∈ (Finset.univ : Finset (Fin m)) | (A ∩ support i).Nonempty} ⊆
      A.biUnion (fun s => {i ∈ (Finset.univ : Finset (Fin m)) | s ∈ support i}) := by
    intro i hi
    obtain ⟨s, hs⟩ := (Finset.mem_filter.mp hi).2
    obtain ⟨hsA, hsi⟩ := Finset.mem_inter.mp hs
    exact Finset.mem_biUnion.mpr ⟨s, hsA, by simp [hsi]⟩
  exact (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans
    (by simpa using Finset.sum_le_sum (fun s (_ : s ∈ A) => hocc s)))

/-- Nonempty supports and bounded site occupancy give at most occ terms per site in total. -/
theorem term_count_le_volume_mul [Fintype S] (support : Fin m → Finset S) (occ : ℕ)
    (hne : ∀ i, (support i).Nonempty)
    (hocc : ∀ s, #{i ∈ Finset.univ | s ∈ support i} ≤ occ) :
    m ≤ Fintype.card S * occ := by
  simpa [hne] using card_incident_union_le support occ hocc Finset.univ

/-- The number of nonzero length-(p+1) nested commutators is bounded by a single root choice
per term and at most j(d·occ+1) choices at extension j. -/
theorem nonzero_tuple_count_le [Fintype S]
    (support : Fin m → Finset S) (H : Fin m → Matrix I I ℂ)
    (hlocal : ∀ i j, Disjoint (support i) (support j) → H i * H j = H j * H i)
    (d occ p : ℕ) (hsize : ∀ i, (support i).card ≤ d)
    (hocc : ∀ s, #{i ∈ Finset.univ | s ∈ support i} ≤ occ) :
    #{w ∈ (Finset.univ : Finset (Fin (p + 1) → Fin m)) | tupleCommutator H w ≠ 0} ≤
      m * p.factorial * (d * occ + 1) ^ p := by
  have hd (i : Fin m) : overlapDegree support i ≤ d * occ := by
    unfold overlapDegree
    refine (Finset.card_le_card ?_).trans
      ((card_incident_union_le support occ hocc (support i)).trans
        (Nat.mul_le_mul_right occ (hsize i)))
    intro j hj
    simp only [Finset.mem_filter] at hj ⊢
    obtain ⟨s, hs⟩ := hj.2.2
    refine ⟨Finset.mem_univ _, s, ?_⟩
    simp only [Finset.mem_inter] at hs ⊢
    exact hs
  have hmax : maxOverlapDegree support ≤ d * occ := by
    unfold maxOverlapDegree
    generalize List.finRange (Fintype.card (Fin m)) = l
    suffices ∀ a ≤ d * occ, l.foldl
        (fun acc i => max acc (overlapDegree support ((Fintype.equivFin (Fin m)).symm i)))
        a ≤ d * occ by exact this 0 (Nat.zero_le _)
    induction l with
    | nil => exact fun _ ha => ha
    | cons i l ih => exact fun a ha => ih _ (max_le ha (hd _))
  calc
    _ ≤ supportChainCount support (p + 1) := by
      unfold supportChainCount
      apply Finset.card_le_card
      intro w hw
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        support_chain_of_tuple_commutator_ne_zero support H hlocal w (Finset.mem_filter.mp hw).2⟩
    _ ≤ m * p.factorial * (maxOverlapDegree support + 1) ^ p :=
      supportChainCount_le m support p
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)

/-- Folding commutators with matrices of norm at most J multiplies the norm budget by at
most 2J at each application. -/
private theorem norm_commutator_fold_le (J : ℝ) (hJ : 0 ≤ J) (xs : List (Matrix I I ℂ))
    (hx : ∀ X ∈ xs, ‖X‖ ≤ J) (A : Matrix I I ℂ) :
    ‖xs.foldl (fun B X => pfComm X B) A‖ ≤ (2 * J) ^ xs.length * ‖A‖ := by
  induction xs generalizing A with
  | nil => simp
  | cons X xs ih =>
    have hX := hx X (by simp)
    have hstep : ‖pfComm X A‖ ≤ (2 * J) * ‖A‖ := calc
      _ ≤ ‖X * A‖ + ‖A * X‖ := norm_sub_le _ _
      _ ≤ J * ‖A‖ + ‖A‖ * J := add_le_add
        ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hX (norm_nonneg _)))
        ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left hX (norm_nonneg _)))
      _ = _ := by ring
    simp only [List.foldl_cons, List.length_cons, pow_succ, mul_assoc]
    rw [mul_assoc] at hstep
    exact (ih (fun Y hY => hx Y (List.mem_cons_of_mem _ hY)) _).trans
      (mul_le_mul_of_nonneg_left hstep (by positivity))

/-- The full tuple budget, including all orders of repeated labels, is bounded by the number
of nonzero tuples times the uniform operator norm bound on one nested commutator. -/
theorem tuple_commutator_sum_le [Fintype S]
    (support : Fin m → Finset S) (H : Fin m → Matrix I I ℂ)
    (hlocal : ∀ i j, Disjoint (support i) (support j) → H i * H j = H j * H i)
    (d occ p : ℕ) (hsize : ∀ i, (support i).card ≤ d)
    (hocc : ∀ s, #{i ∈ Finset.univ | s ∈ support i} ≤ occ)
    (J : ℝ) (hJ : 0 ≤ J) (hH : ∀ i, ‖H i‖ ≤ J) :
    (∑ w : Fin (p + 1) → Fin m, ‖tupleCommutator H w‖) ≤
      (m : ℝ) * p.factorial * (d * occ + 1 : ℝ) ^ p * ((2 * J) ^ p * J) := by
  classical
  let active := (Finset.univ : Finset (Fin (p + 1) → Fin m)).filter
    (fun w => tupleCommutator H w ≠ 0)
  have hcard : (active.card : ℝ) ≤ (m : ℝ) * p.factorial * (d * occ + 1 : ℝ) ^ p := by
    exact_mod_cast nonzero_tuple_count_le support H hlocal d occ p hsize hocc
  rw [← Finset.sum_filter_of_ne (p := fun w => tupleCommutator H w ≠ 0)
    (fun w _ hw hs => hw (by simp [hs]))]
  change (∑ w ∈ active, ‖tupleCommutator H w‖) ≤ _
  calc
    _ ≤ ∑ _w ∈ active, (2 * J) ^ p * J := by
      refine Finset.sum_le_sum (fun w _ => ?_)
      rw [tupleCommutator, List.ofFn_succ]
      change ‖(List.ofFn _).foldl (fun B X => pfComm X B) (H (w 0))‖ ≤ _
      refine (norm_commutator_fold_le J hJ _ ?_ _).trans ?_
      · intro X hX
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hX
        exact hH _
      · rw [List.length_ofFn]
        exact mul_le_mul_of_nonneg_left (hH _) (by positivity)
    _ = (active.card : ℝ) * ((2 * J) ^ p * J) := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hcard (by positivity)

end Qatlib.Concepts.TrotterFormula.LocalClusters
