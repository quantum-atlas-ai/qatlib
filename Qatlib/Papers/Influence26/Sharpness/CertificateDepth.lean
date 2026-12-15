/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module
public import Qatlib.Concepts.Query.LowerBounds.QueryComplexity.DecisionTrees.SensitivityCertificateTree
public import Qatlib.Papers.Influence26.Sharpness.ExceptionalCertificate
import Mathlib.Tactic

/-! # Exact decision-tree depth and two-sided certificates

The certificate tree in the degree-method library queries a positive certificate in
every round with a compatible positive extension. It suffices to perform C₀ rounds:
a negative input cannot possess more disjoint sensitive blocks than a zero-certificate
at that input has coordinates.
-/
@[expose] public section
namespace Qatlib.Papers.Influence26.Sharpness
open Qatlib.Papers.Influence26 (Cube)
open Qatlib.Concepts.QueryComplexity.DegreeMethod
open Qatlib.Concepts.QueryComplexity.DegreeMethod.SensitivityCombinatorics
open Qatlib.Concepts.QueryComplexity.DecisionTrees
open Qatlib.Concepts.QueryComplexity.AdaptiveInfo.ClassicalDefs (run)
noncomputable section
variable {n : ℕ}

/-- Every disjoint family of sensitive blocks meets a fixed certificate in distinct
coordinates. Its cardinality is bounded pointwise by the certificate cost. -/
theorem sensitive_family_le_certificate {f : Cube n → Bool} {x : Cube n}
    {F : Finset (Finset (Fin n))} {S : Finset (Fin n)} (hF : SensitiveFamily f x F)
    (hS : IsCertificateFor f x S) : F.card ≤ S.card := by
  classical
  have hit (B : ↥F) : ∃ i : ↥S, i.val ∈ B.val := by
    by_contra! misses
    apply (hF.1 B.val B.property)
    symm
    apply hS
    intro i hi
    simp [flipBlock, misses (⟨i,hi⟩ : ↥S)]
  let pick (B : ↥F) : ↥S := Classical.choose (hit B)
  have member (B : ↥F) : (pick B).val ∈ B.val := Classical.choose_spec (hit B)
  have inj : Function.Injective pick := by
    intro A B eq
    by_contra diff
    have dis := hF.2 A.val A.property B.val B.property
      (show A.val ≠ B.val from fun h => diff (Subtype.ext h))
    have common : (pick A).val ∈ A.val ∩ B.val :=
      Finset.mem_inter.mpr ⟨member A, by rw [eq]; exact member B⟩
    simp [dis] at common
  simpa using Fintype.card_le_of_injective pick inj

private theorem exhausted_zero_certificates {f : Cube n → Bool} {c₀ : ℕ}
    (zero_cert : ∀ x, f x = false → ∃ S, IsCertificateFor f x S ∧ S.card ≤ c₀)
    {K : Finset (Fin n)} {a : Cube n} (hh : CertificateHistory f K a c₀)
    (hp : PositiveExtension f K a) (x : Cube n) (hx : ∀ i ∈ K, x i = a i) :
    f x = true := by
  classical
  cases hfx : f x with
  | true => rfl
  | false =>
    obtain ⟨S,cert,cost⟩ := zero_cert x hfx
    obtain ⟨y,hy,hfy⟩ := hp
    obtain ⟨F,hF,hcard,inside⟩ := hh x hx hfx
    let B := differing x y Finset.univ
    have hB : BlockSensitive f x B := by
      simp [BlockSensitive,B,flip_differing_univ,hfx,hfy]
    have dis : ∀ C ∈ F, B ∩ C = ∅ := by
      intro C hC
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i hi
      obtain ⟨hiB,hiC⟩ := Finset.mem_inter.mp hi
      exact (Finset.mem_filter.mp hiB).2 ((hx i (inside C hC hiC)).trans (hy i (inside C hC hiC)).symm)
    obtain ⟨bigger, size⟩ := sensitiveFamily_insert hF hB dis
    have hcap := sensitive_family_le_certificate bigger cert
    omega

private theorem zero_round_tree_correct {f : Cube n → Bool} {c₀ : ℕ}
    (zero_cert : ∀ x, f x = false → ∃ S, IsCertificateFor f x S ∧ S.card ≤ c₀)
    (r m : ℕ) (K : Finset (Fin n)) (a : Cube n) (hh : CertificateHistory f K a m)
    (hm : m+r=c₀) (x : Cube n) (hx : ∀ i ∈ K, x i = a i) :
    (BoolQueryTree.Run x (certificateTree f r K a)).1 = f x := by
  classical
  induction r generalizing m K a with
  | zero =>
    have eq : m = c₀ := by omega
    subst m
    simp only [certificateTree,BoolQueryTree.Run]
    by_cases hp : PositiveExtension f K a
    · rw [ite_eq_left hp]
      exact (exhausted_zero_certificates zero_cert hh hp x hx).symm
    · rw [ite_eq_right hp]
      exact (noPositiveExtension_false hp x hx).symm
  | succ r ih =>
    unfold certificateTree
    split
    · rename_i hp
      let c := choosePositiveCertificate f K a hp
      change (BoolQueryTree.Run x (readCertificate c.indices.toList a
        (fun b => certificateTree f r (K ∪ c.indices) b))).1 = f x
      rw [readCertificate_run,Finset.toList_toFinset]
      exact ih (m+1) (K ∪ c.indices) (overwrite a x c.indices)
        (certificateHistory_step c hh (overwrite_agrees_old hx)) (by omega)
        (overwrite_agrees_union hx)
    · simp only [BoolQueryTree.Run]
      exact (noPositiveExtension_false (by assumption) x hx).symm

/-- If every zero-input has a certificate of size at most c₀ and every one-input has a
certificate of size at most c₁, the optimal deterministic query complexity is ≤ c₀c₁. -/
theorem deterministic_depth_le_two_sided_certificates (f : Cube n → Bool) (c₀ c₁ : ℕ)
    (zero_cert : ∀ x, f x = false → ∃ S, IsCertificateFor f x S ∧ S.card ≤ c₀)
    (one_cert : ∀ x, f x = true → ∃ S, IsCertificateFor f x S ∧ S.card ≤ c₁) :
    deterministicQueryComplexity f ≤ c₀*c₁ := by
  classical
  let tree := certificateTree f c₀ ∅ (fun _ => false)
  have corr (x : Cube n) : (BoolQueryTree.Run x tree).1 = f x := by
    apply zero_round_tree_correct zero_cert c₀ 0 ∅ (fun _ => false)
    · intro y _ _
      exact ⟨∅, by simp [SensitiveFamily],rfl,by simp⟩
    · omega
    · simp
  have certSize : oneCertificateComplexity f ≤ c₁ := by
    apply Finset.sup_le
    intro i hi
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨S,hS,hsize⟩ := one_cert x (Finset.mem_filter.mp hx).2
    exact (certificateSizeAt_le hS).trans hsize
  have optimum : deterministicQueryComplexity f ≤ tree.MaxQueries := by
    apply Nat.sInf_le
    exact Set.mem_range.mpr ⟨⟨tree,corr⟩,rfl⟩
  exact optimum.trans ((certificateTree_budget f c₀ ∅ (fun _ => false)).trans
    (Nat.mul_le_mul_left _ certSize))

/-- Exact execution provides a certificate with cardinality at most the path's query count. -/
theorem executed_certificate (tree : BoolQueryTree (Fin n) Bool) (x : Cube n) :
    ∃ S : Finset (Fin n), S.card ≤ (BoolQueryTree.Run x tree).2 ∧
      IsCertificateFor (fun y => (BoolQueryTree.Run y tree).1) x S := by
  classical
  induction tree with
  | halt b => exact ⟨∅, by simp [BoolQueryTree.Run], fun _ _ => rfl⟩
  | ask i lo hi ih₀ ih₁ =>
    cases e : x i with
    | false =>
      obtain ⟨S,hS,hcert⟩ := ih₀
      refine ⟨insert i S, ?_, ?_⟩
      · have hb := Finset.card_insert_le i S
        simp [BoolQueryTree.Run,e]
        omega
      · intro y hy
        have eh : y i = false := (hy i (Finset.mem_insert_self _ _)).trans e
        simpa [BoolQueryTree.Run,e,eh] using hcert y (fun j hj => hy j (Finset.mem_insert_of_mem hj))
    | true =>
      obtain ⟨S,hS,hcert⟩ := ih₁
      refine ⟨insert i S, ?_, ?_⟩
      · have hb := Finset.card_insert_le i S
        simp [BoolQueryTree.Run,e]
        omega
      · intro y hy
        have eh : y i = true := (hy i (Finset.mem_insert_self _ _)).trans e
        simpa [BoolQueryTree.Run,e,eh] using hcert y (fun j hj => hy j (Finset.mem_insert_of_mem hj))

/-- Every correct tree has worst-case depth at least the suffix length in the stopping example.
Repeated queries are allowed in the comparison tree. -/
theorem stopping_depth_lower_bound (n : ℕ) :
    n ≤ deterministicQueryComplexity (fun x => (run x (firstOrAllPositiveTree n)).1) := by
  classical
  let f : Cube (n+1) → Bool := fun x => (run x (firstOrAllPositiveTree n)).1
  let T := {t : BoolQueryTree (Fin (n+1)) Bool // ∀ x, (BoolQueryTree.Run x t).1 = f x}
  obtain ⟨t,ht,_⟩ := certificateTree_exists f
  change n ≤ sInf (Set.range (fun t : T => t.val.MaxQueries))
  have hnonempty : (Set.range (fun t : T => t.val.MaxQueries)).Nonempty :=
    ⟨t.MaxQueries, ⟨(⟨t,ht⟩ : T), rfl⟩⟩
  obtain ⟨u,hu⟩ := Nat.sInf_mem hnonempty
  rw [← hu]
  obtain ⟨S,hcount,cert⟩ := executed_certificate u.val (exceptionalInput n)
  have hc : IsCertificate f (exceptionalInput n) S := by
    intro y h
    rw [← u.property y, ← u.property (exceptionalInput n)]
    exact cert y h
  exact (exceptional_certificate_card n S hc).trans
    (hcount.trans (BoolQueryTree.run_queries_le _ _))

end
end Qatlib.Papers.Influence26.Sharpness
