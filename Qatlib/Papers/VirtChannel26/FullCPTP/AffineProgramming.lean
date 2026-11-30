/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.VirtChannel26.FullCPTP.Overhead.ProgrammingOverhead

/-!
# Family inclusion and physical affine extension

The infimum is taken over Hermiticity- and trace-preserving exact retrievers
and uses `Qatlib.Papers.VirtChannel26.FullCPTP.diamondNorm`. It is monotone
in the target family at every copy count. At one copy the normalized Choi
program depends linearly on the channel, so passing to physical real affine
combinations preserves the exact feasible set. This proves
[JingGuoYaoWang2026], Lemmas S9 and S16
([arXiv v1](https://arxiv.org/abs/2609.01419v1)), without assuming attainment.
-/

@[expose] public section

open Qatlib.Papers.VirtChannel26.FullCPTP
open scoped BigOperators ENNReal

namespace Qatlib.Papers.VirtChannel26.FullCPTP

/-- The source's exact programming overhead, with the infimum restricted
to Hermiticity- and trace-preserving retrievers as in Eq. (S3). -/
noncomputable def hptpOverhead {A B : Type*} [Fintype A] [Fintype B] (k : ℕ)
    (S : Set (MatrixMap A B ℂ)) : ℝ≥0∞ :=
  sInf {v | ∃ P : MatrixMap (A × (Fin k → B × A)) B ℂ,
    IsHermiticityPreserving P ∧ P.IsTracePreserving ∧
      IsExactRetriever k S P ∧ v = diamondNorm P}

/-- Including more target channels cannot decrease the exact diamond overhead,
even when a feasible set is empty or the infimum is not attained. -/
theorem hptpOverhead_mono {A B : Type*} [Fintype A] [Fintype B] (k : ℕ)
    {S T : Set (MatrixMap A B ℂ)} (hST : S ⊆ T) : hptpOverhead k S ≤ hptpOverhead k T := by
  apply sInf_le_sInf
  rintro x ⟨P, hHP, hTP, hP, rfl⟩
  exact ⟨P, hHP, hTP, fun E hE => hP E (hST hE), rfl⟩

/-- The physical real affine extension consists of all CPTP maps that are
finite real affine combinations of members of the original family. -/
def physicalAffineExtension {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B]
    (S : Set (MatrixMap A B ℂ)) : Set (MatrixMap A B ℂ) :=
  {E | E.IsCompletelyPositive ∧ E.IsTracePreserving ∧
    ∃ (n : ℕ) (weight : Fin n → ℝ) (channel : Fin n → MatrixMap A B ℂ),
      (∑ i, weight i) = 1 ∧ (∀ i, channel i ∈ S) ∧
        E = ∑ i, (weight i : ℂ) • channel i}

/-- For a fixed signal operator, feeding the normalized Choi program in the
sole copy slot is linear in the target map. -/
private noncomputable def oneCopyInput {A B : Type*} [Fintype A]
    (ρ : Matrix A A ℂ) :
    MatrixMap A B ℂ →ₗ[ℂ] Matrix (A × (Fin 1 → B × A)) (A × (Fin 1 → B × A)) ℂ where
  toFun E := kronOp ρ (tensorPow (choiProgram E) 1)
  map_add' E F := by
    ext ⟨a, p⟩ ⟨a', p'⟩
    simp [kronOp, tensorPow, choiProgram, MatrixMap.choi_matrix, mul_add]
  map_smul' c E := by
    ext ⟨a, p⟩ ⟨a', p'⟩
    simp only [kronOp, tensorPow, Fin.prod_univ_one, choiProgram, MatrixMap.choi_matrix,
      LinearMap.smul_apply, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply]
    ac_rfl

/-- A single-copy retriever exact on a family is exact on every physical
affine combination of its members, with the same retriever. -/
theorem exactRetriever_physicalAffineExtension {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B]
    {S : Set (MatrixMap A B ℂ)} {P : MatrixMap (A × (Fin 1 → B × A)) B ℂ}
    (hP : IsExactRetriever 1 S P) : IsExactRetriever 1 (physicalAffineExtension S) P := by
  intro E hE ρ
  obtain ⟨_, _, n, weight, channel, _, hS, rfl⟩ := hE
  change (P.comp (oneCopyInput ρ)) (∑ i, (weight i : ℂ) • channel i) =
    (∑ i, (weight i : ℂ) • channel i) ρ
  simp only [map_sum, map_smul, LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply]
  exact Finset.sum_congr rfl fun i _ => congrArg ((weight i : ℂ) • ·) (hP (channel i) (hS i) ρ)

/-- Physical affine extension preserves the one-copy overhead of a CPTP
family, since the extension imposes no new exact retrieval constraints. -/
theorem hptpOverhead_physicalAffineExtension {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B]
    (S : Set (MatrixMap A B ℂ))
    (hS : ∀ E ∈ S, E.IsCompletelyPositive ∧ E.IsTracePreserving) :
    hptpOverhead 1 (physicalAffineExtension S) = hptpOverhead 1 S := by
  apply le_antisymm
  · apply sInf_le_sInf
    rintro x ⟨P, hHP, hTP, hP, rfl⟩
    exact ⟨P, hHP, hTP, exactRetriever_physicalAffineExtension hP, rfl⟩
  · apply hptpOverhead_mono
    intro E hE
    exact ⟨(hS E hE).1, (hS E hE).2, 1, fun _ => 1, fun _ => E,
      by simp, fun _ => hE, by simp⟩

end Qatlib.Papers.VirtChannel26.FullCPTP
