/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.GWSpeedupYuan25.MainResults.Relaxation.Monotonicity
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Algebra.Field.ZMod

/-!
# Removing diagonal constraints by unitary symmetry

[YuanEtAl2025GWSpeedup], Proposition 14 and Corollary 16.
[arXiv:2510.08292v1](https://arxiv.org/abs/2510.08292v1)

A unitary that preserves the cost and acts by signs on the diagonal Pauli observables can
eliminate a moment by averaging. Iterating these averages preserves the objective and the
tolerances on all other moments. This gives equality of the two objective sets for any
tolerance when every omitted constraint admits such a symmetry. With no retained constraints,
the exact normalized value is the largest Rayleigh quotient divided by the spectral norm.
For a Pauli expansion, a binary linear functional separating an omitted diagonal label from
the support span supplies its reversing Pauli. The recovery of a QUBO optimizer from a simple
eigenvalue is outside this module.
-/

public section

set_option autoImplicit false

namespace Qatlib.Papers.GWSpeedupYuan25.MainResults

open Matrix Qatlib.Papers.GWSpeedupYuan25.MainResults
open Qatlib.Papers.GWSpeedupYuan25.MainResults.Relaxation
open scoped BigOperators ComplexOrder Matrix.Norms.L2Operator

/-- A unitary symmetry fixes the cost, acts by signs on all diagonal Pauli observables,
and reverses the sign of the specified observable. -/
@[expose] def HasMomentReversingSymmetry {n : ℕ} (C : Matrix (Reg n) (Reg n) ℂ)
    (A : Finset (Fin n)) : Prop :=
  ∃ U ∈ Matrix.unitaryGroup (Reg n) ℂ,
    Uᴴ * C * U = C ∧
    (∀ B, Uᴴ * ZMat n B * U = ZMat n B ∨ Uᴴ * ZMat n B * U = -ZMat n B) ∧
    Uᴴ * ZMat n A * U = -ZMat n A

/-- A half-average with a moment-reversing conjugation keeps the cost expectation,
annuls that moment, and weakly decreases every diagonal moment magnitude. -/
private theorem average_reversing_symmetry {n : ℕ} {C ρ : Matrix (Reg n) (Reg n) ℂ}
    {A : Finset (Fin n)} (hA : HasMomentReversingSymmetry C A) (hρ : IsDensity ρ) :
    ∃ σ, IsDensity σ ∧ (C * σ).trace = (C * ρ).trace ∧ (ZMat n A * σ).trace = 0 ∧
      ∀ B, ‖(ZMat n B * σ).trace‖ ≤ ‖(ZMat n B * ρ).trace‖ := by
  obtain ⟨U, hU, hC, hsign, hflip⟩ := hA
  have hunit : Uᴴ * U = 1 := (Matrix.mem_unitaryGroup_iff'.mp hU)
  let σ := (2 : ℂ)⁻¹ • (ρ + U * ρ * Uᴴ)
  have htrace (M : Matrix (Reg n) (Reg n) ℂ) :
      (M * σ).trace = ((M * ρ).trace + (Uᴴ * M * U * ρ).trace) / 2 := by
    have hcycle : (M * (U * ρ * Uᴴ)).trace = (Uᴴ * M * U * ρ).trace := by
      rw [← Matrix.mul_assoc, Matrix.trace_mul_comm _ Uᴴ]
      simp only [Matrix.mul_assoc]
    simp only [σ, Matrix.mul_smul, Matrix.mul_add, Matrix.trace_smul, Matrix.trace_add,
      hcycle, smul_eq_mul, div_eq_mul_inv, mul_comm ((2 : ℂ)⁻¹)]
  refine ⟨σ, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · apply (hρ.1.add (hρ.1.mul_mul_conjTranspose_same U)).smul
    rw [← Complex.ofReal_ofNat, ← Complex.ofReal_inv]
    exact RCLike.ofReal_nonneg.mpr (inv_nonneg.mpr zero_le_two)
  · have hconj : (U * ρ * Uᴴ).trace = ρ.trace := by
      rw [Matrix.trace_mul_comm _ Uᴴ, ← Matrix.mul_assoc, hunit, Matrix.one_mul]
    norm_num [σ, Matrix.trace_smul, Matrix.trace_add, hconj, hρ.2]
  · rw [htrace, hC]
    ring
  · simp [htrace, hflip, Matrix.trace_neg]
  · intro B
    rw [htrace]
    rcases hsign B with h | h
    · rw [h, show ∀ z : ℂ, (z + z) / 2 = z by intro z; ring]
    · simp [h, Matrix.trace_neg]

/-- Every density matrix has an objective-preserving replacement with zero moments on a
finite family of reversible constraints and no larger moment magnitude on any constraint. -/
theorem exists_density_with_vanishing_moments {n : ℕ} {C ρ : Matrix (Reg n) (Reg n) ℂ}
    (T : Finset (Finset (Fin n))) (hT : ∀ A ∈ T, HasMomentReversingSymmetry C A)
    (hρ : IsDensity ρ) :
    ∃ σ, IsDensity σ ∧ (C * σ).trace = (C * ρ).trace ∧
      (∀ A ∈ T, (ZMat n A * σ).trace = 0) ∧
      ∀ A, ‖(ZMat n A * σ).trace‖ ≤ ‖(ZMat n A * ρ).trace‖ := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨ρ, hρ, rfl, by simp, fun _ => le_rfl⟩
  | insert A T _ ih =>
    obtain ⟨τ, hτ, hcost, hzero, hbound⟩ := ih (fun B hB => hT B (Finset.mem_insert_of_mem hB))
    obtain ⟨σ, hσ, hcost', hzero', hbound'⟩ :=
      average_reversing_symmetry (hT A (Finset.mem_insert_self A T)) hτ
    refine ⟨σ, hσ, hcost'.trans hcost, ?_, fun B => (hbound' B).trans (hbound B)⟩
    intro B hB
    rcases Finset.mem_insert.mp hB with rfl | hB
    · exact hzero'
    · exact norm_le_zero_iff.mp (by simpa [hzero B hB] using hbound' B)

/-- The GW value is unchanged by restoring all omitted diagonal constraints when each
omitted observable admits a moment-reversing symmetry and the tolerance is nonnegative. -/
theorem gw_value_eq_full_of_moment_symmetries {n : ℕ} (C : Matrix (Reg n) (Reg n) ℂ)
    {S : Set (Finset (Fin n))} (hS : S ⊆ fullConstraints n) {ε : ℝ} (hε : 0 ≤ ε)
    (hrev : ∀ A ∈ fullConstraints n \ S, HasMomentReversingSymmetry C A) :
    gwValue n C S ε = gwValue n C (fullConstraints n) ε := by
  classical
  unfold gwValue
  congr 1
  apply Set.Subset.antisymm
  · rintro v ⟨ρ, hρ, rfl⟩
    let T := (fullConstraints n \ S).toFinset
    obtain ⟨σ, hσ, hcost, hzero, hbound⟩ :=
      exists_density_with_vanishing_moments T
        (fun A hA => hrev A (by simpa [T] using hA)) hρ.1
    refine ⟨σ, ⟨hσ, ?_⟩, by simp [gwObjective, hcost]⟩
    intro A hA
    by_cases hAS : A ∈ S
    · exact (hbound A).trans (hρ.2 A hAS)
    · simpa [hzero A (by simpa [T] using And.intro hA hAS)] using hε
  · rintro v ⟨ρ, hρ, rfl⟩
    exact ⟨ρ, ⟨hρ.1, fun A hA => hρ.2 A (hS hA)⟩, rfl⟩

/-- A binary character takes the values `1` at zero and `-1` at one. -/
private def paritySign (b : ZMod 2) : ℂ := if b = 0 then 1 else -1

/-- The field with two elements consists of zero and one. -/
private theorem binary_cases (b : ZMod 2) : b = 0 ∨ b = 1 := by
  revert b
  decide

/-- The binary sign character sends a sum to a product of signs. -/
private theorem paritySign_sum {ι : Type*} (s : Finset ι) (f : ι → ZMod 2) :
    paritySign (∑ k ∈ s, f k) = ∏ k ∈ s, paritySign (f k) := by
  classical
  have hadd (a b : ZMod 2) : paritySign (a + b) = paritySign a * paritySign b := by
    rcases binary_cases a with rfl | rfl <;> rcases binary_cases b with rfl | rfl <;>
      simp [paritySign, show (1 : ZMod 2) + 1 = 0 from rfl]
  induction s using Finset.induction_on with
  | empty => simp [paritySign]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, hadd, ih]

/-- The entry of a product of Pauli strings factors into the local product entries. -/
private theorem pauli_mul_apply {n : ℕ} (p q : PauliIndex n) (i j : Reg n) :
    (pauliOp n p * pauliOp n q) i j =
      ∏ k, (pauli1Mat (p.1 k) (p.2 k) * pauli1Mat (q.1 k) (q.2 k)) (i k) (j k) := by
  simp only [Matrix.mul_apply, pauliOp, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun k b =>
    pauli1Mat (p.1 k) (p.2 k) (i k) b * pauli1Mat (q.1 k) (q.2 k) b (j k))).symm

/-- Swapping two Pauli strings contributes the character of their symplectic pairing. -/
private theorem pauli_swap {n : ℕ} (p q : PauliIndex n) :
    pauliOp n p * pauliOp n q =
      paritySign (∑ k, ((sympVec p).1 k * (sympVec q).2 k +
        (sympVec p).2 k * (sympVec q).1 k)) • (pauliOp n q * pauliOp n p) := by
  have hlocal (a b c d : Bool) :
      pauli1Mat a b * pauli1Mat c d =
        paritySign ((if a then 1 else 0) * (if d then 1 else 0) +
          (if b then 1 else 0) * (if c then 1 else 0)) • (pauli1Mat c d * pauli1Mat a b) := by
    cases a <;> cases b <;> cases c <;> cases d <;>
      ext i j <;> cases i <;> cases j <;>
      simp [pauli1Mat, Matrix.mul_apply, paritySign, show (1 : ZMod 2) + 1 = 0 from rfl]
  ext i j
  simp only [pauli_mul_apply, Matrix.smul_apply, smul_eq_mul, paritySign_sum]
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun k _ => congrFun (congrFun (hlocal _ _ _ _) (i k)) (j k)

/-- Every Pauli string is Hermitian and squares to the identity. -/
private theorem pauli_involution {n : ℕ} (p : PauliIndex n) :
    (pauliOp n p)ᴴ = pauliOp n p ∧ pauliOp n p * pauliOp n p = 1 := by
  have ha (a b : Bool) : (pauli1Mat a b)ᴴ = pauli1Mat a b := by
    cases a <;> cases b <;> ext i j <;> cases i <;> cases j <;>
      simp [pauli1Mat, Matrix.conjTranspose_apply]
  have hm (a b : Bool) : pauli1Mat a b * pauli1Mat a b = 1 := by
    cases a <;> cases b <;> ext i j <;> cases i <;> cases j <;>
      simp [pauli1Mat, Matrix.mul_apply]
  constructor
  · ext i j
    simp only [Matrix.conjTranspose_apply, pauliOp, star_prod]
    exact Finset.prod_congr rfl fun k _ => congrFun (congrFun (ha _ _) (i k)) (j k)
  · classical
    ext i j
    simp only [pauli_mul_apply, hm, Matrix.one_apply, Fintype.prod_boole, funext_iff]
    by_cases h : ∀ k, i k = j k <;> simp [h]

/-- The Pauli label with zero flip vector and mask `A` represents `Z_A`. -/
private theorem diagonal_pauli {n : ℕ} (A : Finset (Fin n)) :
    pauliOp n (fun _ => false, fun k => decide (k ∈ A)) = ZMat n A := by
  classical
  ext i j
  have hlocal (k : Fin n) : pauli1Mat false (decide (k ∈ A)) (i k) (j k) =
      if i k = j k then (if k ∈ A then (if i k then (-1 : ℂ) else 1) else 1) else 0 := by
    by_cases h : k ∈ A <;> cases i k <;> cases j k <;> simp [pauli1Mat, h]
  simp only [pauliOp, hlocal, Fintype.prod_ite_zero, ← funext_iff, ZMat, Matrix.diagonal_apply]
  rw [← Finset.prod_filter]
  simp [zSign]

/-- A binary linear functional on pairs of register labels is symplectic pairing with a
Pauli label. The two halves of that label are read off from the coordinate vectors. -/
private theorem exists_pauli_for_functional {n : ℕ}
    (f : ((Fin n → ZMod 2) × (Fin n → ZMod 2)) →ₗ[ZMod 2] ZMod 2) :
    ∃ q : PauliIndex n, ∀ v, f v = ∑ k, (v.1 k * (sympVec q).2 k + v.2 k * (sympVec q).1 k) := by
  classical
  let x (k : Fin n) := f (Pi.single k 1, 0)
  let z (k : Fin n) := f (0, Pi.single k 1)
  have hbit (b : ZMod 2) : (if decide (b ≠ 0) then 1 else 0 : ZMod 2) = b := by
    rcases binary_cases b with rfl | rfl <;> simp
  refine ⟨(fun k => decide (z k ≠ 0), fun k => decide (x k ≠ 0)), ?_⟩
  rintro ⟨v, w⟩
  have hdecomp : (v, w) = ∑ k, (v k • (Pi.single k 1, 0) + w k • (0, Pi.single k 1)) := by
    apply Prod.ext
    · change v = (LinearMap.fst (ZMod 2) (Fin n → ZMod 2) (Fin n → ZMod 2)) _
      rw [map_sum]
      simp only [map_add, map_smul, LinearMap.fst_apply, smul_zero, add_zero,
        ← Pi.single_smul', smul_eq_mul, mul_one, Finset.univ_sum_single]
    · change w = (LinearMap.snd (ZMod 2) (Fin n → ZMod 2) (Fin n → ZMod 2)) _
      rw [map_sum]
      simp only [map_add, map_smul, LinearMap.snd_apply, smul_zero, zero_add,
        ← Pi.single_smul', smul_eq_mul, mul_one, Finset.univ_sum_single]
  conv_lhs => rw [hdecomp]
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_add, map_smul, map_smul]
  change v k * x k + w k * z k =
    v k * (if decide (x k ≠ 0) then 1 else 0) + w k * (if decide (z k ≠ 0) then 1 else 0)
  rw [hbit, hbit]

/-- Every nonidentity diagonal Pauli outside the support span has a reversing symmetry
that commutes with each Pauli term in the support. -/
private theorem has_symmetry_of_not_mem_diag_group {n : ℕ} (c : PauliIndex n → ℝ)
    (A : Finset (Fin n)) (hA : A ≠ ∅) (hout : A ∉ diagGroup (pauliSupport c)) :
    HasMomentReversingSymmetry (pauliExpand c) A := by
  classical
  have hnot : ((0 : Fin n → ZMod 2), vectorOfFinset A) ∉ pauliSpan (pauliSupport c) :=
    fun h => hout ⟨h, hA⟩
  obtain ⟨f, hf, hker⟩ := Submodule.exists_le_ker_of_notMem hnot
  obtain ⟨q, hq⟩ := exists_pauli_for_functional f
  let U := pauliOp n q
  have hU := pauli_involution q
  have hunit : Uᴴ * U = 1 := by
    change (pauliOp n q)ᴴ * pauliOp n q = 1
    rw [hU.1, hU.2]
  have hconj (p : PauliIndex n) : Uᴴ * pauliOp n p * U = paritySign (f (sympVec p)) • pauliOp n p := by
    rw [Matrix.mul_assoc, hq, pauli_swap, Matrix.mul_smul, ← Matrix.mul_assoc]
    change paritySign _ • ((Uᴴ * U) * _) = _
    rw [hunit, Matrix.one_mul]
  have hz (B : Finset (Fin n)) :
      Uᴴ * ZMat n B * U = paritySign (f (0, vectorOfFinset B)) • ZMat n B := by
    rw [← diagonal_pauli, hconj]
    congr 3
    ext k <;> simp [sympVec, vectorOfFinset]
  refine ⟨U, Matrix.mem_unitaryGroup_iff'.2 hunit, ?_, ?_, ?_⟩
  · unfold pauliExpand
    simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, hconj]
    exact Finset.sum_congr rfl fun p _ => by
      by_cases hp : c p = 0
      · simp [hp]
      · have hfp := hker (Submodule.subset_span (Set.mem_image_of_mem sympVec hp))
        simp [LinearMap.mem_ker.mp hfp, paritySign]
  · intro B
    by_cases h : f (0, vectorOfFinset B) = 0
    · left; simp [hz, paritySign, h]
    · right; simp [hz, paritySign, h]
  · simp [hz, paritySign, hf]

/-- The diagonal Pauli group generated by the support of the cost expansion suffices for
the GW relaxation at every nonnegative tolerance, as in Proposition 14. -/
theorem gw_value_eq_full_of_pauli_support {n : ℕ} (c : PauliIndex n → ℝ) {ε : ℝ}
    (hε : 0 ≤ ε) :
    gwValue n (pauliExpand c) (diagGroup (pauliSupport c)) ε =
      gwValue n (pauliExpand c) (fullConstraints n) ε :=
  gw_value_eq_full_of_moment_symmetries _ (fun _ h => h.2) hε
    (fun A h => has_symmetry_of_not_mem_diag_group c A h.1 h.2)

/-- For a nonzero Pauli expansion with trivial diagonal group, the exact normalized GW
value is the largest Rayleigh quotient divided by the spectral norm, the normalized
value identity of Corollary 16. -/
theorem gw_value_eq_spectral_of_trivial_diag_group {n : ℕ} (c : PauliIndex n → ℝ)
    (hC : ‖pauliExpand c‖ ≠ 0) (hgroup : diagGroup (pauliSupport c) = ∅) :
    gwValue n (pauliExpand c) (fullConstraints n) 0 = lambdaMax n (pauliExpand c) / ‖pauliExpand c‖ := by
  have h := gw_value_eq_full_of_pauli_support c (ε := 0) le_rfl
  rw [hgroup] at h
  exact h.symm.trans (lemma12_sandwich n (pauliExpand c) ∅ (Set.empty_subset _) hC).1.symm

end Qatlib.Papers.GWSpeedupYuan25.MainResults
