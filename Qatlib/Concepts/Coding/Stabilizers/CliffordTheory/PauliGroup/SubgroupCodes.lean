/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Coding.Stabilizers.CliffordTheory.PauliGroup.UnitaryRepresentation
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.RepresentationTheory.Invariants

@[expose] public section

/-!
# Fixed spaces of Pauli subgroups

The code of a Pauli subgroup is its common positive-one eigenspace on the complex
amplitude space. Averaging the subgroup gives the projection onto that code. Excluding
the negative identity removes all nonidentity scalar Paulis, so only the identity
contributes to the trace of the average. The binary image then determines the code
dimension and the criterion for a unique normalized state up to phase.
-/

namespace Qatlib.Concepts.CliffordTheory.PauliGroup

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.PauliClifford.PauliAlgebra
open Qatlib.Concepts.PauliClifford.PauliAlgebra.PauliCliffordLawsProofs
open Qatlib.Concepts.PauliClifford.PauliAlgebra.StabilizerDesign

/-- A subgroup excluding the negative identity contains no other nonidentity scalar either. -/
theorem scalar_mem_eq_one {n : ℕ} (S : Subgroup (PauliElem n))
    (hS : minusI n ∉ S) {k : Phase4} (hk : scalarPauli n k ∈ S) :
    scalarPauli n k = 1 := by
  have h : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by
    have hval : k.val < 4 := ZMod.val_lt k
    have hvals : k.val = 0 ∨ k.val = 1 ∨ k.val = 2 ∨ k.val = 3 := by omega
    rcases hvals with h | h | h | h <;> rw [← ZMod.natCast_zmod_val k, h] <;> norm_num
  rcases h with rfl | rfl | rfl | rfl
  · rfl
  · have hprod := S.mul_mem hk hk
    rw [scalarPauli_mul] at hprod
    exact False.elim (hS hprod)
  · exact False.elim (hS hk)
  · have hprod := S.mul_mem hk hk
    rw [scalarPauli_mul] at hprod
    exact False.elim (hS hprod)

/-- On a subgroup excluding the negative identity, each binary label has at most one lift. -/
theorem coordinates_injective_on_subgroup {n : ℕ} (S : Subgroup (PauliElem n))
    (hS : minusI n ∉ S) : Function.Injective (fun p : S => coordinates n p.val) := by
  intro p q hpq
  change coordinates n p.val = coordinates n q.val at hpq
  have h : coordinates n (p.val * q.val⁻¹) = 1 := by rw [map_mul, map_inv, hpq, mul_inv_cancel]
  have hs := (coordinates_eq_one_iff _).mp h
  have hm := S.mul_mem p.property (S.inv_mem q.property)
  rw [hs] at hm
  exact Subtype.ext (mul_inv_eq_one.mp (hs.trans (scalar_mem_eq_one S hS hm)))

/-- The phase-free image of a Pauli subgroup as a binary subspace. -/
def binarySubspace {n : ℕ} (S : Subgroup (PauliElem n)) : Submodule (ZMod 2) (Coordinates n) :=
  AddSubgroup.toZModSubmodule 2
    { carrier := {x | Multiplicative.ofAdd x ∈ S.map (coordinates n)}
      zero_mem' := (S.map (coordinates n)).one_mem
      add_mem' := (S.map (coordinates n)).mul_mem
      neg_mem' := (S.map (coordinates n)).inv_mem }

/-- A subgroup without negative identity has one element for each vector of its binary image. -/
noncomputable def subgroupLabelEquiv {n : ℕ} (S : Subgroup (PauliElem n))
    (hS : minusI n ∉ S) : S ≃ binarySubspace S :=
  Equiv.ofBijective
    (fun p => ⟨(coordinates n p.val).toAdd, ⟨p.val, p.property, rfl⟩⟩)
    ⟨fun _ _ h => coordinates_injective_on_subgroup S hS (congrArg Subtype.val h),
      fun ⟨x, hx⟩ => by
        obtain ⟨p, hp, heq⟩ := hx
        exact ⟨⟨p, hp⟩, Subtype.ext ((congrArg Multiplicative.toAdd heq).trans
          (toAdd_ofAdd x))⟩⟩

/-- The action of the subgroup on the complex amplitude space. -/
noncomputable def stateRepresentation {n : ℕ} (S : Subgroup (PauliElem n)) :
    Representation ℂ S (QState (Reg n)) where
  toFun p := (op p.val).toLin'
  map_one' := by
    change (op (1 : PauliElem n)).toLin' = LinearMap.id
    rw [op_one, Matrix.toLin'_one]
  map_mul' p q := by
    change (op (p.val.mul q.val)).toLin' = (op p.val).toLin'.comp (op q.val).toLin'
    rw [op_mul, Matrix.toLin'_mul]

/-- The common positive-one eigenspace of the subgroup's physical Pauli matrices. -/
noncomputable def fixedCode {n : ℕ} (S : Subgroup (PauliElem n)) :
    Submodule ℂ (QState (Reg n)) :=
  (stateRepresentation S).invariants

/-- Membership in the code means that every represented Pauli fixes the vector. -/
theorem mem_fixedCode {n : ℕ} {S : Subgroup (PauliElem n)} {ψ : QState (Reg n)} :
    ψ ∈ fixedCode S ↔ ∀ p : S, op p.val *ᵥ ψ = ψ :=
  Iff.rfl

/-- A subgroup containing negative identity has only the zero vector in its fixed code. -/
theorem fixedCode_eq_bot_of_minusI {n : ℕ} (S : Subgroup (PauliElem n))
    (hS : minusI n ∈ S) : fixedCode S = ⊥ := by
  apply bot_unique
  intro ψ hψ
  have h := mem_fixedCode.mp hψ ⟨minusI n, hS⟩
  rw [show op (minusI n) = -1 from minusI_op n, Matrix.neg_mulVec, Matrix.one_mulVec] at h
  change ψ = 0
  funext i
  change ψ i = 0
  have hi : -ψ i = ψ i := congrFun h i
  linear_combination -(1 / 2 : ℂ) * hi

/-- Only the identity contributes to the trace of the subgroup sum when negative identity is
excluded. -/
private theorem trace_sum_stateRepresentation {n : ℕ} (S : Subgroup (PauliElem n))
    [Fintype S] (hS : minusI n ∉ S) :
    LinearMap.trace ℂ (QState (Reg n)) (∑ p : S, stateRepresentation S p) = (2 : ℂ) ^ n := by
  classical
  rw [map_sum, Finset.sum_eq_single (1 : S)]
  · rw [map_one]
    change LinearMap.trace ℂ (QState (Reg n)) LinearMap.id = _
    rw [LinearMap.trace_id, Module.finrank_fintype_fun_eq_card, card_reg, Nat.cast_pow]
    norm_num
  · intro p _ hp
    change LinearMap.trace ℂ (Reg n → ℂ) (op p.val).toLin' = 0
    rw [Matrix.trace_toLin'_eq]
    apply trace_op_eq_zero_of_word_ne
    by_contra! hz
    have hs : p.val = scalarPauli n p.val.phase := pauli_ext (funext hz) rfl
    have hm : scalarPauli n p.val.phase ∈ S := hs ▸ p.property
    exact hp (Subtype.ext (hs.trans (scalar_mem_eq_one S hS hm)))
  · simp

/-- The product of code dimension and subgroup order equals the register dimension. -/
theorem finrank_fixedCode_mul_card {n : ℕ} (S : Subgroup (PauliElem n))
    (hS : minusI n ∉ S) :
    Module.finrank ℂ (fixedCode S) * Nat.card S = 2 ^ n := by
  classical
  let : Fintype S := Fintype.ofFinite S
  have hc : (Fintype.card S : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let : Invertible (Fintype.card S : ℂ) := invertibleOfNonzero hc
  let ρ := stateRepresentation S
  have ht := ρ.isProj_averageMap.trace
  change LinearMap.trace ℂ (QState (Reg n)) (ρ.asAlgebraHom (GroupAlgebra.average ℂ S)) =
    (Module.finrank ℂ (fixedCode S) : ℂ) at ht
  rw [GroupAlgebra.average, map_smul, map_sum, map_smul] at ht
  simp only [MonoidAlgebra.of_apply, Representation.asAlgebraHom_single_one,
    smul_eq_mul, invOf_eq_inv, ρ] at ht
  rw [trace_sum_stateRepresentation S hS] at ht
  have hcast : (Module.finrank ℂ (fixedCode S) : ℂ) * (Fintype.card S : ℂ) = (2 : ℂ) ^ n :=
    (eq_div_iff_mul_eq hc).mp (by rw [div_eq_inv_mul]; exact ht.symm)
  rw [Nat.card_eq_fintype_card]
  exact_mod_cast hcast

/-- For a subgroup excluding negative identity, the binary rank is at most the register width
and the complex code dimension is two raised to the width minus the binary rank. -/
theorem finrank_fixedCode {n : ℕ} (S : Subgroup (PauliElem n)) (hS : minusI n ∉ S) :
    Module.finrank (ZMod 2) (binarySubspace S) ≤ n ∧
      Module.finrank ℂ (fixedCode S) = 2 ^ (n - Module.finrank (ZMod 2) (binarySubspace S)) := by
  classical
  let : Fintype (binarySubspace S) := Fintype.ofFinite _
  have hc : Nat.card S = 2 ^ Module.finrank (ZMod 2) (binarySubspace S) := by
    rw [Nat.card_congr (subgroupLabelEquiv S hS), Nat.card_eq_fintype_card,
      Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card]
  have hdim := finrank_fixedCode_mul_card S hS
  rw [hc] at hdim
  have hpos : 0 < Module.finrank ℂ (fixedCode S) := by
    apply Nat.pos_of_ne_zero
    intro hz
    rw [hz, zero_mul] at hdim
    exact (Nat.ne_of_gt (Nat.pow_pos (by decide : 0 < (2 : ℕ)))) hdim.symm
  have hr : Module.finrank (ZMod 2) (binarySubspace S) ≤ n := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < (2 : ℕ))).mp
    rw [← hdim]
    simpa using Nat.mul_le_mul_right
      (2 ^ Module.finrank (ZMod 2) (binarySubspace S)) hpos
  refine ⟨hr, Nat.eq_of_mul_eq_mul_right
    (m := 2 ^ Module.finrank (ZMod 2) (binarySubspace S))
    (Nat.pow_pos (by decide : 0 < (2 : ℕ))) ?_⟩
  rw [hdim, ← pow_add, Nat.sub_add_cancel hr]

/-- The negative identity is the exact obstruction to the existence of a normalized code state. -/
theorem exists_normalized_fixedCode_iff {n : ℕ} (S : Subgroup (PauliElem n)) :
    (∃ ψ : QState (Reg n), ψ ∈ fixedCode S ∧ Normalized ψ) ↔ minusI n ∉ S := by
  constructor
  · rintro ⟨ψ, hψ, hn⟩ hm
    rw [fixedCode_eq_bot_of_minusI S hm, Submodule.mem_bot] at hψ
    simp [hψ, Normalized] at hn
  · intro hS
    have hne : fixedCode S ≠ ⊥ := by
      intro hh
      have hdim := (finrank_fixedCode S hS).2
      rw [hh, finrank_bot] at hdim
      exact (Nat.ne_of_gt (Nat.pow_pos (by decide : 0 < (2 : ℕ)))) hdim.symm
    obtain ⟨v, hv, hvne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    let m := ∑ i, ‖v i‖ ^ 2
    have hm : 0 < m := by
      obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
        by_contra! h
        exact hvne (funext h)
      exact Finset.sum_pos' (fun j _ => sq_nonneg _) ⟨i, Finset.mem_univ i, by positivity⟩
    let c : ℂ := (Real.sqrt m : ℂ)⁻¹
    refine ⟨c • v, (fixedCode S).smul_mem c hv, ?_⟩
    have hc : ‖c‖ ^ 2 = m⁻¹ := by
      simp [c, norm_inv, inv_pow, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg m),
        Real.sq_sqrt hm.le]
    simp only [Normalized, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, ← Finset.mul_sum]
    change ‖c‖ ^ 2 * m = 1
    rw [hc, inv_mul_cancel₀ hm.ne']

/-- A subgroup with full binary rank and no negative identity fixes a unique pure-state ray. -/
theorem unique_normalized_fixedCode {n : ℕ} (S : Subgroup (PauliElem n))
    (hS : minusI n ∉ S) (hr : Module.finrank (ZMod 2) (binarySubspace S) = n) :
    ∃ ψ : QState (Reg n), ψ ∈ fixedCode S ∧ Normalized ψ ∧
      ∀ φ : QState (Reg n), φ ∈ fixedCode S → Normalized φ →
        ∃ c : ℂ, ‖c‖ = 1 ∧ φ = c • ψ := by
  obtain ⟨ψ, hψ, hnψ⟩ := (exists_normalized_fixedCode_iff S).mpr hS
  refine ⟨ψ, hψ, hnψ, ?_⟩
  have hψne : ψ ≠ 0 := by
    intro hz
    simp [hz, Normalized] at hnψ
  have hdim : Module.finrank ℂ (fixedCode S) = 1 := by
    simp [(finrank_fixedCode S hS).2, hr]
  have hatom := Submodule.isAtom_iff_finrank_eq_one.mpr hdim
  have hspan : fixedCode S = ℂ ∙ ψ := by
    have hle : (ℂ ∙ ψ : Submodule ℂ (QState (Reg n))) ≤ fixedCode S :=
      (Submodule.span_singleton_le_iff_mem ψ _).mpr hψ
    have hne : (ℂ ∙ ψ : Submodule ℂ (QState (Reg n))) ≠ ⊥ := by
      intro hbot
      have hm := Submodule.mem_span_singleton_self (R := ℂ) ψ
      rw [hbot, Submodule.mem_bot] at hm
      exact hψne hm
    exact le_antisymm ((isAtom_iff_le_of_ge.mp hatom).2 _ hne hle) hle
  intro φ hφ hnφ
  rw [hspan, Submodule.mem_span_singleton] at hφ
  obtain ⟨c, rfl⟩ := hφ
  exact ⟨c, norm_eq_one_of_normalized_smul ψ c hnψ hnφ, rfl⟩

/-- The zero-qubit code is one-dimensional whenever its subgroup excludes negative identity. -/
theorem finrank_fixedCode_empty (S : Subgroup (PauliElem 0)) (hS : minusI 0 ∉ S) :
    Module.finrank ℂ (fixedCode S) = 1 := by
  simp [(finrank_fixedCode S hS).2]

end Qatlib.Concepts.CliffordTheory.PauliGroup
