/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Mathlib.FieldTheory.Finite.Trace
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.GroupTheory.Coset.Basic
import Mathlib.Tactic

/-!
# Affine rational points of the Hermitian curve

[GuJordan2025], Appendix A.4, Eq. (19), evaluates a code on all affine solutions
to y^q + y = x^(q+1) over the quadratic extension of the q-element field. The left
and right sides are the trace and norm in the extension. Every fixed x has exactly
q choices of y, including in characteristic two.
-/

@[expose] public section

noncomputable section

namespace Qatlib.Papers.AlgGeomCode25.MainResults

variable (K L : Type*) [Field K] [Field L] [Fintype K] [Fintype L] [Algebra K L]

private theorem norm_exponent (q : ℕ) (hq : 1 < q) : (q ^ 2 - 1) / (q - 1) = q + 1 := by
  obtain ⟨k, hk⟩ : ∃ k, q = k + 2 := ⟨q-2, by omega⟩
  subst q
  have he : (k+2)^2 - 1 = (k+3)*(k+1) := by
    have h : (k+2)^2 = (k+3)*(k+1) + 1 := by ring
    omega
  rw [he]
  simp

/-- Over the actual quadratic extension, the affine equation is equivalent to
an equality in the base field between trace and norm. -/
theorem hermitian_affine_iff (hd : Module.finrank K L = 2) (x y : L) :
    y ^ Nat.card K + y = x ^ (Nat.card K + 1) ↔ Algebra.trace K L y = Algebra.norm K x := by
  have hq : 1 < Nat.card K := by rw [Nat.card_eq_fintype_card]; exact Fintype.one_lt_card
  have hcard : Nat.card L = Nat.card K ^ 2 := by
    rw [Module.natCard_eq_pow_finrank (K := K), hd]
  have ht := FiniteField.algebraMap_trace_eq_sum_pow K L y
  have hn := FiniteField.algebraMap_norm_eq_pow (K := K) (K' := L) (x := x)
  rw [hcard, norm_exponent _ hq] at hn
  rw [← (algebraMap K L).injective.eq_iff, ht, hn, hd]
  simp [Finset.sum_range_succ, add_comm]

/-- The number of affine rational points is q³ when the base field has size q.
Both field structure and the quadratic degree are explicit hypotheses. -/
theorem hermitian_affine_card (hd : Module.finrank K L = 2) :
    Nat.card {p : L × L // p.2 ^ Nat.card K + p.2 = p.1 ^ (Nat.card K + 1)} =
      Nat.card K ^ 3 := by
  classical
  let tr := Algebra.trace K L
  have hsur : Function.Surjective tr := Algebra.trace_surjective K L
  have hdim := tr.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hsur, finrank_top, Module.finrank_self, hd] at hdim
  have hk : Module.finrank K (LinearMap.ker tr) = 1 := by omega
  let equiv : {p : L × L // p.2 ^ Nat.card K + p.2 = p.1 ^ (Nat.card K + 1)} ≃
      Σ x : L, {y : L // tr y = Algebra.norm K x} :=
    { toFun := fun p => ⟨p.val.1, p.val.2, (hermitian_affine_iff K L hd _ _).mp p.property⟩
      invFun := fun p => ⟨(p.1,p.2.val), (hermitian_affine_iff K L hd _ _).mpr p.2.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hf (x : L) : Nat.card {y : L // tr y = Algebra.norm K x} = Nat.card K := by
    have e := AddMonoidHom.fiberEquivKerOfSurjective (f := tr.toAddMonoidHom) hsur (Algebra.norm K x)
    calc
      _ = Nat.card (LinearMap.ker tr) := Nat.card_congr e
      _ = _ := by rw [Module.natCard_eq_pow_finrank (K := K), hk, pow_one]
  rw [Nat.card_congr equiv, Nat.card_sigma]
  simp only [hf, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card]
  rw [Module.natCard_eq_pow_finrank (K := K) (V := L), hd]
  change Nat.card K ^ 2 * Nat.card K = Nat.card K ^ 3
  ring

omit [Fintype L] [Algebra K L] in
/-- A nonzero homogeneous point with last coordinate zero on the projective curve is a
nonzero scalar multiple of (0,1,0), giving the unique point at infinity. -/
theorem hermitian_point_at_infinity (x y : L) (hxy : x ≠ 0 ∨ y ≠ 0)
    (heq : y ^ Nat.card K * 0 + y * 0 ^ Nat.card K = x ^ (Nat.card K + 1)) :
    ∃ t : L, t ≠ 0 ∧ (x,y,(0 : L)) = (t*0,t*1,t*0) := by
  have hq : Nat.card K ≠ 0 := by rw [Nat.card_eq_fintype_card]; exact Fintype.card_ne_zero
  have hx : x = 0 := by
    simpa [zero_pow hq] using heq.symm
  exact ⟨y, hxy.resolve_left (not_not_intro hx), by simp [hx]⟩

end Qatlib.Papers.AlgGeomCode25.MainResults
