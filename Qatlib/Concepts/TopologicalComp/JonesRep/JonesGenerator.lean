/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Module

@[expose] public section

/-!
# Jones generators of Temperley–Lieb projections

The Jones endomorphism `jonesGen q e = q • 1 - (1 + q) • e` attached to a scalar `q` and an
endomorphism `e` of a complex vector space. For a self-adjoint idempotent `e` the generator
satisfies a quadratic relation with roots `q` and `-1`, its `q` and `-1` eigenspaces are the
kernel of `e` and of `e - 1`, and for a unit-modulus parameter the generator is unitary.
Pairs of idempotents satisfying the Temperley–Lieb sandwich relations yield generators
satisfying the braid relation, in the normalization of [FreedmanLarsenWang2000], Theorem 3.1.

These algebraic identities are the toolkit for the Artin braid-group lift in
`Qatlib.Concepts.TopologicalComp.JonesRep.ArtinLift`; no fusion or Young sector is fixed.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Concepts.TopologicalComp.JonesRep

open Module
open Module.End

section Algebra

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- The Jones endomorphism `q • 1 - (1 + q) • e` associated with a scalar `q` and an
endomorphism `e`. -/
def jonesGen (q : ℂ) (e : Module.End ℂ V) : Module.End ℂ V :=
  q • (1 : Module.End ℂ V) - (1 + q) • e

/-- Applying `jonesGen q e` to `x` gives `q • x - (1 + q) • e x`. -/
@[simp] lemma jonesGen_apply (q : ℂ) (e : Module.End ℂ V) (x : V) :
    jonesGen q e x = q • x - (1 + q) • e x := by
  simp [jonesGen]

/-- If `e` is idempotent, `jonesGen q e` satisfies `(jonesGen q e - q • 1) * (jonesGen q e + 1)
= 0`; see [FreedmanLarsenWang2000]. -/
theorem jonesGen_quadratic (q : ℂ) (e : Module.End ℂ V) (he : e * e = e) :
    (jonesGen q e - q • (1 : Module.End ℂ V)) * (jonesGen q e + 1) = 0 := by
  have hee : ∀ x : V, e (e x) = e x := fun x => by
    simpa [Module.End.mul_apply] using congrArg (fun f : Module.End ℂ V => f x) he
  ext x
  have hx1 : (1 + q) • x = q • x + x := by module
  have hY : (jonesGen q e + 1) x = (1 + q) • (x - e x) := by
    rw [LinearMap.add_apply, Module.End.one_apply, jonesGen_apply, smul_sub, hx1]
    abel
  rw [Module.End.mul_apply, hY]
  have heY : e ((1 + q) • (x - e x)) = 0 := by
    rw [map_smul, map_sub, hee, sub_self, smul_zero]
  rw [LinearMap.sub_apply, jonesGen_apply, heY, smul_zero, sub_zero,
    LinearMap.smul_apply, Module.End.one_apply, sub_self, LinearMap.zero_apply]

/-- Every eigenvalue of a Jones generator associated with an idempotent is either `q` or `-1`;
see [FreedmanLarsenWang2000]. -/
theorem jonesGen_eigenvalue_mem (q : ℂ) (e : Module.End ℂ V) (he : e * e = e)
    {μ : ℂ} (hμ : HasEigenvalue (jonesGen q e) μ) : μ = q ∨ μ = -1 := by
  obtain ⟨x, hx⟩ := Module.End.HasEigenvalue.exists_hasEigenvector hμ
  have hx' := Module.End.hasEigenvector_iff.mp hx
  have hxne : x ≠ 0 := hx'.2
  have hMx : jonesGen q e x = μ • x := (Module.End.mem_eigenspace_iff).mp hx'.1
  have hquad : (jonesGen q e - q • (1 : Module.End ℂ V))
      ((jonesGen q e + 1) x) = 0 := by
    have := congrArg (fun f : Module.End ℂ V => f x) (jonesGen_quadratic q e he)
    simpa using this
  have h1 : (jonesGen q e + 1) x = (μ + 1) • x := by
    rw [LinearMap.add_apply, Module.End.one_apply, hMx, add_smul, one_smul]
  have h2 : (jonesGen q e - q • (1 : Module.End ℂ V)) x = (μ - q) • x := by
    rw [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, hMx,
      sub_smul]
  rw [h1, map_smul, h2, smul_smul] at hquad
  have hprod : (μ + 1) * (μ - q) = 0 := by
    rcases smul_eq_zero.mp hquad with h | h
    · exact h
    · exact absurd h hxne
  rcases mul_eq_zero.mp hprod with h | h
  · exact Or.inr (by linear_combination h)
  · exact Or.inl (by linear_combination h)

/-- If `q ≠ -1`, the `q` eigenspace of `jonesGen q e` is the kernel of `e`; see
[FreedmanLarsenWang2000]. -/
theorem eigenspace_jonesGen_q (q : ℂ) (e : Module.End ℂ V) (hq : q ≠ -1) :
    eigenspace (jonesGen q e) q = LinearMap.ker e := by
  ext x
  rw [Module.End.mem_eigenspace_iff, LinearMap.mem_ker]
  constructor
  · intro h
    have h' : q • x - (1 + q) • e x = q • x := h
    have h0 : (1 + q) • e x = 0 := sub_eq_self.mp h'
    rcases smul_eq_zero.mp h0 with h1 | h1
    · exact absurd h1 (by
        intro hzero
        exact hq (by linear_combination hzero))
    · exact h1
  · intro h
    rw [jonesGen_apply, h, smul_zero, sub_zero]

/-- If `e` is idempotent and `q ≠ -1`, the `-1` eigenspace of `jonesGen q e` is the fixed
subspace `LinearMap.ker (e - 1)`; see [FreedmanLarsenWang2000]. -/
theorem eigenspace_jonesGen_neg_one (q : ℂ) (e : Module.End ℂ V) (_he : e * e = e)
    (hq : q ≠ -1) :
    eigenspace (jonesGen q e) (-1) = LinearMap.ker (e - 1) := by
  have hq' : (1 + q) ≠ 0 := by
    intro h0
    exact hq (by linear_combination h0)
  ext x
  rw [Module.End.mem_eigenspace_iff, LinearMap.mem_ker, LinearMap.sub_apply,
    Module.End.one_apply, sub_eq_zero]
  constructor
  · intro h
    have h' : q • x - (1 + q) • e x = (-1 : ℂ) • x := h
    rw [neg_one_smul] at h'
    have h3 : q • x = -x + (1 + q) • e x := sub_eq_iff_eq_add.mp h'
    have h4 : q • x + x = (1 + q) • x := by module
    have h5 : q • x + x = (1 + q) • e x := by
      rw [h3]
      abel
    have key : (1 + q) • e x = (1 + q) • x := by
      rw [← h4, h5]
    have hxe : e x = x := by
      have hinj := congrArg (fun y : V => (1 + q)⁻¹ • y) key
      simpa [smul_smul, inv_mul_cancel₀ hq'] using hinj
    exact hxe
  · intro h
    rw [jonesGen_apply, h, neg_one_smul]
    module

/-- The range of an idempotent endomorphism is its fixed subspace. -/
lemma range_eq_ker_sub_one (e : Module.End ℂ V) (he : e * e = e) :
    LinearMap.range e = LinearMap.ker (e - 1) := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    rw [LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero]
    simpa [Module.End.mul_apply] using congrArg (fun f : Module.End ℂ V => f y) he
  · intro hx
    rw [LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero] at hx
    exact ⟨x, hx⟩

/-- If an idempotent is neither zero nor the identity, its Jones generator possesses both `q`
and `-1` as eigenvalues; see [FreedmanLarsenWang2000]. -/
theorem jonesGen_hasEigenvalue_both (q : ℂ) (e : Module.End ℂ V) (he : e * e = e)
    (hne0 : e ≠ 0) (hne1 : e ≠ 1) :
    HasEigenvalue (jonesGen q e) q ∧ HasEigenvalue (jonesGen q e) (-1) := by
  have hee : ∀ x : V, e (e x) = e x := fun x => by
    simpa [Module.End.mul_apply] using congrArg (fun f : Module.End ℂ V => f x) he
  constructor
  · obtain ⟨x, hx⟩ : ∃ x : V, e x ≠ x := by
      by_contra h
      push Not at h
      exact hne1 (by ext x; exact h x)
    have hne : x - e x ≠ 0 := by
      intro hzero
      exact hx (sub_eq_zero.mp hzero).symm
    refine Module.End.hasEigenvalue_of_hasEigenvector
      (Module.End.hasEigenvector_iff.mpr ⟨?_, hne⟩)
    rw [Module.End.mem_eigenspace_iff, jonesGen_apply]
    have hker : e (x - e x) = 0 := by
      rw [map_sub, hee, sub_self]
    rw [hker, smul_zero, sub_zero]
  · obtain ⟨x, hx⟩ : ∃ x : V, e x ≠ 0 := by
      by_contra h
      push Not at h
      exact hne0 (by ext x; exact h x)
    refine Module.End.hasEigenvalue_of_hasEigenvector
      (Module.End.hasEigenvector_iff.mpr ⟨?_, hx⟩)
    rw [Module.End.mem_eigenspace_iff, jonesGen_apply, hee, neg_one_smul]
    module

/-- For idempotent `e` and reciprocal parameters `r * q = 1`, the product `jonesGen q e *
jonesGen r e` is the identity; see [FreedmanLarsenWang2000]. -/
theorem jonesGen_mul_jonesGen (q r : ℂ) (e : Module.End ℂ V) (he : e * e = e)
    (hrq : r * q = 1) :
    jonesGen q e * jonesGen r e = 1 := by
  have hee : ∀ x : V, e (e x) = e x := fun x => by
    simpa [Module.End.mul_apply] using congrArg (fun f : Module.End ℂ V => f x) he
  have hcoef : r * (1 + q) + (1 + r) * q - (1 + r) * (1 + q) = 0 := by
    linear_combination hrq
  ext x
  simp only [Module.End.mul_apply, jonesGen_apply, map_sub, map_smul, hee]
  rw [show r • (q • x - (1 + q) • e x) - (1 + r) • (q • e x - (1 + q) • e x)
      = (r * q) • x
        - (r * (1 + q) + (1 + r) * q - (1 + r) * (1 + q)) • e x by module]
  rw [hrq, hcoef]
  simp

/-- Two idempotents satisfying the stated Temperley–Lieb and scalar relations yield Jones
generators satisfying the braid relation; see [FreedmanLarsenWang2000]. -/
theorem jonesGen_braid_pair (q β γ : ℂ) (a b : Module.End ℂ V)
    (ha : a * a = a) (hb : b * b = b)
    (haba : a * b * a = γ • a) (hbab : b * a * b = γ • b)
    (hβ : (1 + q) ^ 2 = q * β) (hγ : γ * β = 1) :
    jonesGen q a * jonesGen q b * jonesGen q a =
      jonesGen q b * jonesGen q a * jonesGen q b := by
  have haa : ∀ x : V, a (a x) = a x := fun x => by
    simpa [Module.End.mul_apply] using congrArg (fun f : Module.End ℂ V => f x) ha
  have hbb : ∀ x : V, b (b x) = b x := fun x => by
    simpa [Module.End.mul_apply] using congrArg (fun f : Module.End ℂ V => f x) hb
  have haba' : ∀ x : V, a (b (a x)) = γ • a x := fun x => by
    have h := congrArg (fun f : Module.End ℂ V => f x) haba
    simpa [Module.End.mul_apply] using h
  have hbab' : ∀ x : V, b (a (b x)) = γ • b x := fun x => by
    have h := congrArg (fun f : Module.End ℂ V => f x) hbab
    simpa [Module.End.mul_apply] using h
  have hβγ : β * γ = 1 := by rw [mul_comm]; exact hγ

  have hc3 : (1 + q) * ((1 + q) * ((1 + q) * γ)) = q * (1 + q) := by
    calc (1 + q) * ((1 + q) * ((1 + q) * γ))
        = ((1 + q) * (1 + q) * (1 + q)) * γ := by ring
      _ = ((1 + q) ^ 2 * (1 + q)) * γ := by ring
      _ = ((q * β) * (1 + q)) * γ := by rw [hβ]
      _ = q * (1 + q) * (β * γ) := by ring
      _ = q * (1 + q) := by rw [hβγ]; ring
  ext x
  simp only [Module.End.mul_apply, jonesGen_apply, map_sub, map_smul,
    haa, hbb, haba', hbab']
  simp only [smul_sub, smul_smul, hc3]
  module

end Algebra

section Star

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ V]

/-- For self-adjoint `e`, the adjoint of `jonesGen q e` is `jonesGen (star q) e`; see
[FreedmanLarsenWang2000]. -/
theorem jonesGen_star (q : ℂ) (e : Module.End ℂ V) (hstar : star e = e) :
    star (jonesGen q e) = jonesGen (star q) e := by
  have hstar_add : star (1 + q : ℂ) = 1 + star q := by simp
  rw [jonesGen, jonesGen, star_sub, star_smul, star_smul, hstar_add, star_one, hstar]

/-- For self-adjoint idempotent `e` and `star q * q = 1`, the product of `jonesGen q e` with its
adjoint is the identity; see [FreedmanLarsenWang2000]. -/
theorem jonesGen_mul_star (q : ℂ) (e : Module.End ℂ V) (he : e * e = e)
    (hstar : star e = e) (hq : star q * q = 1) :
    jonesGen q e * star (jonesGen q e) = 1 := by
  rw [jonesGen_star q e hstar]
  exact jonesGen_mul_jonesGen q (star q) e he hq

/-- For self-adjoint idempotent `e` and `star q * q = 1`, the product of the adjoint of
`jonesGen q e` with the generator is the identity; see [FreedmanLarsenWang2000]. -/
theorem jonesGen_star_mul (q : ℂ) (e : Module.End ℂ V) (he : e * e = e)
    (hstar : star e = e) (hq : star q * q = 1) :
    star (jonesGen q e) * jonesGen q e = 1 := by
  rw [jonesGen_star q e hstar]
  exact jonesGen_mul_jonesGen (star q) q e he (by
    rw [mul_comm]; exact hq)

end Star

end Qatlib.Concepts.TopologicalComp.JonesRep
