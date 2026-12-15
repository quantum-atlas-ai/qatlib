/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Coding.Topology.TopologicalComp.JonesRep.ArtinLift
public import Mathlib.LinearAlgebra.Eigenspace.Semisimple
public import Mathlib.LinearAlgebra.Eigenspace.Zero
public import Mathlib.Algebra.Polynomial.RingDivision

@[expose] public section

/-!
# Jones sector multiplicities, irreducibility and phase equivalence

The rank and nullity of a Temperley–Lieb projection give the two algebraic multiplicities of
its Jones generator. A cyclic vector spanning the range of a rank-one projection certifies
irreducibility. For a second braid action, a fixed unitary identification and a common phase
on the generators suffice to compare the actions on every braid. These criteria apply to the
sector comparisons in [FreedmanLarsenWang2000], Theorems 3.1 and 3.2. They require the sector
projections or the generator comparison as input, including when the second action comes
from a modular functor. Rephasing also yields the bracket crossing formula of [Jordan2008],
Equation (3.12), with each Temperley–Lieb generator scaled by the loop value.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Concepts.TopologicalComp.JonesRep

open Module Module.End Polynomial

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
variable {n : ℕ} {q β γ : ℂ}

/-- The characteristic roots of a Jones generator have algebraic multiplicities equal to
the rank and nullity of its projection, respectively, when the two roots are distinct. -/
theorem crossing_multiplicities (P : ProjectionSystem n V γ) (hq : star q * q = 1)
    (hβ : (1 + q) ^ 2 = q * β) (hγ : γ * β = 1) (hq' : q ≠ -1) (i : Fin (n - 1)) :
    let A : Module.End ℂ V := P.representation hq hβ hγ (crossing i)
    A.charpoly.rootMultiplicity (-1) = finrank ℂ (LinearMap.range (P.proj i)) ∧
      A.charpoly.rootMultiplicity q = finrank ℂ (LinearMap.ker (P.proj i)) := by
  dsimp only
  rw [P.representation_crossing]
  let A := jonesGen q (P.proj i)
  change A.charpoly.rootMultiplicity _ = _ ∧ A.charpoly.rootMultiplicity _ = _
  have hsf : Squarefree ((X - C q) * (X - C (-1 : ℂ))) :=
    squarefree_mul_iff.mpr
      ⟨(isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hq').isUnit).isRelPrime,
       (prime_X_sub_C q).squarefree, (prime_X_sub_C (-1 : ℂ)).squarefree⟩
  have hsem : A.IsSemisimple := by
    apply isSemisimple_of_squarefree_aeval_eq_zero hsf
    simpa only [map_mul, map_add, map_sub, aeval_X, aeval_C, map_neg, map_one, sub_neg_eq_add,
      Algebra.algebraMap_eq_smul_one] using
      jonesGen_quadratic q (P.proj i) (P.idem i)
  have hmult (a : ℂ) : A.charpoly.rootMultiplicity a = finrank ℂ (A.eigenspace a) := by
    rw [← LinearMap.finrank_maxGenEigenspace_eq,
      hsem.isFinitelySemisimple.maxGenEigenspace_eq_eigenspace]
  rw [hmult, hmult, eigenspace_jonesGen_q q _ hq',
    eigenspace_jonesGen_neg_one q _ (P.idem i) hq', ← range_eq_ker_sub_one _ (P.idem i)]
  exact ⟨rfl, rfl⟩

/-- All positive crossings have the same characteristic polynomial, hence the multiplicities
can be computed from the projection at any one crossing. -/
theorem crossing_charpoly_eq (P : ProjectionSystem n V γ) (hq : star q * q = 1)
    (hβ : (1 + q) ^ 2 = q * β) (hγ : γ * β = 1) (i j : Fin (n - 1)) :
    (P.representation hq hβ hγ (crossing i) : Module.End ℂ V).charpoly =
      (P.representation hq hβ hγ (crossing j) : Module.End ℂ V).charpoly := by
  obtain ⟨b, hb⟩ := isConj_iff.mp (crossing_is_conj i j)
  let ρ := P.representation hq hβ hγ
  change (ρ (crossing i) : Module.End ℂ V).charpoly = (ρ (crossing j) : Module.End ℂ V).charpoly
  have hmul : (ρ b : Module.End ℂ V) * (ρ (crossing i) : Module.End ℂ V) =
      (ρ (crossing j) : Module.End ℂ V) * (ρ b : Module.End ℂ V) := by
    have h' : b * crossing i = crossing j * b := by
      have h2 := congrArg (· * b) hb
      rwa [mul_assoc, inv_mul_cancel, mul_one] at h2
    have h : ρ b * ρ (crossing i) = ρ (crossing j) * ρ b := by
      rw [← map_mul, ← map_mul, h']
    simpa only [Submonoid.coe_mul] using
      congrArg (fun u : unitary (Module.End ℂ V) => (u : Module.End ℂ V)) h
  have hconj : (ρ (crossing j) : Module.End ℂ V) =
      (ρ b : Module.End ℂ V) * (ρ (crossing i) : Module.End ℂ V) *
        star (ρ b : Module.End ℂ V) := by
    rw [hmul, mul_assoc, Unitary.mul_star_self_of_mem (ρ b).prop, mul_one]
  let e : V ≃ₗ[ℂ] V :=
    { (ρ b : Module.End ℂ V) with
      invFun := ⇑(star (ρ b : Module.End ℂ V))
      left_inv := fun x => by
        have h := congrFun (congrArg DFunLike.coe (Unitary.star_mul_self_of_mem (ρ b).prop)) x
        rwa [Module.End.mul_apply, Module.End.one_apply] at h
      right_inv := fun x => by
        have h := congrFun (congrArg DFunLike.coe (Unitary.mul_star_self_of_mem (ρ b).prop)) x
        rwa [Module.End.mul_apply, Module.End.one_apply] at h }
  have hconj' : (ρ (crossing j) : Module.End ℂ V) =
      e.conj (ρ (crossing i) : Module.End ℂ V) := by
    ext x
    rw [LinearEquiv.conj_apply_apply]
    show (ρ (crossing j) : Module.End ℂ V) x =
      (ρ b : Module.End ℂ V) ((ρ (crossing i) : Module.End ℂ V) (star (ρ b : Module.End ℂ V) x))
    have h := congrFun (congrArg DFunLike.coe hconj) x
    rw [Module.End.mul_apply, Module.End.mul_apply] at h
    exact h
  rw [hconj', LinearEquiv.charpoly_conj]

/-- A nonzero proper projection gives precisely the Jones eigenvalue labels `q` and `-1`. -/
theorem crossing_has_eigenvalue_iff (P : ProjectionSystem n V γ) (hq : star q * q = 1)
    (hβ : (1 + q) ^ 2 = q * β) (hγ : γ * β = 1) (i : Fin (n - 1))
    (h₀ : P.proj i ≠ 0) (h₁ : P.proj i ≠ 1) (a : ℂ) :
    HasEigenvalue (P.representation hq hβ hγ (crossing i) : Module.End ℂ V) a ↔
      a = q ∨ a = -1 := by
  rw [P.representation_crossing]
  refine ⟨jonesGen_eigenvalue_mem q _ (P.idem i), ?_⟩
  have h := jonesGen_hasEigenvalue_both q (P.proj i) (P.idem i) h₀ h₁
  rintro (rfl | rfl)
  · exact h.1
  · exact h.2

/-- A word of Temperley–Lieb projections acts by composition, with the last letter applied first. -/
def projectionWord (P : ProjectionSystem n V γ) (w : List (Fin (n - 1))) (x : V) : V :=
  w.foldr (fun i y => P.proj i y) x

/-- If a rank-one projection's image vector is cyclic for projection words, the Jones
representation on the sector is irreducible. -/
theorem irreducible_of_cyclic_projection (P : ProjectionSystem n V γ)
    (hq : star q * q = 1) (hβ : (1 + q) ^ 2 = q * β) (hγ : γ * β = 1) (hq' : q ≠ -1)
    (k : Fin (n - 1)) (v : V) (hv : P.proj k v = v)
    (hrank : LinearMap.range (P.proj k) ≤ ℂ ∙ v)
    (hcyc : Submodule.span ℂ (Set.range fun w => projectionWord P w v) = ⊤)
    (S : Submodule ℂ V)
    (hS : ∀ (b : BraidGroup n) (x : V), x ∈ S →
      (P.representation hq hβ hγ b : Module.End ℂ V) x ∈ S) :
    S = ⊥ ∨ S = ⊤ := by
  have hne : (1 + q : ℂ) ≠ 0 := by
    intro hz
    apply hq'
    linear_combination hz
  have hproj (i : Fin (n - 1)) (x : V) (hx : x ∈ S) : P.proj i x ∈ S := by
    have hj := hS (crossing i) x hx
    rw [P.representation_crossing, jonesGen_apply] at hj
    have h := S.sub_mem (S.smul_mem q hx) hj
    rw [sub_sub_cancel] at h
    simpa [smul_smul, inv_mul_cancel₀ hne] using S.smul_mem (1 + q)⁻¹ h
  have hspan (T : Submodule ℂ V) (hT : ∀ i x, x ∈ T → P.proj i x ∈ T)
      (hvT : v ∈ T) : T = ⊤ := by
    apply top_unique
    rw [← hcyc, Submodule.span_le]
    rintro _ ⟨w, rfl⟩
    induction w with
    | nil => exact hvT
    | cons i w ih => exact hT i _ ih
  by_cases hperp : v ∈ Sᗮ
  · left
    apply S.orthogonal_eq_top_iff.mp
    apply hspan Sᗮ _ hperp
    intro i x hx
    rw [S.mem_orthogonal]
    intro y hy
    rw [← LinearMap.adjoint_inner_left]
    change inner ℂ (star (P.proj i) y) x = 0
    rw [P.selfAdjoint]
    exact Submodule.inner_right_of_mem_orthogonal (hproj i y hy) hx
  · right
    apply hspan S hproj
    rw [S.mem_orthogonal'] at hperp
    push Not at hperp
    obtain ⟨x, hx, hn⟩ := hperp
    have hpx : P.proj k x ≠ 0 := by
      intro hz
      apply hn
      have h := LinearMap.adjoint_inner_left (P.proj k) x v
      change inner ℂ (star (P.proj k) v) x = _ at h
      simpa [P.selfAdjoint, hv, hz] using h
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp
      (hrank (LinearMap.mem_range_self (P.proj k) x))
    have ha₀ : a ≠ 0 := by
      rintro rfl
      exact hpx (by simpa using ha.symm)
    have h := S.smul_mem a⁻¹ (hproj k x hx)
    rwa [← ha, smul_smul, inv_mul_cancel₀ ha₀, one_smul] at h

/-- The phase character takes a positive crossing to a common unit complex phase and an
inverse crossing to its inverse. -/
def phaseCharacter (n : ℕ) (a : unitary ℂ) : BraidGroup n →* unitary ℂ :=
  liftBraids (fun _ => a) (fun _ _ _ => rfl) (fun _ _ _ => rfl)

/-- Rephasing each positive crossing by a common phase gives a unitary braid action. -/
def phaseTwist (a : unitary ℂ) (σ : BraidGroup n →* unitary (Module.End ℂ V)) :
    BraidGroup n →* unitary (Module.End ℂ V) where
  toFun b := phaseCharacter n a b • σ b
  map_one' := by simp
  map_mul' b c := Subtype.ext <| by
    change (↑(phaseCharacter n a (b * c)) : ℂ) • ↑(σ (b * c)) =
      ((↑(phaseCharacter n a b) : ℂ) • (σ b : Module.End ℂ V)) *
        ((↑(phaseCharacter n a c) : ℂ) • (σ c : Module.End ℂ V))
    simp only [map_mul, Submonoid.coe_mul, smul_mul_assoc, mul_smul_comm, smul_smul]
    rw [mul_comm (↑(phaseCharacter n a b) : ℂ) (↑(phaseCharacter n a c) : ℂ)]

/-- The phase-twisted action on a crossing is the original action scaled by the common phase. -/
@[simp] theorem phase_twist_crossing (a : unitary ℂ)
    (σ : BraidGroup n →* unitary (Module.End ℂ V)) (i : Fin (n - 1)) :
    (phaseTwist a σ (crossing i) : Module.End ℂ V) =
      (a : ℂ) • (σ (crossing i) : Module.End ℂ V) := by
  simp [phaseTwist, phaseCharacter, Submonoid.smul_def]

/-- For `q = A⁻⁴`, rephasing positive Jones crossings by `A³` gives the Kauffman bracket
normalization `A⁻¹ • 1 + A • (D • Pᵢ)`, where `D = -A² - A⁻²`. -/
theorem phase_twist_crossing_kauffman (A : unitary ℂ) (P : ProjectionSystem n V γ)
    (hq : star q * q = 1) (hβ : (1 + q) ^ 2 = q * β) (hγ : γ * β = 1)
    (hparam : q = (A : ℂ)⁻¹ ^ 4) (i : Fin (n - 1)) :
    (phaseTwist (A ^ 3) (P.representation hq hβ hγ) (crossing i) : Module.End ℂ V) =
      (A : ℂ)⁻¹ • (1 : Module.End ℂ V) +
        (A : ℂ) • ((-(A : ℂ) ^ 2 - (A : ℂ)⁻¹ ^ 2) • P.proj i) := by
  rw [phase_twist_crossing, P.representation_crossing]
  let a : ℂ := A
  have ha : a ≠ 0 := (Unitary.isUnit_coe (U := A)).ne_zero
  have h₁ : a ^ 3 * q = a⁻¹ := by
    rw [hparam]
    change a ^ 3 * a⁻¹ ^ 4 = a⁻¹
    field_simp [ha]
  have h₂ : -(a ^ 3 * (1 + q)) = a * (-a ^ 2 - a⁻¹ ^ 2) := by
    rw [hparam]
    change -(a ^ 3 * (1 + a⁻¹ ^ 4)) = a * (-a ^ 2 - a⁻¹ ^ 2)
    field_simp [ha]
    ring
  change a ^ 3 • jonesGen q (P.proj i) =
    a⁻¹ • (1 : Module.End ℂ V) + a • ((-a ^ 2 - a⁻¹ ^ 2) • P.proj i)
  rw [jonesGen, smul_sub, smul_smul, smul_smul, h₁, sub_eq_add_neg, ← neg_smul, h₂, smul_smul]

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]

/-- A unitary change of sector coordinates and a common generator phase extend an
intertwining identity to every braid, including inverses. -/
theorem sector_equivalence_of_generator_match
    (ρ : BraidGroup n →* unitary (Module.End ℂ V))
    (σ : BraidGroup n →* unitary (Module.End ℂ W)) (U : V ≃ₗᵢ[ℂ] W)
    (a : unitary ℂ)
    (h : ∀ i, U.toLinearEquiv.conjAlgEquiv ℂ (ρ (crossing i) : Module.End ℂ V) =
      (a : ℂ) • (σ (crossing i) : Module.End ℂ W)) (b : BraidGroup n) :
    U.toLinearEquiv.conjAlgEquiv ℂ (ρ b : Module.End ℂ V) =
      (phaseCharacter n a b : ℂ) • (σ b : Module.End ℂ W) := by
  let f := (U.toLinearEquiv.conjAlgEquiv ℂ).toMonoidHom.comp
    ((unitary (Module.End ℂ V)).subtype.comp ρ)
  let g := (unitary (Module.End ℂ W)).subtype.comp (phaseTwist a σ)
  have heq : f = g := by
    apply braid_hom_ext
    intro i
    simpa [f, g] using h i
  exact DFunLike.congr_fun heq b

end Qatlib.Concepts.TopologicalComp.JonesRep
