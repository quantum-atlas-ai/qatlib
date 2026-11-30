/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Algebra.Group.AddChar
public import Mathlib.Algebra.Group.MinimalAxioms
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.GroupTheory.Subgroup.Center
public import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.Algebra.Module.NatInt
import Mathlib.Tactic.Abel

/-!
# Class-two coordinate groups

A bilinear correction twists the product on two additive coordinate spaces. For an alternating
correction over `ZMod p`, every `p`th power is trivial. The quadratic scaling of the central
coordinate under linear scaling of the other coordinate is the one used in
[IvanyosSanselmeSantha2007a], Proposition 1 ([source](https://arxiv.org/abs/0707.1260v1)).
The model permits the central coordinate space to contain the derived subgroup properly.
-/

@[expose] public section

namespace Qatlib.Foundations.NilpotentGroups.ClassTwo

open scoped commutatorElement

/-- The derived subgroup lies in the center, so the nilpotency class is at most two. -/
def CentralCommutators (G : Type*) [Group G] : Prop :=
  ⁅(⊤ : Subgroup G), (⊤ : Subgroup G)⁆ ≤ Subgroup.center G

/-- The derived-subgroup condition is equivalent to centrality of each element commutator. -/
theorem central_commutators_iff (G : Type*) [Group G] :
    CentralCommutators G ↔ ∀ x y : G, ⁅x, y⁆ ∈ Subgroup.center G := by
  rw [CentralCommutators, Subgroup.commutator_le]
  simp only [Subgroup.mem_top, true_implies]

/-- Two elements represent the same normal coset exactly when they differ by a right factor
in the subgroup. -/
theorem coset_eq_iff {G : Type*} [Group G] (N : Subgroup G) [N.Normal] (x y : G) :
    (x : G ⧸ N) = (y : G ⧸ N) ↔ ∃ n ∈ N, x * n = y :=
  QuotientGroup.mk'_eq_mk' (N := N)

variable {R V W : Type*} [CommRing R] [AddCommGroup V] [AddCommGroup W]
variable [Module R V] [Module R W]

/-- Coordinates with a bilinear correction `B` in the central component of multiplication. -/
@[ext] structure Coordinates (B : V →ₗ[R] V →ₗ[R] W) where
  /-- The vector coordinate of an element modulo the central coordinate space. -/
  vector : V
  /-- The central coordinate of an element. -/
  central : W

variable {B : V →ₗ[R] V →ₗ[R] W}

instance : One (Coordinates B) := ⟨⟨0, 0⟩⟩

instance : Mul (Coordinates B) :=
  ⟨fun x y => ⟨x.vector + y.vector, x.central + y.central + B x.vector y.vector⟩⟩

instance : Inv (Coordinates B) :=
  ⟨fun x => ⟨-x.vector, -x.central + B x.vector x.vector⟩⟩

/-- Multiplication adds vector coordinates. -/
@[simp] theorem mul_vector (x y : Coordinates B) : (x * y).vector = x.vector + y.vector := rfl

/-- Multiplication adds the central coordinates and the bilinear correction. -/
@[simp] theorem mul_central (x y : Coordinates B) :
    (x * y).central = x.central + y.central + B x.vector y.vector := rfl

/-- Inversion negates the vector coordinate. -/
@[simp] theorem inv_vector (x : Coordinates B) : x⁻¹.vector = -x.vector := rfl

/-- The central coordinate of the inverse includes the diagonal correction. -/
@[simp] theorem inv_central (x : Coordinates B) :
    x⁻¹.central = -x.central + B x.vector x.vector := rfl

/-- The identity has zero vector coordinate. -/
@[simp] theorem one_vector : (1 : Coordinates B).vector = 0 := rfl

/-- The identity has zero central coordinate. -/
@[simp] theorem one_central : (1 : Coordinates B).central = 0 := rfl

instance : Group (Coordinates B) := Group.ofLeftAxioms
  (fun x y z => by ext <;> simp <;> abel)
  (fun x => by ext <;> simp)
  (fun x => by ext <;> simp)

/-- An element with zero vector coordinate commutes with every coordinate element. -/
theorem mem_center_of_vector_eq_zero (x : Coordinates B) (hx : x.vector = 0) :
    x ∈ Subgroup.center (Coordinates B) := by
  rw [Subgroup.mem_center_iff]
  intro y
  ext <;> simp [hx, add_comm]

/-- The bilinear coordinate group has central commutators. -/
theorem coordinates_central_commutators : CentralCommutators (Coordinates B) := by
  rw [central_commutators_iff]
  intro x y
  apply mem_center_of_vector_eq_zero
  simp only [commutatorElement_def, mul_vector, inv_vector]
  abel

/-- The central component of the commutator is the antisymmetrization of the product correction. -/
theorem commutator_coordinates (x y : Coordinates B) :
    ⁅x, y⁆ = ⟨0, B x.vector y.vector - B y.vector x.vector⟩ := by
  apply Coordinates.ext
  · simp only [commutatorElement_def, mul_vector, inv_vector]
    abel
  · simp [commutatorElement_def]
    abel

/-- The central factor embeds additively as elements with zero vector coordinate. -/
def centralInclusion : Multiplicative W →* Coordinates B where
  toFun z := ⟨0, z.toAdd⟩
  map_one' := rfl
  map_mul' z z' := by ext <;> simp

/-- Every element has a unique ordered vector factor and central factor. -/
theorem coordinate_normal_form (g : Coordinates B) :
    ∃! xz : V × W, (⟨xz.1, 0⟩ : Coordinates B) * ⟨0, xz.2⟩ = g := by
  refine ⟨(g.vector, g.central), ?_, ?_⟩
  · ext <;> simp
  · intro xz h
    apply Prod.ext
    · simpa using congrArg Coordinates.vector h
    · simpa using congrArg Coordinates.central h

/-- Over an alternating correction every power multiplies both coordinates by its exponent. -/
theorem pow_coordinates (hB : ∀ v : V, B v v = 0) (g : Coordinates B) (n : ℕ) :
    g ^ n = ⟨n • g.vector, n • g.central⟩ := by
  induction n with
  | zero => ext <;> simp
  | succ n ih =>
    rw [pow_succ, ih]
    ext <;> simp [succ_nsmul, hB]

/-- Over `ZMod p`, an alternating correction gives a group of exponent dividing `p`. -/
theorem pow_eq_one_of_zmod {p : ℕ} {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    [Module (ZMod p) X] [Module (ZMod p) Y] {C : X →ₗ[ZMod p] X →ₗ[ZMod p] Y}
    (hC : ∀ x : X, C x x = 0) (g : Coordinates C) : g ^ p = 1 := by
  rw [pow_coordinates hC]
  ext <;> simp [← Nat.cast_smul_eq_nsmul (ZMod p)]

/-- The coordinate dilation scales the vector linearly and the central coordinate quadratically. -/
def scale (j : R) (x : Coordinates B) : Coordinates B := ⟨j • x.vector, (j * j) • x.central⟩

/-- Coordinate dilation preserves the twisted product. -/
theorem scale_mul (j : R) (x y : Coordinates B) : scale j (x * y) = scale j x * scale j y := by
  ext <;> simp [scale, smul_add, smul_smul]

/-- Successive dilations multiply their parameters. -/
theorem scale_comp (j k : R) (x : Coordinates B) : scale j (scale k x) = scale (j * k) x := by
  ext <;> simp [scale, smul_smul, mul_mul_mul_comm]

/-- A unit scalar induces a coordinate automorphism with inverse given by dilation by the
inverse scalar. -/
def scaleEquiv (j : Rˣ) : Coordinates B ≃* Coordinates B where
  toFun := scale (j : R)
  invFun := scale (↑j⁻¹ : R)
  left_inv x := by rw [scale_comp, Units.inv_mul]; ext <;> simp [scale]
  right_inv x := by rw [scale_comp, Units.mul_inv]; ext <;> simp [scale]
  map_mul' := scale_mul _

/-- The action on the central factor is scalar multiplication by the square. -/
theorem scale_central (j : Rˣ) (z : W) :
    scaleEquiv (B := B) j (centralInclusion (Multiplicative.ofAdd z)) =
      centralInclusion (Multiplicative.ofAdd ((↑j * ↑j : R) • z)) := by
  ext <;> simp [scaleEquiv, scale, centralInclusion]

/-- An additive character evaluated on the dilated central coordinate picks up the square
of the scalar in its exponent. -/
theorem character_scale {p : ℕ} [NeZero p] {X Y M : Type*} [AddCommGroup X] [AddCommGroup Y]
    [Module (ZMod p) X] [Module (ZMod p) Y] [Monoid M]
    {C : X →ₗ[ZMod p] X →ₗ[ZMod p] Y} (χ : AddChar Y M) (j : (ZMod p)ˣ) (z : Y) :
    χ ((scaleEquiv (B := C) j (centralInclusion (Multiplicative.ofAdd z))).central) =
      χ z ^ ((↑j * ↑j : ZMod p).val) := by
  rw [scale_central]
  change χ ((↑j * ↑j : ZMod p) • z) = _
  rw [← AddChar.map_nsmul_eq_pow, ← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val]

/-- A character trivial on a central-coordinate subgroup takes the same value on any two
representatives of its normal coset. -/
theorem character_eq_of_coset_eq {M : Type*} [Monoid M] (χ : AddChar W M)
    (N : Subgroup (Coordinates B)) [N.Normal]
    (hN : ∀ n ∈ N, n.vector = 0 ∧ χ n.central = 1)
    (x y : Coordinates B) (hxy : (x : Coordinates B ⧸ N) = (y : Coordinates B ⧸ N)) :
    χ x.central = χ y.central := by
  obtain ⟨n, hn, rfl⟩ := (coset_eq_iff N x y).mp hxy
  obtain ⟨hv, hχ⟩ := hN n hn
  simp [hv, AddChar.map_add_eq_mul, hχ]

end Qatlib.Foundations.NilpotentGroups.ClassTwo
