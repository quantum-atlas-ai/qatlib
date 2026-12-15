/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Algebra.Group.Conj
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.GroupTheory.PresentedGroup
public import Qatlib.Concepts.Coding.Topology.TopologicalComp.JonesRep.JonesGenerator

@[expose] public section

/-!
# Unitary Jones representations of the Artin braid group

An orthogonal Temperley–Lieb projection system on a finite-dimensional complex inner product
space gives a representation of the Artin presentation of the braid group. The generators use
the normalization with eigenvalues `-1` and `q` in [FreedmanLarsenWang2000], Theorem 3.1.
The construction takes the projection system as input, so the dimensions and the choice of a
particular fusion or Young sector are independent of the lift.

See the [paper](https://arxiv.org/abs/quant-ph/0001108v2).
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Concepts.TopologicalComp.JonesRep

/-- The relators of the Artin presentation, with each adjacent and distant pair listed once. -/
inductive ArtinRelator (n : ℕ) : FreeGroup (Fin (n - 1)) → Prop
  | adjacent (i j : Fin (n - 1)) (h : i.val + 1 = j.val) :
      ArtinRelator n
        ((FreeGroup.of i * FreeGroup.of j * FreeGroup.of i) *
          (FreeGroup.of j * FreeGroup.of i * FreeGroup.of j)⁻¹)
  | distant (i j : Fin (n - 1)) (h : i.val + 1 < j.val) :
      ArtinRelator n ((FreeGroup.of i * FreeGroup.of j) * (FreeGroup.of j * FreeGroup.of i)⁻¹)

/-- The braid group on `n` strands in its Artin presentation. -/
abbrev BraidGroup (n : ℕ) := PresentedGroup {r | ArtinRelator n r}

/-- The positive elementary crossing between positions `i` and `i + 1`, indexed from zero. -/
def crossing {n : ℕ} (i : Fin (n - 1)) : BraidGroup n := PresentedGroup.of i

/-- Consecutive elementary crossings satisfy the three-factor Artin relation. -/
theorem crossing_adjacent {n : ℕ} (i j : Fin (n - 1)) (h : i.val + 1 = j.val) :
    crossing i * crossing j * crossing i = crossing j * crossing i * crossing j := by
  have hmem : (FreeGroup.of i * FreeGroup.of j * FreeGroup.of i) *
      (FreeGroup.of j * FreeGroup.of i * FreeGroup.of j)⁻¹ ∈ {r | ArtinRelator n r} :=
    ArtinRelator.adjacent i j h
  simpa only [crossing, PresentedGroup.of, map_mul] using
    PresentedGroup.mk_eq_mk_of_mul_inv_mem hmem

/-- Any two positive elementary crossings in the same braid group are conjugate. -/
theorem crossing_is_conj {n : ℕ} (i j : Fin (n - 1)) : IsConj (crossing i) (crossing j) := by
  have ordered (k : ℕ) :
      ∀ a b : Fin (n - 1), b.val = k → a.val ≤ b.val → IsConj (crossing a) (crossing b) := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro a b hi hab
      by_cases h : a.val = b.val
      · obtain rfl := Fin.ext h
        exact IsConj.refl _
      · let c : Fin (n - 1) := ⟨b.val - 1, by omega⟩
        have hcb : c.val + 1 = b.val := by dsimp [c]; omega
        have hac : a.val ≤ c.val := by omega
        have hc : c.val < k := by omega
        apply (ih c.val hc a c rfl hac).trans
        apply isConj_iff.mpr
        refine ⟨crossing c * crossing b, ?_⟩
        rw [crossing_adjacent c b hcb, mul_assoc (crossing b) (crossing c) (crossing b),
          mul_assoc (crossing b) (crossing c * crossing b), mul_inv_cancel, mul_one]
  rcases le_total i.val j.val with h | h
  · exact ordered j.val i j rfl h
  · exact (ordered i.val j i rfl h).symm

/-- Images satisfying the adjacent braid and distant commutation relations extend to all braids. -/
def liftBraids {n : ℕ} {G : Type*} [Group G] (g : Fin (n - 1) → G)
    (adjacent : ∀ i j, i.val + 1 = j.val → g i * g j * g i = g j * g i * g j)
    (distant : ∀ i j, i.val + 1 < j.val → g i * g j = g j * g i) :
    BraidGroup n →* G :=
  PresentedGroup.toGroup (f := g) fun r hr => by
    change ArtinRelator n r at hr
    cases hr with
    | adjacent i j h => simp [adjacent i j h]
    | distant i j h => simp [distant i j h]

/-- The Artin lift takes each positive crossing to its prescribed image. -/
@[simp] theorem lift_braids_crossing {n : ℕ} {G : Type*} [Group G]
    (g : Fin (n - 1) → G)
    (ha : ∀ i j, i.val + 1 = j.val → g i * g j * g i = g j * g i * g j)
    (hd : ∀ i j, i.val + 1 < j.val → g i * g j = g j * g i) (i : Fin (n - 1)) :
    liftBraids g ha hd (crossing i) = g i := by
  unfold liftBraids crossing
  exact PresentedGroup.toGroup.of _

/-- Homomorphisms from the Artin braid group agree if they agree on elementary crossings. -/
theorem braid_hom_ext {n : ℕ} {M : Type*} [Monoid M] {f g : BraidGroup n →* M}
    (h : ∀ i, f (crossing i) = g (crossing i)) : f = g := by
  have hu : f.toHomUnits = g.toHomUnits := PresentedGroup.ext fun i => Units.ext (h i)
  exact MonoidHom.ext fun b => congrArg (fun F : BraidGroup n →* Mˣ => (F b : M)) hu

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
variable {n : ℕ} {q β γ : ℂ}

/-- Orthogonal Temperley–Lieb projections, with `γ` the coefficient in the sandwich relations. -/
structure ProjectionSystem (n : ℕ) (V : Type*) [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] (γ : ℂ) where
  proj : Fin (n - 1) → Module.End ℂ V
  idem : ∀ i, proj i * proj i = proj i
  selfAdjoint : ∀ i, star (proj i) = proj i
  adjacent : ∀ i j, i.val + 1 = j.val →
    proj i * proj j * proj i = γ • proj i ∧ proj j * proj i * proj j = γ • proj j
  distant : ∀ i j, i.val + 1 < j.val → proj i * proj j = proj j * proj i

namespace ProjectionSystem

/-- Each orthogonal Temperley–Lieb projection gives a unitary Jones generator for a unit phase. -/
def generator (P : ProjectionSystem n V γ) (hq : star q * q = 1) (i : Fin (n - 1)) :
    unitary (Module.End ℂ V) :=
  ⟨jonesGen q (P.proj i), Unitary.mem_iff.mpr
    ⟨jonesGen_star_mul q _ (P.idem i) (P.selfAdjoint i) hq,
     jonesGen_mul_star q _ (P.idem i) (P.selfAdjoint i) hq⟩⟩

/-- The Jones generators descend through the Artin relations to a unitary group homomorphism. -/
def representation (P : ProjectionSystem n V γ) (hq : star q * q = 1)
    (hβ : (1 + q) ^ 2 = q * β) (hγ : γ * β = 1) : BraidGroup n →* unitary (Module.End ℂ V) :=
  liftBraids (P.generator hq)
    (fun i j hij => Subtype.ext <|
      jonesGen_braid_pair q β γ _ _ (P.idem i) (P.idem j)
        (P.adjacent i j hij).1 (P.adjacent i j hij).2 hβ hγ)
    (fun i j hij => Subtype.ext <| by
      have h : Commute (P.proj i) (P.proj j) := P.distant i j hij
      have hj : Commute (jonesGen q (P.proj i)) (P.proj j) :=
        ((Commute.one_left (P.proj j)).smul_left q).sub_left (h.smul_left (1 + q))
      exact (((Commute.one_right (jonesGen q (P.proj i))).smul_right q).sub_right
        (hj.smul_right (1 + q))).eq)

/-- A positive crossing acts as `q • 1 - (1 + q) • Pᵢ`. -/
@[simp] theorem representation_crossing (P : ProjectionSystem n V γ) (hq : star q * q = 1)
    (hβ : (1 + q) ^ 2 = q * β) (hγ : γ * β = 1) (i : Fin (n - 1)) :
    (P.representation hq hβ hγ (crossing i) : Module.End ℂ V) = jonesGen q (P.proj i) := by
  rw [representation, lift_braids_crossing]
  rfl

/-- The inverse of any braid acts by the Hilbert adjoint of that braid's operator. -/
theorem representation_inv (P : ProjectionSystem n V γ) (hq : star q * q = 1)
    (hβ : (1 + q) ^ 2 = q * β) (hγ : γ * β = 1) (b : BraidGroup n) :
    (P.representation hq hβ hγ b⁻¹ : Module.End ℂ V) =
      star (P.representation hq hβ hγ b : Module.End ℂ V) := by
  rw [map_inv, ← Unitary.star_eq_inv, Unitary.coe_star]

/-- Every Jones braid operator preserves the Hilbert-space norm of every vector. -/
theorem representation_norm (P : ProjectionSystem n V γ) (hq : star q * q = 1)
    (hβ : (1 + q) ^ 2 = q * β) (hγ : γ * β = 1) (b : BraidGroup n) (x : V) :
    ‖(P.representation hq hβ hγ b : Module.End ℂ V) x‖ = ‖x‖ := by
  let U := P.representation hq hβ hγ b
  let A : Module.End ℂ V := U
  have hu : star A * A = 1 := Unitary.coe_star_mul_self U
  have hinner : inner ℂ (A x) (A x) = inner ℂ x x := by
    rw [← LinearMap.adjoint_inner_right]
    change inner ℂ x ((star A * A) x) = _
    rw [hu, Module.End.one_apply]
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at hinner
  have hsq : ‖A x‖ ^ 2 = ‖x‖ ^ 2 := by exact_mod_cast hinner
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- On a nonzero sector, the continuous operator norm of every Jones braid is one. -/
theorem representation_op_norm [Nontrivial V] (P : ProjectionSystem n V γ)
    (hq : star q * q = 1) (hβ : (1 + q) ^ 2 = q * β) (hγ : γ * β = 1) (b : BraidGroup n) :
    ‖LinearMap.toContinuousLinearMap (P.representation hq hβ hγ b : Module.End ℂ V)‖ = 1 := by
  let A : V →ₗᵢ[ℂ] V :=
    { (P.representation hq hβ hγ b : Module.End ℂ V) with
      norm_map' := P.representation_norm hq hβ hγ b }
  have hA : LinearMap.toContinuousLinearMap (P.representation hq hβ hγ b : Module.End ℂ V) =
      A.toContinuousLinearMap := by
    ext x
    rfl
  rw [hA]
  exact A.norm_toContinuousLinearMap

end ProjectionSystem
end Qatlib.Concepts.TopologicalComp.JonesRep
