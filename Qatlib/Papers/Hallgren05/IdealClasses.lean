/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Algebraic.Arithmetic.FiniteLatticeIO.GridBounds
public import Qatlib.Concepts.Algebraic.Arithmetic.FiniteLatticeIO.RelationSmith
public import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.Tactic.Abel

/-!
# The principal-ideal twist and the ideal class group

Sections 4 and 5 of [Hallgren2005] encode generators by periods.
The principal-ideal twist records pairs whose first coordinate
multiplies the desired logarithm modulo the unit lattice. For an
ideal class presentation, a word in fractional ideals is a relation
precisely when the ideal product is principal. The recovered Smith
coordinates can then be checked against this kernel.
-/

@[expose] public section

namespace Qatlib.Papers.Hallgren05.IdealClasses

open Module
open Qatlib.Concepts.FiniteLatticeIO.GridBounds
open Qatlib.Concepts.FiniteLatticeIO.RelationSmith
open scoped BigOperators NumberField nonZeroDivisors

/-- The logarithmic map used by the principal-ideal oracle. -/
def twistMap {V : Type*} [AddCommGroup V] (x : V) : ℤ × V →+ V where
  toFun a := a.1 • x - a.2
  map_zero' := by simp
  map_add' a b := by
    change (a.1 + b.1) • x - (a.2 + b.2) = (a.1 • x - a.2) + (b.1 • x - b.2)
    rw [add_zsmul]
    abel

/-- The twisted periods are the inverse image of the unit periods. -/
def twistPeriods {V : Type*} [AddCommGroup V] (x : V) (L : AddSubgroup V) :
    AddSubgroup (ℤ × V) := L.comap (twistMap x)

/-- Pulling back the exact unit oracle hides the twisted period group. -/
theorem twist_hides {V S : Type*} [AddCommGroup V] (x : V) (L : AddSubgroup V)
    (f : V → S) (hf : Hides f L) : Hides (f ∘ twistMap x) (twistPeriods x L) := by
  intro a b
  change f (twistMap x a) = f (twistMap x b) ↔ twistMap x (a - b) ∈ L
  rw [hf, map_sub]

/-- A period with first coordinate one decodes the principal logarithm
up to the unit lattice. -/
theorem first_one_iff {V : Type*} [AddCommGroup V] (x y : V) (L : AddSubgroup V) :
    ((1, y) : ℤ × V) ∈ twistPeriods x L ↔ x - y ∈ L := by
  change (1 : ℤ) • x - y ∈ L ↔ _
  rw [one_zsmul]

/-- A recovered integral basis gives a first coordinate of one by a
combination of its available vectors. -/
theorem first_one_from_basis {V ι : Type*} [AddCommGroup V] [Fintype ι]
    (x : V) (L : AddSubgroup V) (b : Basis ι ℤ (twistPeriods x L)) :
    ∃ z : ι → ℤ, ∑ i, z i * (b i).val.1 = 1 := by
  classical
  let p : twistPeriods x L := ⟨(1, x), (first_one_iff x x L).2 (by simp)⟩
  let first : twistPeriods x L →+ ℤ :=
    (AddMonoidHom.fst ℤ V).comp (twistPeriods x L).subtype
  refine ⟨fun i => b.repr p i, ?_⟩
  have h := congrArg first (b.sum_repr p)
  rw [map_sum] at h
  simpa [first, p, zsmul_eq_mul] using h

variable (K : Type*) [Field K] [NumberField K]

/-- The group of invertible fractional ideals in the underlying number field. -/
abbrev FractionalIdeals := (FractionalIdeal (𝓞 K)⁰ K)ˣ

/-- Evaluate an integer word in a family of nonzero fractional ideals. -/
noncomputable def idealWord {m : ℕ} (g : Fin m → FractionalIdeals K) :
    Multiplicative (Fin m → ℤ) →* FractionalIdeals K where
  toFun e := ∏ i, (g i) ^ (e.toAdd i)
  map_one' := by
    change (∏ i, (g i) ^ (0 : ℤ)) = 1
    simp
  map_mul' a b := by
    change (∏ i, (g i) ^ (a.toAdd i + b.toAdd i)) =
      (∏ i, (g i) ^ (a.toAdd i)) * (∏ i, (g i) ^ (b.toAdd i))
    simp only [zpow_add, Finset.prod_mul_distrib]

/-- Compose the ideal word with the quotient by principal ideals. -/
noncomputable def classEval {m : ℕ} (g : Fin m → FractionalIdeals K) :
    Multiplicative (Fin m → ℤ) →* ClassGroup (𝓞 K) :=
  (ClassGroup.mk K).comp (idealWord K g)

/-- An exponent vector is in the relation lattice exactly when its
fractional ideal word is principal. -/
theorem relation_iff_principal {m : ℕ} (g : Fin m → FractionalIdeals K)
    (e : Multiplicative (Fin m → ℤ)) :
    e ∈ (classEval K g).ker ↔ (idealWord K g e : Submodule (𝓞 K) K).IsPrincipal := by
  rw [MonoidHom.mem_ker]
  exact ClassGroup.mk_eq_one_iff (K := K)

/-- Class collisions encode the exponent-difference relation, independently
of a choice of ideal representatives. -/
theorem class_collision {m : ℕ} (g : Fin m → FractionalIdeals K)
    (e d : Multiplicative (Fin m → ℤ)) :
    classEval K g e = classEval K g d ↔ e / d ∈ (classEval K g).ker := by
  rw [MonoidHom.mem_ker, map_div, div_eq_one]

/-- Generating ideal classes make the exponent word surjective. -/
theorem classEval_surjective {m : ℕ} (g : Fin m → FractionalIdeals K)
    (hgen : Subgroup.closure (Set.range fun i => ClassGroup.mk K (g i)) = ⊤) :
    Function.Surjective (classEval K g) := by
  classical
  have hle : Subgroup.closure (Set.range fun i => ClassGroup.mk K (g i)) ≤ (classEval K g).range := by
    apply (Subgroup.closure_le _).2
    rintro _ ⟨i, rfl⟩
    let e : Fin m → ℤ := Pi.single i 1
    refine ⟨Multiplicative.ofAdd e, ?_⟩
    have he : idealWord K g (Multiplicative.ofAdd e) = g i := by
      show (∏ j, (g j) ^ (e j)) = g i
      rw [Finset.prod_eq_single i]
      · simp [e]
      · intro j _ hj
        simp [e, Pi.single_eq_of_ne hj]
      · simp
    exact congrArg (ClassGroup.mk K) he
  rw [hgen] at hle
  exact fun c => hle (show c ∈ (⊤ : Subgroup (ClassGroup (𝓞 K))) by simp)

/-- The data checked after a Smith coordinate change. Positive factors
give finite cyclic summands. The divisibility condition puts them in
invariant-factor order. -/
structure SmithCertificate {m : ℕ} (g : Fin m → FractionalIdeals K) where
  factors : Fin m → ℕ
  coordinates : (Fin m → ℤ) ≃+ (Fin m → ℤ)
  positive : ∀ i, 0 < factors i
  ordered : ∀ i j, i ≤ j → factors i ∣ factors j
  relations : ∀ e : Multiplicative (Fin m → ℤ),
    (idealWord K g e : Submodule (𝓞 K) K).IsPrincipal ↔
      ∀ i, (factors i : ℤ) ∣ coordinates e.toAdd i

/-- Certified ideal generation and relation recovery give the actual
finite class group as a product of the supplied cyclic factors. -/
noncomputable def class_output {m : ℕ} (g : Fin m → FractionalIdeals K)
    (hgen : Subgroup.closure (Set.range fun i => ClassGroup.mk K (g i)) = ⊤)
    (out : SmithCertificate K g) :
    ClassGroup (𝓞 K) ≃* Multiplicative (∀ i, ZMod (out.factors i)) :=
  outputEquiv (classEval K g) (classEval_surjective K g hgen)
    out.factors out.coordinates (fun e =>
      (MonoidHom.mem_ker.symm.trans (relation_iff_principal K g e)).trans (out.relations e))

end Qatlib.Papers.Hallgren05.IdealClasses
