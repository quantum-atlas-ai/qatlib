/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Verifying the output of a relation-lattice presentation

A nonsingular relation lattice in integer exponent coordinates is
diagonalized by a Smith coordinate change. Once the relation kernel is
the set of multiples of the respective diagonal entries, modular
reduction has that same kernel and is surjective. The two quotient
descriptions then give equivalent finite-group outputs.
-/

@[expose] public section

namespace Qatlib.Concepts.FiniteLatticeIO.RelationSmith

/-- Reduce integer exponent coordinates modulo the supplied Smith factors. -/
def residues {m : ℕ} (d : Fin m → ℕ) (coord : (Fin m → ℤ) ≃+ (Fin m → ℤ)) :
    Multiplicative (Fin m → ℤ) →* Multiplicative (∀ i, ZMod (d i)) where
  toFun x := Multiplicative.ofAdd (fun i => (coord x.toAdd i : ZMod (d i)))
  map_one' := by
    change (fun i => (coord 0 i : ZMod (d i))) = (0 : ∀ i, ZMod (d i))
    funext i
    change (coord 0 i : ZMod (d i)) = 0
    simp
  map_mul' x y := by
    change (fun i => (coord (x.toAdd + y.toAdd) i : ZMod (d i))) =
      (fun i => (coord x.toAdd i : ZMod (d i))) + (fun i => (coord y.toAdd i : ZMod (d i)))
    funext i
    rw [map_add, Pi.add_apply, Int.cast_add]
    rfl

/-- Any family of residues has integer coordinates in the changed basis. -/
theorem residues_surjective {m : ℕ} (d : Fin m → ℕ)
    (coord : (Fin m → ℤ) ≃+ (Fin m → ℤ)) : Function.Surjective (residues d coord) := by
  classical
  intro y
  choose z hz using fun i => ZMod.intCast_surjective (y.toAdd i)
  refine ⟨Multiplicative.ofAdd (coord.symm z), ?_⟩
  change (fun i => (coord (coord.symm z) i : ZMod (d i))) = y.toAdd
  funext i
  rw [coord.apply_symm_apply]
  exact hz i

/-- The residue kernel consists precisely of the given diagonal relations. -/
theorem mem_residues_ker {m : ℕ} (d : Fin m → ℕ)
    (coord : (Fin m → ℤ) ≃+ (Fin m → ℤ)) (x : Multiplicative (Fin m → ℤ)) :
    x ∈ (residues d coord).ker ↔ ∀ i, (d i : ℤ) ∣ coord x.toAdd i := by
  rw [MonoidHom.mem_ker]
  change ((fun i => (coord x.toAdd i : ZMod (d i))) = 0) ↔ _
  constructor
  · intro h i
    have hi := congrFun h i
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hi
  · intro h
    funext i
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (h i)

/-- A surjective exponent evaluation with certified Smith kernel has
the direct-product decomposition encoded by the diagonal factors. -/
noncomputable def outputEquiv {m : ℕ} {G : Type*} [Group G]
    (eval : Multiplicative (Fin m → ℤ) →* G) (hgen : Function.Surjective eval)
    (d : Fin m → ℕ) (coord : (Fin m → ℤ) ≃+ (Fin m → ℤ))
    (hker : ∀ x, eval x = 1 ↔ ∀ i, (d i : ℤ) ∣ coord x.toAdd i) :
    G ≃* Multiplicative (∀ i, ZMod (d i)) := by
  have heq : eval.ker = (residues d coord).ker := by
    ext x
    exact (MonoidHom.mem_ker.trans (hker x)).trans (mem_residues_ker d coord x).symm
  exact (QuotientGroup.quotientKerEquivOfSurjective eval hgen).symm.trans
    ((QuotientGroup.quotientMulEquivOfEq heq).trans
      (QuotientGroup.quotientKerEquivOfSurjective _ (residues_surjective d coord)))

end Qatlib.Concepts.FiniteLatticeIO.RelationSmith
