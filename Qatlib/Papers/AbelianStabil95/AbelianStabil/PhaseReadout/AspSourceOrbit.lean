/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Algebraic.HiddenStructure.HspRecovery.AbelianSampling.OrbitFourierBasisSubgoalQuan
public import Mathlib.GroupTheory.GroupAction.Quotient

@[expose] public section

/-!
# The actual orbit of the Abelian stabilizer action

[Kitaev1995], Section 4. The source value of an action query is the
additive action on its input. The quotient by the stabilizer embeds
in the original binary register. Translation and its powers are
realized on the orbit by calls with the corresponding group element.
-/

set_option autoImplicit false
set_option warningAsError true

noncomputable section

open Matrix
open Qatlib.Concepts.HspRecovery.AbelianSampling
open Qatlib.Foundations.PureStateMath

namespace Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout

/-- The source group is the integer lattice indexed by the input generators. -/
abbrev AspLattice (k : ℕ) := Fin k → ℤ

/-- The exact action values forming the finite source orbit. -/
abbrev AspSourceOrbit (k : ℕ) {I : Type} [AddAction (AspLattice k) I] (a : I) :=
  AddAction.orbit (AspLattice k) a

/-- The quotient by the stabilizer of the input point. -/
abbrev AspSourceQuotient (k : ℕ) {I : Type} [AddAction (AspLattice k) I] (a : I) :=
  AspLattice k ⧸ AddAction.stabilizer (AspLattice k) a

/-- The quotient is finite because it is equivalent to the actual orbit. -/
noncomputable instance aspSourceQuotientFintype (k : ℕ) {I : Type} [Fintype I]
    [AddAction (AspLattice k) I] (a : I) : Fintype (AspSourceQuotient k a) := by
  classical
  letI : Fintype (AspSourceOrbit k a) := Fintype.ofFinite _
  exact Fintype.ofEquiv (AspSourceOrbit k a) (AddAction.orbitEquivQuotientStabilizer _ a)

/-- The finite quotient has decidable equality. -/
noncomputable instance aspSourceQuotientDecidableEq (k : ℕ) {I : Type}
    [AddAction (AspLattice k) I] (a : I) : DecidableEq (AspSourceQuotient k a) :=
  Classical.decEq _

/-- The orbit-stabilizer equivalence followed by the original input
embedding preserves the source's actual binary labels. -/
def aspSourceOrbitEncoding (k n : ℕ) {I : Type} [AddAction (AspLattice k) I]
    (embed : I ↪ Reg n) (a : I) : AspSourceQuotient k a ↪ Reg n :=
  (AddAction.orbitEquivQuotientStabilizer (AspLattice k) a).symm.toEmbedding.trans
    ((Function.Embedding.subtype _).trans embed)

/-- The encoded class of a lattice element is the encoded source
action value at the initial point. -/
theorem asp_source_orbit_encode_mk (k n : ℕ) {I : Type} [AddAction (AspLattice k) I]
    (embed : I ↪ Reg n) (a : I) (g : AspLattice k) :
    aspSourceOrbitEncoding k n embed a (QuotientAddGroup.mk g) = embed (g +ᵥ a) := by
  change embed (((AddAction.orbitEquivQuotientStabilizer (AspLattice k) a).symm
    (QuotientAddGroup.mk g) : AspSourceOrbit k a) : I) = _
  rw [AddAction.orbitEquivQuotientStabilizer_symm_apply]

/-- The orbit size is at most the capacity of the initial binary register. -/
theorem asp_source_quotient_card (k n : ℕ) {I : Type} [Fintype I] [AddAction (AspLattice k) I]
    (embed : I ↪ Reg n) (a : I) : Fintype.card (AspSourceQuotient k a) ≤ 2^n := by
  simpa only [Reg, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using
    Fintype.card_le_of_injective (aspSourceOrbitEncoding k n embed a)
      (aspSourceOrbitEncoding k n embed a).injective

/-- The image of one lattice generator in the source quotient. -/
def aspSourceCoordinate (k : ℕ) {I : Type} [AddAction (AspLattice k) I] (a : I) (j : Fin k) :
    AspSourceQuotient k a :=
  QuotientAddGroup.mk (Pi.single j 1)

/-- Translation by the image of an actual lattice generator. -/
def aspSourceCoordinatePerm (k : ℕ) {I : Type} [AddAction (AspLattice k) I] (a : I) (j : Fin k) :
    Equiv.Perm (AspSourceQuotient k a) :=
  Equiv.addRight (aspSourceCoordinate k a j)

/-- Translating by the class of a group element evaluates the original
action at that same group element on the actual orbit point. -/
theorem asp_source_orbit_translate (k n : ℕ) {I : Type} [AddAction (AspLattice k) I]
    (embed : I ↪ Reg n) (a : I) (g : AspLattice k) (q : AspSourceQuotient k a) :
    aspSourceOrbitEncoding k n embed a (q + QuotientAddGroup.mk g) =
      embed (g +ᵥ (((AddAction.orbitEquivQuotientStabilizer (AspLattice k) a).symm q :
        AspSourceOrbit k a) : I)) := by
  induction q using Quotient.inductionOn' with
  | h u =>
    change aspSourceOrbitEncoding k n embed a
      (QuotientAddGroup.mk u + QuotientAddGroup.mk g) = _
    rw [← QuotientAddGroup.mk_add, asp_source_orbit_encode_mk,
      AddAction.orbitEquivQuotientStabilizer_symm_apply, add_comm u g, add_vadd]

/-- Taking a natural power of the coordinate permutation is translation
by the corresponding natural multiple of the generator. -/
theorem asp_source_coordinate_power (k : ℕ) {I : Type} [AddAction (AspLattice k) I] (a : I)
    (j : Fin k) (m : ℕ) (q : AspSourceQuotient k a) :
    (aspSourceCoordinatePerm k a j ^ m) q = q + m • aspSourceCoordinate k a j := by
  induction m generalizing q with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    change (aspSourceCoordinatePerm k a j ^ m) q + aspSourceCoordinate k a j =
      q + (m+1) • aspSourceCoordinate k a j
    rw [ih, succ_nsmul, add_assoc]

/-- On actual binary orbit labels, a coordinate power corresponds to
the action at the matching lattice vector. This is a semantic
identification of access gates. -/
theorem asp_source_coordinate_power_encode (k n : ℕ) {I : Type} [AddAction (AspLattice k) I]
    (embed : I ↪ Reg n) (a : I) (j : Fin k) (m : ℕ) (q : AspSourceQuotient k a) :
    aspSourceOrbitEncoding k n embed a ((aspSourceCoordinatePerm k a j ^ m) q) =
      embed ((m • (Pi.single j 1 : AspLattice k)) +ᵥ
        (((AddAction.orbitEquivQuotientStabilizer (AspLattice k) a).symm q :
          AspSourceOrbit k a) : I)) := by
  rw [asp_source_coordinate_power]
  have h : m • aspSourceCoordinate k a j = QuotientAddGroup.mk (m • (Pi.single j 1 : AspLattice k)) :=
    ((QuotientAddGroup.mk' (AddAction.stabilizer (AspLattice k) a)).map_nsmul _ _).symm
  rw [h]
  exact asp_source_orbit_translate k n embed a _ q

/-- The common character vector is an eigenvector of the source
coordinate permutation, with the negative-character sign from (21). -/
theorem asp_source_coordinate_eigen {k : ℕ} {I : Type} [Fintype I] [AddAction (AspLattice k) I]
    (a : I) (j : Fin k) (χ : AddChar (AspSourceQuotient k a) ℂ) :
    permMatrix (aspSourceCoordinatePerm k a j) *ᵥ orbitFourierVec (AspSourceQuotient k a) χ =
      χ (-aspSourceCoordinate k a j) • orbitFourierVec (AspSourceQuotient k a) χ :=
  (orbitFourierBasisSubgoal (AspSourceQuotient k a)).2.1 (aspSourceCoordinate k a j) χ

end Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout
