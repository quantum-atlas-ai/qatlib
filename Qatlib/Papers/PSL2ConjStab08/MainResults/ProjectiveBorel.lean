/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.LinearAlgebra.Projectivization.Action
public import Qatlib.Papers.PSL2ConjStab08.MainResults.Reduction

@[expose] public section

/-!
# Borel restriction on the projective line

The upper-triangular determinant-one matrices act on the affine chart by
`x ↦ a² * x + b`. A nonidentity square multiplier makes it possible to fix any chosen
finite point while moving every other finite point. Translations distinguish the point
at infinity. These witnesses apply in the special linear group, its central quotient,
and the central quotient of the general linear group. This implements the oracle
restriction of [DenneyMooreRussell2008], Sections 2 and 5. Representation-theoretic
measurement laws are outside the statement. See [the preprint](https://arxiv.org/abs/0809.2445v5).
-/

noncomputable section

open scoped LinearAlgebra.Projectivization
open Matrix MulAction
open Qatlib.Papers.PSL2ConjStab08.MainResults.Reduction

namespace Qatlib.Papers.PSL2ConjStab08.MainResults.ProjectiveBorel

variable {F : Type*} [Field F]

/-- The projective line of the two-dimensional coordinate space. -/
abbrev Line (F : Type*) [Field F] := ℙ F (Fin 2 → F)

/-- The Borel point, represented by the first standard basis vector. -/
def infinity : Line F :=
  Projectivization.mk F ![1, 0] (fun h => by simpa using congrFun h 0)

/-- The affine point with homogeneous coordinates `[x : 1]`. -/
def affine (x : F) : Line F :=
  Projectivization.mk F ![x, 1] (fun h => by simpa using congrFun h 1)

/-- The affine chart embeds the field in the projective line. -/
theorem affine_injective : Function.Injective (affine (F := F)) := by
  intro x y h
  obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff' F _ _ _ _).mp h
  have h1 : a = 1 := by simpa using congrFun ha 1
  simpa [h1] using (congrFun ha 0).symm

/-- The affine chart omits the point at infinity. -/
theorem affine_ne_infinity (x : F) : affine x ≠ infinity := by
  intro h
  obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff' F _ _ _ _).mp h
  simpa using congrFun ha 1

/-- Every projective point belongs either to the affine chart or to its singleton complement. -/
theorem eq_infinity_or_affine (p : Line F) : p = infinity ∨ ∃ x, p = affine x := by
  rw [← Projectivization.mk_rep p]
  by_cases h1 : p.rep 1 = 0
  · left
    apply (Projectivization.mk_eq_mk_iff' F _ _ _ _).mpr
    refine ⟨p.rep 0, ?_⟩
    funext i
    fin_cases i <;> simp [h1]
  · right
    refine ⟨p.rep 0 / p.rep 1, (Projectivization.mk_eq_mk_iff' F _ _ _ _).mpr ?_⟩
    refine ⟨p.rep 1, ?_⟩
    funext i
    fin_cases i <;> simp [h1, div_eq_mul_inv, mul_left_comm]

/-- The upper-triangular determinant-one lift of the affine map `x ↦ a² x + b`. -/
def upper (a : Fˣ) (b : F) : Matrix.SpecialLinearGroup (Fin 2) F :=
  ⟨!![(a : F), (↑a⁻¹ : F) * b; 0, (↑a⁻¹ : F)], by
    rw [Matrix.det_fin_two_of]
    simp⟩

/-- This upper triangular matrix fixes the Borel point. -/
theorem upper_infinity (a : Fˣ) (b : F) :
    upper a b • (infinity : Line F) = infinity := by
  unfold infinity
  rw [Projectivization.smul_mk, Projectivization.mk_eq_mk_iff']
  refine ⟨(a : F), ?_⟩
  rw [Matrix.SpecialLinearGroup.smul_def, Matrix.smul_eq_mulVec]
  funext i
  fin_cases i <;> simp [upper, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- The squared multiplier in the action is forced by normalizing the second coordinate. -/
theorem upper_affine (a : Fˣ) (b x : F) :
    upper a b • affine x = affine ((a : F)^2 * x + b) := by
  unfold affine
  rw [Projectivization.smul_mk, Projectivization.mk_eq_mk_iff']
  refine ⟨(↑a⁻¹ : F), ?_⟩
  rw [Matrix.SpecialLinearGroup.smul_def, Matrix.smul_eq_mulVec]
  funext i
  fin_cases i <;> simp [upper, Matrix.mulVec, dotProduct, Fin.sum_univ_two, pow_two, mul_add,
    ← mul_assoc]

/-- The determinant-one matrices in the Borel stabilizer are exactly the upper-triangular ones. -/
theorem sl_mem_borel_iff (g : Matrix.SpecialLinearGroup (Fin 2) F) :
    g ∈ stabilizer (Matrix.SpecialLinearGroup (Fin 2) F) (infinity : Line F) ↔ g.1 1 0 = 0 := by
  rw [mem_stabilizer_iff]
  unfold infinity
  rw [Projectivization.smul_mk, Projectivization.mk_eq_mk_iff',
    Matrix.SpecialLinearGroup.smul_def, Matrix.smul_eq_mulVec]
  constructor
  · rintro ⟨a, ha⟩
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using (congrFun ha 1).symm
  · intro hg
    refine ⟨g.1 0 0, ?_⟩
    funext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hg]

/-- Every determinant-one Borel matrix has the parameters of the explicit square-affine action. -/
theorem exists_upper_eq (g : Matrix.SpecialLinearGroup (Fin 2) F)
    (hg : g ∈ stabilizer (Matrix.SpecialLinearGroup (Fin 2) F) (infinity : Line F)) :
    ∃ (a : Fˣ) (b : F), upper a b = g := by
  have hz := (sl_mem_borel_iff g).mp hg
  have hdet := g.property
  rw [Matrix.det_fin_two, hz, mul_zero, sub_zero] at hdet
  have ha : g.1 0 0 ≠ 0 := left_ne_zero_of_mul_eq_one hdet
  have hd : g.1 1 1 = (g.1 0 0)⁻¹ := eq_inv_of_mul_eq_one_right hdet
  refine ⟨Units.mk0 _ ha, g.1 0 0 * g.1 0 1, Subtype.ext ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [upper, ha, hz, hd]

/-- Every field with at least four elements has a nonidentity square multiplier. -/
theorem exists_square_multiplier [Fintype F] (hq : 4 ≤ Fintype.card F) :
    ∃ a : Fˣ, (a : F)^2 ≠ 1 := by
  classical
  let excluded : Finset F := {0, 1, -1}
  have hc : excluded.card ≤ 3 := by
    dsimp [excluded]
    exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
      ((Finset.card_insert_le _ _).trans (by simp)))
  obtain ⟨a, _, ha⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show excluded.card < (Finset.univ : Finset F).card by
      rw [Finset.card_univ]
      omega)
  have hne : a ≠ 0 ∧ a ≠ 1 ∧ a ≠ -1 := by simpa [excluded] using ha
  refine ⟨Units.mk0 a hne.1, ?_⟩
  change a ^ 2 ≠ 1
  intro hs
  rw [← one_pow 2] at hs
  exact (sq_eq_sq_iff_eq_or_eq_neg.mp hs).elim hne.2.1 hne.2.2

/-- A determinant-one matrix and its image in the concrete projective general linear group
act identically on lines. -/
theorem toPGL_smul (g : Matrix.SpecialLinearGroup (Fin 2) F) (p : Line F) :
    Matrix.SpecialLinearGroup.toPGL g • p = g • p := by
  induction p using Projectivization.ind with
  | _ v hv => rfl


/-- The normalized invertible matrix with affine slope `a` and intercept `b`. -/
def normalizedUpperGL (a : Fˣ) (b : F) : Matrix.GeneralLinearGroup (Fin 2) F :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![(a : F), b; 0, 1] (by
    rw [Matrix.det_fin_two_of, mul_one, mul_zero, sub_zero]
    exact Units.ne_zero a)

/-- The class of the normalized affine matrix in the projective general linear group. -/
def pglUpper (a : Fˣ) (b : F) : Matrix.ProjGenLinGroup (Fin 2) F :=
  Matrix.ProjGenLinGroup.mk (normalizedUpperGL a b)

/-- The normalized affine matrix fixes the point at infinity. -/
theorem pgl_upper_infinity (a : Fˣ) (b : F) :
    pglUpper a b • (infinity : Line F) = infinity := by
  unfold infinity pglUpper
  rw [Projectivization.PGL.mk_smul_mk, Projectivization.mk_eq_mk_iff']
  refine ⟨(a : F), ?_⟩
  change (a : F) • ![1, 0] = ((normalizedUpperGL a b).val *ᵥ ![1, 0])
  funext i
  fin_cases i <;> simp [normalizedUpperGL, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- The projective general linear Borel acts on finite points by ordinary affine maps. -/
theorem pgl_upper_affine (a : Fˣ) (b x : F) :
    pglUpper a b • affine x = affine ((a : F) * x + b) := by
  unfold affine pglUpper
  rw [Projectivization.PGL.mk_smul_mk, Projectivization.mk_eq_mk_iff']
  refine ⟨(1 : F), ?_⟩
  change (1 : F) • ![(a : F) * x + b, 1] = ((normalizedUpperGL a b).val *ᵥ ![x, 1])
  funext i
  fin_cases i <;> simp [normalizedUpperGL, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Every projective general linear Borel element has an affine representative with bottom-right
entry one. -/
theorem exists_pgl_upper_eq (g : Matrix.ProjGenLinGroup (Fin 2) F)
    (hg : g ∈ stabilizer (Matrix.ProjGenLinGroup (Fin 2) F) (infinity : Line F)) :
    ∃ (a : Fˣ) (b : F), pglUpper a b = g := by
  obtain ⟨G, rfl⟩ := Matrix.ProjGenLinGroup.mk_surjective g
  have hfix := mem_stabilizer_iff.mp hg
  unfold infinity at hfix
  rw [Projectivization.PGL.mk_smul_mk, Projectivization.mk_eq_mk_iff'] at hfix
  obtain ⟨c, hc⟩ := hfix
  change c • ![1, 0] = (G.val *ᵥ ![1, 0]) at hc
  have hz : G.val 1 0 = 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using (congrFun hc 1).symm
  have hd := G.det_ne_zero
  rw [Matrix.det_fin_two, hz, mul_zero, sub_zero] at hd
  have h₀ : G.val 0 0 ≠ 0 := fun h => hd (by simp [h])
  have h₁ : G.val 1 1 ≠ 0 := fun h => hd (by simp [h])
  let a := Units.mk0 (G.val 0 0 / G.val 1 1) (div_ne_zero h₀ h₁)
  refine ⟨a, G.val 0 1 / G.val 1 1, ?_⟩
  apply Matrix.ProjGenLinGroup.mk_eq_mk_iff.mpr
  refine ⟨Units.mk0 (G.val 1 1) h₁, Matrix.GeneralLinearGroup.ext ?_⟩
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [normalizedUpperGL, a, Matrix.mul_apply, Matrix.scalar, Fin.sum_univ_two, hz, h₁]


/-- The normalized slope and intercept are uniquely determined by the action on finite points. -/
theorem pgl_upper_injective {a a' : Fˣ} {b b' : F} (h : pglUpper a b = pglUpper a' b') :
    a = a' ∧ b = b' := by
  have image (x : F) := congrArg (fun g : Matrix.ProjGenLinGroup (Fin 2) F => g • affine x) h
  simp only [pgl_upper_affine] at image
  have hb : b = b' := by simpa using affine_injective (image 0)
  have ha : (a : F) = (a' : F) := by
    have heq := affine_injective (image 1)
    simpa [hb] using heq
  exact ⟨Units.ext ha, hb⟩

/-- The particular matrices needed to distinguish intersections survive any action-preserving
map from the special linear group. -/
theorem borel_intersections_injective {G : Type*} [Group G] [MulAction G (Line F)]
    (φ : Matrix.SpecialLinearGroup (Fin 2) F →* G)
    (hφ : ∀ g (p : Line F), φ g • p = g • p) (a : Fˣ) (ha : (a : F)^2 ≠ 1) :
    Function.Injective fun p : Line F => stabilizer G p ⊓ stabilizer G (infinity : Line F) := by
  have moves (x : F) : φ (upper (1 : Fˣ) 1) • affine x ≠ affine x := by
    rw [hφ, upper_affine]
    intro h
    have h' := affine_injective h
    simp at h'
  have separates (p q : Line F) (hpq : p ≠ q) :
      ∃ g : G, (g • p = p ∧ g • (infinity : Line F) = infinity ∧ g • q ≠ q) ∨
        (g • q = q ∧ g • (infinity : Line F) = infinity ∧ g • p ≠ p) := by
    rcases eq_infinity_or_affine p with rfl | ⟨x, rfl⟩
    · rcases eq_infinity_or_affine q with rfl | ⟨y, rfl⟩
      · exact (hpq rfl).elim
      · refine ⟨φ (upper 1 1), Or.inl ⟨?_, ?_, moves y⟩⟩ <;> rw [hφ, upper_infinity]
    · rcases eq_infinity_or_affine q with rfl | ⟨y, rfl⟩
      · refine ⟨φ (upper 1 1), Or.inr ⟨?_, ?_, moves x⟩⟩ <;> rw [hφ, upper_infinity]
      · refine ⟨φ (upper a ((1 - (a : F)^2) * x)), Or.inl ⟨?_, ?_, ?_⟩⟩
        · rw [hφ, upper_affine]
          congr 1
          ring
        · rw [hφ, upper_infinity]
        · rw [hφ, upper_affine]
          intro h
          have hz : ((a : F)^2 - 1) * (y - x) = 0 := by
            linear_combination (affine_injective h)
          rcases mul_eq_zero.mp hz with h | h
          · exact ha (sub_eq_zero.mp h)
          · exact hpq (congrArg affine (sub_eq_zero.mp h).symm)
  intro p q h
  dsimp only at h
  by_contra hpq
  obtain ⟨g, hg | hg⟩ := separates p q hpq
  · have hmem : g ∈ stabilizer G p ⊓ stabilizer G (infinity : Line F) := ⟨hg.1, hg.2.1⟩
    rw [h] at hmem
    exact hg.2.2 hmem.1
  · have hmem : g ∈ stabilizer G q ⊓ stabilizer G (infinity : Line F) := ⟨hg.1, hg.2.1⟩
    rw [← h] at hmem
    exact hg.2.2 hmem.1

/-- The fixed Borel restriction distinguishes every hidden point stabilizer in `SL(2,F)`. -/
theorem sl_borel_injective (a : Fˣ) (ha : (a : F)^2 ≠ 1) :
    Function.Injective fun p : Line F =>
      stabilizer (Matrix.SpecialLinearGroup (Fin 2) F) p ⊓ stabilizer (Matrix.SpecialLinearGroup (Fin 2) F) (infinity : Line F) :=
  borel_intersections_injective (MonoidHom.id _) (fun _ _ => rfl) a ha

/-- The same distinction holds after quotienting `SL(2,F)` by its center. -/
theorem psl_borel_injective (a : Fˣ) (ha : (a : F)^2 ≠ 1) :
    Function.Injective fun p : Line F =>
      stabilizer (Matrix.ProjectiveSpecialLinearGroup (Fin 2) F) p ⊓ stabilizer (Matrix.ProjectiveSpecialLinearGroup (Fin 2) F) (infinity : Line F) :=
  borel_intersections_injective (QuotientGroup.mk' _) Matrix.ProjectiveSpecialLinearGroup.smul_proj_mk a ha

/-- The fixed Borel restriction also distinguishes hidden point stabilizers in `PGL(2,F)`. -/
theorem pgl_borel_injective (a : Fˣ) (ha : (a : F)^2 ≠ 1) :
    Function.Injective fun p : Line F => stabilizer (Matrix.ProjGenLinGroup (Fin 2) F) p ⊓
        stabilizer (Matrix.ProjGenLinGroup (Fin 2) F) (infinity : Line F) :=
  borel_intersections_injective Matrix.SpecialLinearGroup.toPGL toPGL_smul a ha


/-- The conjugation promise identifies the point obtained by acting on infinity. -/
theorem conjugate_borel_eq_stabilizer {G : Type*} [Group G] [MulAction G (Line F)] (g : G) :
    (stabilizer G (infinity : Line F)).map (MulAut.conj g).toMonoidHom =
      stabilizer G (g • (infinity : Line F)) :=
  (stabilizer_smul_eq_stabilizer_map_conj g _).symm

/-- Over a field of size at least four, Borel restriction preserves the hidden point in all
three concrete matrix groups of [DenneyMooreRussell2008], Section 5. -/
theorem borel_restrictions_of_card [Fintype F] (hq : 4 ≤ Fintype.card F) :
    (Function.Injective fun p : Line F =>
      stabilizer (Matrix.SpecialLinearGroup (Fin 2) F) p ⊓
        stabilizer (Matrix.SpecialLinearGroup (Fin 2) F) (infinity : Line F)) ∧
    (Function.Injective fun p : Line F =>
      stabilizer (Matrix.ProjectiveSpecialLinearGroup (Fin 2) F) p ⊓
        stabilizer (Matrix.ProjectiveSpecialLinearGroup (Fin 2) F) (infinity : Line F)) ∧
    (Function.Injective fun p : Line F =>
      stabilizer (Matrix.ProjGenLinGroup (Fin 2) F) p ⊓
        stabilizer (Matrix.ProjGenLinGroup (Fin 2) F) (infinity : Line F)) := by
  obtain ⟨a, ha⟩ := exists_square_multiplier hq
  exact ⟨sl_borel_injective a ha, psl_borel_injective a ha, pgl_borel_injective a ha⟩

/-- Restricting the hidden-stabilizer oracle to the Borel subgroup yields an oracle for a
two-point stabilizer and preserves the point label whenever the square multiplier exists. -/
theorem borel_oracle {G γ : Type*} [Group G] [MulAction G (Line F)]
    (φ : Matrix.SpecialLinearGroup (Fin 2) F →* G) (hφ : ∀ g (p : Line F), φ g • p = g • p)
    (a : Fˣ) (ha : (a : F)^2 ≠ 1) (p : Line F) (f : G → γ)
    (hf : ∀ x y, f x = f y ↔ x⁻¹ * y ∈ stabilizer G p) :
    Function.Injective (fun q : Line F => stabilizer G q ⊓ stabilizer G (infinity : Line F)) ∧
      ∀ x y : stabilizer G (infinity : Line F),
        f x = f y ↔ ((x⁻¹ * y : stabilizer G (infinity : Line F)) : G) ∈
          stabilizer G p ⊓ stabilizer G (infinity : Line F) :=
  ⟨borel_intersections_injective φ hφ a ha,
    reduction_restriction_oracle (stabilizer G p) (stabilizer G (infinity : Line F)) f hf⟩

end Qatlib.Papers.PSL2ConjStab08.MainResults.ProjectiveBorel
