/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.Influence26.InfluenceBound.DetDefs
public import Qatlib.Papers.Influence26.Sharpness.TwoBitRows
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic

/-!
# Agreement determinants and tight permutations on small cubes

[Turturean2026], Example 3.9. The entries are the genuine agreement monomials over
the integer multivariate polynomial ring. Simultaneous row and column reindexing
makes the determinants computable without choosing an ordering on the accepted inputs.
-/
@[expose] public section

namespace Qatlib.Papers.Influence26.InfluenceBound.AgreementExamples
open scoped BigOperators
open MvPolynomial

/-- Both points of a one-dimensional cube are accepted. -/
def acceptBoth (_ : Cube Unit) : Bool := true

/-- On two coordinates the first (false-indexed) sign alone determines acceptance. -/
def firstPositive (x : Cube Bool) : Bool := !(x false)

private def bothEnumeration : Fin 2 ≃ Ones acceptBoth where
  toFun i := ⟨fun _ => finTwoEquiv i,rfl⟩
  invFun x := finTwoEquiv.symm (x.1 ())
  left_inv i := finTwoEquiv.symm_apply_apply i
  right_inv x := by apply Subtype.ext; funext u; cases u; simp

private def firstEnumeration : Fin 2 ≃ Ones firstPositive where
  toFun i := ⟨fun j => if j then finTwoEquiv i else false, rfl⟩
  invFun x := finTwoEquiv.symm (x.1 true)
  left_inv i := finTwoEquiv.symm_apply_apply i
  right_inv x := by
    apply Subtype.ext
    funext j
    cases j
    · have h := x.property
      cases hx : x.1 false <;> simp_all [firstPositive]
    · simp

private def singletonEnumeration : Fin 1 ≃ Ones TwoBit.accept where
  toFun _ := ⟨fun _ => false, rfl⟩
  invFun _ := 0
  left_inv := by decide
  right_inv := by decide

/-- The constant-one cube has a two-by-two agreement matrix with determinant s²−1. -/
theorem one_bit_determinant :
    (agMatrix acceptBoth).det = (X () : MvPolynomial Unit ℤ)^2 - 1 := by
  rw [← Matrix.det_submatrix_equiv_self bothEnumeration (agMatrix acceptBoth),Matrix.det_fin_two]
  simp [Matrix.submatrix,agMatrix,agMon,bothEnumeration,finTwoEquiv]
  ring

/-- The two-by-two dictator agreement determinant is s₁²(s₂²−1). -/
theorem dictator_determinant :
    (agMatrix firstPositive).det =
      (X false : MvPolynomial Bool ℤ)^2 *((X true)^2 - 1) := by
  rw [← Matrix.det_submatrix_equiv_self firstEnumeration (agMatrix firstPositive),Matrix.det_fin_two]
  simp [Matrix.submatrix,agMatrix,agMon,firstEnumeration,finTwoEquiv]
  ring

/-- With a single accepting two-bit input, the agreement determinant is s₁s₂. -/
theorem singleton_determinant :
    (agMatrix TwoBit.accept).det = (X false : MvPolynomial Bool ℤ) * X true := by
  rw [← Matrix.det_submatrix_equiv_self singletonEnumeration (agMatrix TwoBit.accept),
    Matrix.det_fin_one]
  simp [Matrix.submatrix,agMatrix,agMon,singletonEnumeration,mul_comm]

/-- The complement permutation exchanges the two one-bit accepted inputs. -/
def bothSwap : Equiv.Perm (Ones acceptBoth) where
  toFun x := ⟨antipode x.1,rfl⟩
  invFun x := ⟨antipode x.1,rfl⟩
  left_inv := by decide
  right_inv := by decide

/-- The swap on the two accepted dictator points flips their free, second coordinate. -/
def dictatorSwap : Equiv.Perm (Ones firstPositive) where
  toFun x := ⟨flipSet x.1 {true},by simpa [firstPositive,flipSet] using x.property⟩
  invFun x := ⟨flipSet x.1 {true},by simpa [firstPositive,flipSet] using x.property⟩
  left_inv := by decide
  right_inv := by decide

/-- On the full cube, the coordinate-agreement clause of the bijection theorem forces the
antipodal map, independently of the chosen wings and including the zero-dimensional cube. -/
theorem full_cube_forces_antipode {ι : Type} [Fintype ι] [DecidableEq ι]
    (τ : Equiv.Perm (Ones (fun _ : Cube ι => true)))
    (h : ∀ j, (Finset.univ.filter (fun x : Ones (fun _ : Cube ι => true) =>
      (τ x).1 j = x.1 j)).card ≤ bdry (fun _ : Cube ι => true) j) :
    ∀ x, (τ x).1 = antipode x.1 := by
  classical
  intro x
  funext j
  have hempty : Finset.univ.filter (fun y : Ones (fun _ : Cube ι => true) =>
      (τ y).1 j = y.1 j) = ∅ := by
    apply Finset.card_eq_zero.mp
    simpa [bdry] using h j
  have hd : (τ x).1 j ≠ x.1 j := by
    intro he
    have hmem : x ∈ Finset.univ.filter (fun y : Ones (fun _ : Cube ι => true) =>
      (τ y).1 j = y.1 j) := Finset.mem_filter.mpr ⟨Finset.mem_univ x,he⟩
    rw [hempty] at hmem
    exact Finset.notMem_empty _ hmem
  change (τ x).1 j = !(x.1 j)
  cases h₁ : (τ x).1 j <;> cases h₂ : x.1 j <;> simp_all

/-- The complement permutation has zero coordinate agreements, saturating the zero boundary. -/
theorem one_bit_permutation_saturates :
    (Finset.univ.filter (fun x : Ones acceptBoth => (bothSwap x).1 () = x.1 ())).card =
      bdry acceptBoth () ∧ bdry acceptBoth () = 0 := by decide

/-- Dictator wings, their flip property, and equality in both boundary counts for the swap. -/
theorem dictator_swap_saturates :
    (∀ x : Ones firstPositive, IsWing firstPositive x.1 {true} ∧ (dictatorSwap x).1 true ≠ x.1 true) ∧
    (∀ j : Bool, (Finset.univ.filter (fun x : Ones firstPositive =>
      (dictatorSwap x).1 j = x.1 j)).card = bdry firstPositive j) ∧
    bdry firstPositive false = 2 ∧ bdry firstPositive true = 0 := by
  unfold IsWing
  decide

/-- For the singleton accepting vertex the identity permutation attains each unit boundary count. -/
theorem singleton_permutation_saturates :
    ∀ j : Bool, (Finset.univ.filter (fun x : Ones TwoBit.accept =>
      ((Equiv.refl _ x).1 : Cube Bool) j = x.1 j)).card = bdry TwoBit.accept j ∧
        bdry TwoBit.accept j = 1 := by decide

/-- Returning to the dictator's one-set from the antipode without changing a wing coordinate
forces precisely the singleton first coordinate. -/
theorem dictator_only_return :
    ∀ u ∈ zone firstPositive, ∀ G : Finset Bool,
      (G ⊆ Finset.univ \ {true} ∧ firstPositive (flipSet (antipode u) G) = true) ↔ G = {false} := by decide

/-- The weighted determinant inequality attains equality for every positive length vector:
each of the two return distances is precisely the length of the first coordinate. -/
theorem dictator_weighted_saturation (l : Bool → ℝ) :
    (∀ u ∈ zone firstPositive, ∃ G : Finset Bool, G ⊆ Finset.univ \ {true} ∧
        firstPositive (flipSet (antipode u) G) = true ∧ (∑ i ∈ G, l i) = l false ∧
        ∀ H : Finset Bool, H ⊆ Finset.univ \ {true} →
          firstPositive (flipSet (antipode u) H) = true → l false ≤ ∑ i ∈ H, l i) ∧
    (∑ _u ∈ zone firstPositive, l false) = ∑ j : Bool, l j * (bdry firstPositive j : ℝ) := by
  constructor
  · intro u hu
    have ha := (dictator_only_return u hu {false}).2 rfl
    refine ⟨{false},ha.1,ha.2,by simp,?_⟩
    intro H hsub hval
    rw [(dictator_only_return u hu H).1 ⟨hsub,hval⟩]
    simp
  · have hz : (zone firstPositive).card = 2 := by decide
    have hh := dictator_swap_saturates.2.2
    simp [hz, hh.1, hh.2]
    ring

end Qatlib.Papers.Influence26.InfluenceBound.AgreementExamples
