/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.SourceModel
import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Local operations in fixed register coordinates

For a step of [QImagTime19] (arXiv:1901.07653v3, Eqs. (29)–(32)), the
unitary on the purifying register must be the same for every value of the
untouched register. Rows of the amplitude matrix index the untouched
register and columns index the local register. We also separate this
requirement from the weaker block-diagonal condition in the earlier model.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.LocalSupport

open Matrix
open scoped Matrix.Norms.L2Operator

universe u v

variable {ι E : Type u} {D : Type v}

/-- The amplitude matrix in specified coordinates, with environment rows. -/
def amplitude [Fintype ι] (e : ι ≃ E × D) (ψ : State ι) : Matrix E D ℂ :=
  Matrix.of fun a b => amp ψ (e.symm (a,b))

/-- Interpret an amplitude matrix on the original register. -/
def state [Fintype ι] (e : ι ≃ E × D) (X : Matrix E D ℂ) : State ι :=
  (EuclideanSpace.equiv ι ℂ).symm fun x => X (e x).1 (e x).2

/-- The environment marginal of the pure state with amplitudes X. -/
def reduced [Fintype D] (X : Matrix E D ℂ) : Matrix E E ℂ := X * Xᴴ

/-- In the given splitting, act as the same local matrix on every block. -/
def lift [DecidableEq E] (e : ι ≃ E × D) (U : Matrix D D ℂ) : Matrix ι ι ℂ :=
  Matrix.of fun i j => if (e i).1 = (e j).1 then U (e i).2 (e j).2 else 0

/-- An exact local implementation uses one unitary independent of the environment. -/
def LocalUnitary [DecidableEq E] [Fintype D] [DecidableEq D]
    (e : ι ≃ E × D) (V : Matrix ι ι ℂ) : Prop :=
  ∃ U ∈ Matrix.unitaryGroup D ℂ, V = lift e U

/-- Recover the original amplitudes after forming the state. -/
theorem amplitude_state [Fintype ι] (e : ι ≃ E × D) (X : Matrix E D ℂ) :
    amplitude e (state e X) = X := by
  ext a b
  simp [amplitude, amp, state]

/-- Changing to matrix coordinates and back preserves the state. -/
theorem state_amplitude [Fintype ι] (e : ι ≃ E × D) (ψ : State ι) :
    state e (amplitude e ψ) = ψ := by
  apply (EuclideanSpace.equiv ι ℂ).injective
  funext i
  simp [amplitude, amp, state]

/-- The Frobenius mass is exactly the squared norm of the register state. -/
theorem state_norm_sq [Fintype ι] [Fintype E] [Fintype D]
    (e : ι ≃ E × D) (X : Matrix E D ℂ) :
    ‖state e X‖ ^ 2 = ∑ a, ∑ b, ‖X a b‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, ← e.symm.sum_comp]
  simp [state, Fintype.sum_prod_type]

/-- The partial trace in the chosen basis is the Gram matrix of the rows. -/
theorem reduced_eq [Fintype ι] [Fintype D] (e : ι ≃ E × D) (ψ : State ι) :
    reduced (amplitude e ψ) =
      partialTraceRight ((pureDensity ψ).submatrix e.symm e.symm) := by
  ext a b
  simp [reduced, Matrix.mul_apply, amplitude, partialTraceRight, pureDensity]

/-- Acting on the local subsystem multiplies the amplitude matrix on the
right by the transpose, with no conjugation. -/
theorem amplitude_act [Fintype ι] [Fintype E] [DecidableEq E] [Fintype D]
    (e : ι ≃ E × D) (U : Matrix D D ℂ) (ψ : State ι) :
    amplitude e (act (lift e U) ψ) = amplitude e ψ * Uᵀ := by
  ext a b
  change (lift e U *ᵥ (EuclideanSpace.equiv ι ℂ) ψ) (e.symm (a,b)) = _
  rw [Matrix.mulVec, dotProduct, ← e.symm.sum_comp]
  simp [lift, Fintype.sum_prod_type, Matrix.mul_apply, amplitude, amp, ite_mul, mul_comm]

/-- To apply the right multiplier U to X, use the local gate Uᵀ. -/
theorem act_right [Fintype ι] [Fintype E] [DecidableEq E] [Fintype D]
    (e : ι ≃ E × D) (U : Matrix D D ℂ) (X : Matrix E D ℂ) :
    act (lift e Uᵀ) (state e X) = state e (X * U) := by
  rw [← state_amplitude e (act _ _), amplitude_act, amplitude_state, Matrix.transpose_transpose]

/-- Lifting a product gives the product of the lifted matrices. -/
theorem lift_mul [Fintype ι] [Fintype E] [DecidableEq E] [Fintype D]
    (e : ι ≃ E × D) (A B : Matrix D D ℂ) :
    lift e A * lift e B = lift e (A * B) := by
  ext i j
  rw [Matrix.mul_apply, ← e.symm.sum_comp]
  by_cases h : (e i).1 = (e j).1
  · simp [lift, Fintype.sum_prod_type, Matrix.mul_apply, ite_mul, mul_ite, h]
  · simp [lift, Fintype.sum_prod_type, Matrix.mul_apply, ite_mul, mul_ite, h]

/-- The lift respects adjoints. -/
theorem lift_adjoint [DecidableEq E] (e : ι ≃ E × D) (U : Matrix D D ℂ) :
    (lift e U)ᴴ = lift e Uᴴ := by
  ext i j
  by_cases h : (e i).1 = (e j).1
  · simp [lift, h]
  · simp [lift, h, Ne.symm h]

/-- The lifted identity is the identity on the original register. -/
theorem lift_one [DecidableEq ι] [DecidableEq E] [DecidableEq D] (e : ι ≃ E × D) :
    lift e (1 : Matrix D D ℂ) = 1 := by
  ext i j
  simp only [lift, Matrix.of_apply, Matrix.one_apply]
  split_ifs with h h' h''
  all_goals first | rfl | exact False.elim (h'' (e.injective (Prod.ext h h'))) | subst j; simp_all

/-- A unitary on the chosen subsystem stays unitary on the entire register. -/
theorem lift_unitary [Fintype ι] [Fintype E] [Fintype D] [DecidableEq ι]
    [DecidableEq E] [DecidableEq D] (e : ι ≃ E × D) {U : Matrix D D ℂ}
    (hU : U ∈ Matrix.unitaryGroup D ℂ) :
    lift e U ∈ Matrix.unitaryGroup ι ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, lift_adjoint, lift_mul]
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose] at hU
  rw [hU, lift_one]

/-- The transpose implementing a unitary right multiplier is unitary. -/
theorem transpose_unitary [Fintype D] [DecidableEq D] {U : Matrix D D ℂ}
    (hU : U ∈ Matrix.unitaryGroup D ℂ) :
    Uᵀ ∈ Matrix.unitaryGroup D ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose] at hU
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  have h := congrArg Matrix.transpose hU
  change Uᵀ * (Uᴴ)ᵀ = 1
  simpa [Matrix.transpose_mul] using h

/-- A local gate preserves the density matrix on the untouched register. -/
theorem reduced_right [Fintype D] [DecidableEq D] (X : Matrix E D ℂ)
    {U : Matrix D D ℂ} (hU : U ∈ Matrix.unitaryGroup D ℂ) :
    reduced (X * U) = reduced X := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose] at hU
  rw [reduced, Matrix.conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc X U,
    hU, Matrix.mul_one, reduced]

/-- A gate on the specified k-qubit factor satisfies the older
block-diagonal condition for every budget q ≥ k. -/
theorem lift_actsOnAtMost [Fintype ι] [Fintype E] [Fintype D] [DecidableEq ι]
    [DecidableEq E] (e : ι ≃ E × D) (U : Matrix D D ℂ)
    {k q : ℕ} (hd : Fintype.card D = 2 ^ k) (hk : k ≤ q) :
    ActsOnAtMost q (lift e U) := by
  let f := ((e.trans (Equiv.prodComm E D)).trans
    (Equiv.prodCongr (Fintype.equivFinOfCardEq hd) (Equiv.refl E)))
  refine ⟨k,hk,E,inferInstance,f,?_⟩
  intro i j h
  exact ite_eq_right h

/-- The state distance is exactly the Frobenius distance of the two
amplitude matrices in the same coordinates. -/
theorem distance_sq [Fintype ι] [Fintype E] [Fintype D]
    (e : ι ≃ E × D) (ψ φ : State ι) :
    ‖ψ - φ‖ ^ 2 = ∑ a, ∑ b, ‖amplitude e ψ a b - amplitude e φ a b‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, ← e.symm.sum_comp]
  simp [amplitude, amp, Fintype.sum_prod_type]

/-- Matrix multiplication on the right by a unitary is implemented by
an exact local unitary on the indicated coordinates. -/
theorem right_unitary [Fintype ι] [Fintype E] [Fintype D] [DecidableEq ι]
    [DecidableEq E] [DecidableEq D] (e : ι ≃ E × D) {U : Matrix D D ℂ}
    (hU : U ∈ Matrix.unitaryGroup D ℂ) :
    lift e Uᵀ ∈ Matrix.unitaryGroup ι ℂ ∧ LocalUnitary e (lift e Uᵀ) ∧
      ∀ ψ : State ι, amplitude e (act (lift e Uᵀ) ψ) = amplitude e ψ * U := by
  refine ⟨lift_unitary e (transpose_unitary hU), ⟨_,transpose_unitary hU,rfl⟩,?_⟩
  intro ψ
  rw [amplitude_act, Matrix.transpose_transpose]

/-- A specified set of wires determines the environment and local indices.
Both factors retain their original site labels. -/
def splitSites {n : ℕ} (S : Finset (Fin n)) :
    (Fin n → Bool) ≃ ({i // i ∉ S} → Bool) × ({i // i ∈ S} → Bool) :=
  (Equiv.piEquivPiSubtypeProd (fun i => i ∈ S) (fun _ => Bool)).trans
    (Equiv.prodComm _ _)

/-- The physical local gate is independent of all unselected bits. -/
theorem splitSites_apply {n : ℕ} (S : Finset (Fin n))
    (U : Matrix (S → Bool) (S → Bool) ℂ) (x y : Fin n → Bool) :
    lift (splitSites S) U x y =
      if (fun i : {i // i ∉ S} => x i) = (fun i : {i // i ∉ S} => y i)
      then U (fun i => x i) (fun i => y i) else 0 := rfl

/-- The stronger support condition on a fixed subset implies the older
qubit budget, including the empty and full subsets. -/
theorem sites_budget {n q : ℕ} (S : Finset (Fin n))
    {V : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (hV : LocalUnitary (splitSites S) V) (hq : S.card ≤ q) :
    ActsOnAtMost q V := by
  obtain ⟨U,_,rfl⟩ := hV
  exact lift_actsOnAtMost (splitSites S) U (by simp) hq

/-- In the earlier test every diagonal matrix passes the zero-qubit budget. -/
theorem diagonal_zero [Fintype ι] [DecidableEq ι] (d : ι → ℂ) :
    ActsOnAtMost 0 (Matrix.diagonal d) := by
  refine ⟨0,le_rfl,ι,inferInstance,(Equiv.uniqueProd ι (Fin 1)).symm,?_⟩
  intro i j h
  exact Matrix.diagonal_apply_ne _ h

/-- Pauli Z passes the old zero-qubit test, yet no gate on any
one-dimensional local factor realizes it. -/
theorem zero_counterexample :
    let Z : Matrix Bool Bool ℂ := Matrix.diagonal (fun b => if b then -1 else 1)
    Z ∈ Matrix.unitaryGroup Bool ℂ ∧ ActsOnAtMost 0 Z ∧
      ∀ (e : Bool ≃ Bool × Fin 1), ¬ LocalUnitary e Z := by
  dsimp only
  refine ⟨?_,diagonal_zero _,?_⟩
  · rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    ext i j
    cases i <;> cases j <;>
      simp [Matrix.mul_apply, Matrix.diagonal_apply]
  · rintro e ⟨U,_,h⟩
    have h₀ := congrArg (fun A => A false false) h
    have h₁ := congrArg (fun A => A true true) h
    have he := Subsingleton.elim (e false).2 (e true).2
    simp [lift, he] at h₀ h₁
    norm_num [← h₀] at h₁

end Qatlib.Papers.QImagTime19.MainResults.LocalSupport
