/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module


public import Qatlib.Papers.QImagTime19.MainResults.QLanczosBound.QLanczosVariational
public import Mathlib.Analysis.InnerProductSpace.GramMatrix

/-!
# The QLanczos overlap and Hamiltonian pencil

For the states in arXiv:1901.07653v3, pp. 4–5 and Eq. (60) on p. 12,
the two matrices are physical inner products. Linear dependence is
permitted. A coefficient vector is admissible exactly when the state
it synthesizes is nonzero.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.QLanczosBound.Pencil

open Matrix
open scoped InnerProductSpace Matrix.Norms.L2Operator ComplexConjugate ComplexOrder

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι]
variable {H : Matrix ι ι ℂ} {v : κ → State ι}

/-- The physical trial subspace spanned by the chosen time labels. -/
def trialSpace (v : κ → State ι) : Submodule ℂ (State ι) := Submodule.span ℂ (Set.range v)

/-- The Hamiltonian matrix in the generally nonorthogonal family of states. -/
def energyMatrix (H : Matrix ι ι ℂ) (v : κ → State ι) : Matrix κ κ ℂ :=
  Matrix.of fun i j => ⟪v i, hamCLM H (v j)⟫_ℂ

/-- Hermiticity gives a symmetric operator in the existing state model. -/
theorem ham_symmetric (hH : H.IsHermitian) : (hamCLM H).toLinearMap.IsSymmetric :=
  Matrix.isSymmetric_toEuclideanLin_iff.mpr hH

/-- The Hamiltonian part of the pencil is Hermitian even for dependent data. -/
theorem energy_hermitian (hH : H.IsHermitian) (v : κ → State ι) :
    (energyMatrix H v).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  exact (inner_conj_symm _ _).trans (ham_symmetric hH _ _)

omit [Fintype ι] [DecidableEq ι] in
/-- Every retained vector is in the trial space. -/
theorem mem_trial (v : κ → State ι) (j : κ) : v j ∈ trialSpace v :=
  Submodule.subset_span (Set.mem_range_self j)

variable [Fintype κ]

/-- Physical state with coefficients x, before normalization. -/
def synthesize (v : κ → State ι) (x : κ → ℂ) : State ι := ∑ i, x i • v i

omit [Fintype ι] [DecidableEq ι] in
/-- The state space is exactly the set of realizable superpositions. -/
theorem trial_iff {y : State ι} :
    y ∈ trialSpace v ↔ ∃ x : κ → ℂ, synthesize v x = y :=
  Submodule.mem_span_range_iff_exists_fun ℂ

omit [Fintype ι] [DecidableEq ι] in
/-- Each superposition lies in the physical space. -/
theorem synthesize_mem (v : κ → State ι) (x : κ → ℂ) : synthesize v x ∈ trialSpace v :=
  trial_iff.mpr ⟨x,rfl⟩

omit [DecidableEq ι] in
/-- Row i of the overlap matrix evaluates the i-th physical overlap. -/
theorem gram_action (v : κ → State ι) (x : κ → ℂ) (i : κ) :
    (gram ℂ v *ᵥ x) i = ⟪v i, synthesize v x⟫_ℂ := by
  simp only [mulVec,dotProduct,gram_apply,synthesize,inner_sum,inner_smul_right,mul_comm]

/-- Row i of the Hamiltonian matrix evaluates the same overlap after H acts. -/
theorem energy_action (H : Matrix ι ι ℂ) (v : κ → State ι) (x : κ → ℂ) (i : κ) :
    (energyMatrix H v *ᵥ x) i = ⟪v i, hamCLM H (synthesize v x)⟫_ℂ := by
  simp only [mulVec,dotProduct,energyMatrix,of_apply,synthesize,map_sum,map_smul,
    inner_sum,inner_smul_right,mul_comm]

omit [DecidableEq ι] in
/-- The overlap quadratic form is the squared norm of the physical state. -/
theorem overlap_norm (v : κ → State ι) (x : κ → ℂ) :
    star x ⬝ᵥ (gram ℂ v *ᵥ x) = (‖synthesize v x‖ : ℂ)^2 := by
  rw [star_dotProduct_gram_mulVec,inner_self_eq_norm_sq_to_K]
  rfl

/-- The energy quadratic form uses the very same physical state. -/
theorem energy_form (H : Matrix ι ι ℂ) (v : κ → State ι) (x : κ → ℂ) :
    star x ⬝ᵥ (energyMatrix H v *ᵥ x) = ⟪synthesize v x,hamCLM H (synthesize v x)⟫_ℂ := by
  conv_rhs => lhs; unfold synthesize
  simp only [dotProduct, energy_action, Pi.star_apply, sum_inner, inner_smul_left]
  rfl

omit [DecidableEq ι] in
/-- A zero direction of the Gram matrix represents the zero physical vector.
A nonzero coefficient vector alone does not suffice. -/
theorem gram_kernel (v : κ → State ι) (x : κ → ℂ) :
    gram ℂ v *ᵥ x = 0 ↔ synthesize v x = 0 := by
  constructor
  · intro h
    have hq := star_dotProduct_gram_mulVec v x x
    rw [h,dotProduct_zero] at hq
    exact inner_self_eq_zero.mp hq.symm
  · intro h
    funext i
    rw [gram_action,h,inner_zero_right]
    rfl

/-- A null direction solves the unfiltered generalized equation at every
complex value, so those directions must be excluded. -/
theorem null_equation (H : Matrix ι ι ℂ) {x : κ → ℂ}
    (hx : gram ℂ v *ᵥ x = 0) (e : ℂ) :
    energyMatrix H v *ᵥ x = e • (gram ℂ v *ᵥ x) := by
  rw [hx, smul_zero]
  funext i
  rw [energy_action, (gram_kernel v x).mp hx, map_zero, inner_zero_right]
  rfl

/-- A generalized Ritz value with a nonzero physical vector. -/
def IsRoot (H : Matrix ι ι ℂ) (v : κ → State ι) (e : ℂ) : Prop :=
  ∃ x : κ → ℂ, gram ℂ v *ᵥ x ≠ 0 ∧ energyMatrix H v *ᵥ x = e • (gram ℂ v *ᵥ x)

/-- With independent columns this is the usual nonzero-coefficient condition. -/
theorem root_of_independent (h : LinearIndependent ℂ v) (H : Matrix ι ι ℂ) (e : ℂ) :
    IsRoot H v e ↔ ∃ x : κ → ℂ, x ≠ 0 ∧ energyMatrix H v *ᵥ x = e • (gram ℂ v *ᵥ x) := by
  have hx (x : κ → ℂ) : gram ℂ v *ᵥ x = 0 ↔ x = 0 := by
    rw [gram_kernel]
    exact ⟨fun he => funext (Fintype.linearIndependent_iff.mp h x he),by rintro rfl; simp [synthesize]⟩
  simp only [IsRoot, Ne, hx]

end Qatlib.Papers.QImagTime19.MainResults.QLanczosBound.Pencil
