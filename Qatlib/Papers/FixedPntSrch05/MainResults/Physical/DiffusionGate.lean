/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.FixedPntSrch05.MainResults.Physical.Preparation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Conjugating the source reflection implements the joint diffusion

An alternate algorithm for directed quantum search, arXiv:quant-ph/0505007v1.
See also A new algorithm for fixed point quantum search, v3.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.FixedPntSrch05.MainResults.Physical

open Qatlib.Papers.FixedPntSrch05.MainResults
open Matrix Qatlib.Foundations.PureStateMath
variable {I : Type} [Fintype I] [DecidableEq I] {M : I → Bool} {ψ : QState I}
variable {ε r f : ℝ} {q n j : ℕ}


namespace Directed

open Reflection

omit [DecidableEq I] in
/-- Conjugation transports the rank-one operator for any complex column. -/
theorem transport (U : Matrix I I ℂ) (v : QState I) :
    U * outerProduct v * Uᴴ = outerProduct (ApplyGate U v) := by
  have he : star v ᵥ* Uᴴ = star (U *ᵥ v) := by
    funext i
    simp only [vecMul,dotProduct,Pi.star_apply,conjTranspose_apply,mulVec_apply_eq_sum,
      star_sum,star_mul]
  change U * vecMulVec v (star v) * Uᴴ = vecMulVec (U *ᵥ v) (star (U *ᵥ v))
  rw [mul_vecMulVec,vecMulVec_mul,he]

/-- The whole diffusion matrix, beyond its restriction to the invariant plane. -/
theorem conjugation {U : Matrix I I ℂ} (hu : U ∈ unitaryGroup I ℂ) (v : QState I) :
    U * diffuse v * Uᴴ = diffuse (ApplyGate U v) := by
  have h := Matrix.mem_unitaryGroup_iff.mp hu
  rw [Matrix.star_eq_conjTranspose] at h
  rw [diffuse,diffuse,ReflectionAbout,ReflectionAbout,Matrix.mul_sub,Matrix.sub_mul,
    Matrix.mul_one,h,Matrix.mul_smul,Matrix.smul_mul,transport]

/-- Selective inversion about the source vector. The source has eigenvalue
one and all other basis vectors have eigenvalue minus one. -/
theorem selective (i : I) (x : QState I) (j : I) :
    (diffuse (Ket i) *ᵥ x) j = if j = i then x j else -x j := by
  have e : Qatlib.Foundations.PureStateMath.Inner (Ket i) x = x i := by
    simp [Qatlib.Foundations.PureStateMath.Inner,dotProduct,Ket]
  rw [diffuse,reflectionAbout_mulVec,outerProduct_mulVec,e]
  by_cases h : j = i
  · subst j
    simp
    ring
  · simp [h,Ket]

/-- The exact diffusion word in Figure 2, with an adjustable first ancilla. -/
def word (r : ℝ) (U : Matrix I I ℂ) (i : I) :=
  TensorGate (tilt r) U * diffuse (Ket (false,i)) * (TensorGate (tilt r) U)ᴴ

/-- The Hadamard specialization recovers the two joint tensor factors. -/
theorem hadamard_word (U : Matrix I I ℂ) (i : I) :
    word (1/2) U i = TensorGate Hadamard U * diffuse (Ket (false,i)) *
      (TensorGate Hadamard U)ᴴ := by rw [word,half_tilt]

/-- The physical gate sequence realizes the exact reflection used in the measurement tree. -/
theorem word_action {U : Matrix I I ℂ} (hu : U ∈ unitaryGroup I ℂ)
    (hr : r ∈ Set.Icc (0:ℝ) 1) (i : I) :
    word r U i = diffuse (joint (coin r) (ApplyGate U (Ket i))) := by
  rw [word, conjugation (tensorGate_unitary (tilt_unitary hr) hu),
    ← tensorState_ket_ket, applyGate_tensorGate,tilt_input]
  rfl

/-- Actual one-query word maps the measured zero slice to the continuing branch. -/
theorem circuit_step {U : Matrix I I ℂ} (hu : U ∈ unitaryGroup I ℂ)
    (hr : r ∈ Set.Icc (0:ℝ) 1) (i : I) (M : I → Bool) (v : QState (Bool × I)) :
    word r U i *ᵥ (fun x => (testGate (select M) *ᵥ blank v) (x,false)) =
      advance (select M) (joint (coin r) (ApplyGate U (Ket i))) v := by
  rw [word_action hu hr,advance_gate]

end Directed

end Qatlib.Papers.FixedPntSrch05.MainResults.Physical
