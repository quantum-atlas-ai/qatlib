/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.MettsChain
public import Qatlib.Papers.QImagTime19.MainResults.ProductClustering

/-!
# Complete product-basis readout in QMETTS

The measurement on pp. 5 and 13 of arXiv:1901.07653v3 is refined to one
outcome per bit string. Each outcome has a product representative for
the next preparation. Integrating the complete measurement against the
equilibrium law gives the thermal average for every sequence of bases.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.MettsProduct

open Matrix MettsColumns MettsChain LocalFilter ProductClustering

variable {ι : Type*} [Fintype ι]

/-- The branch operator for one complete basis label. -/
def projector (V : Matrix ι ι ℂ) (j : ι) : Matrix ι ι ℂ :=
  vecMulVec (V.col j) (star (V.col j))

/-- The post-measurement vector is a scalar multiple of the measured column. -/
theorem collapse (V : Matrix ι ι ℂ) (j : ι) (ψ : State ι) :
    act (projector V j) ψ = amp (act Vᴴ ψ) j • vector V j := by
  ext i
  simp only [act, projector, amp, vector, PiLp.coe_continuousLinearEquiv,
    PiLp.coe_symm_continuousLinearEquiv, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct,
    vecMulVec_apply, Matrix.col_apply, Pi.star_apply, Matrix.conjTranspose_apply,
    PiLp.smul_apply, smul_eq_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ => by ring

variable [DecidableEq ι]
variable {U V : Matrix ι ι ℂ}

/-- The branch operators are orthogonal projectors for a unitary basis. -/
theorem projective (hV : V ∈ unitaryGroup ι ℂ) (j k : ι) :
    (projector V j).IsHermitian ∧
      projector V j * projector V k = if j = k then projector V j else 0 := by
  have hh : Vᴴ * V = 1 := Unitary.star_mul_self_of_mem hV
  have h := congrArg (fun A : Matrix ι ι ℂ => A j k) hh
  change (Vᴴ * V) j k = (1 : Matrix ι ι ℂ) j k at h
  rw [Matrix.mul_apply, Matrix.one_apply] at h
  constructor
  · ext a b
    simp [projector, vecMulVec_apply, mul_comm]
  · ext a b
    rw [Matrix.mul_apply]
    calc
      _ = V a j * (∑ i, Vᴴ j i * V i k) * star (V b k) := by
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [projector, vecMulVec_apply, Matrix.col_apply, Pi.star_apply,
          Matrix.conjTranspose_apply]
        ring
      _ = _ := by
        rw [h]
        by_cases hj : j = k <;> simp [hj, projector, vecMulVec_apply]

/-- A label-resolving measurement sums to the identity. -/
theorem complete (hV : V ∈ unitaryGroup ι ℂ) : ∑ j, projector V j = 1 := by
  have hh : V * Vᴴ = 1 := Unitary.mul_star_self_of_mem hV
  rw [← hh]
  ext a b
  simp [projector, Matrix.sum_apply, Matrix.mul_apply, vecMulVec_apply]

/-- The transition law is the Born weight of the physical branch. -/
theorem born (H : Matrix ι ι ℂ) (β : ℝ) (U : Matrix ι ι ℂ)
    (hV : V ∈ unitaryGroup ι ℂ) (i j : ι) :
    ‖act (projector V j) (sample H β U i)‖ ^ 2 = transition H β U V i j := by
  rw [collapse, norm_smul, vector_norm hV, mul_one]
  rfl

variable {N : ℕ}

/-- An arbitrary choice of one single-qubit measurement basis per site. -/
def basis (B : Fin N → Matrix Bool Bool ℂ) : Matrix (Bits N) (Bits N) ℂ :=
  of fun x y => ∏ i, B i (x i) (y i)

/-- Single-qubit orthonormal bases suffice for a complete tensor basis. -/
theorem unitary {B : Fin N → Matrix Bool Bool ℂ} (hB : ∀ i, B i ∈ unitaryGroup Bool ℂ) :
    basis B ∈ unitaryGroup (Bits N) ℂ := by
  apply Matrix.mem_unitaryGroup_iff.mpr
  ext x y
  have h (i : Fin N) : B i * (B i)ᴴ = 1 := Unitary.mul_star_self_of_mem (hB i)
  calc
    _ = ∏ i, (B i * (B i)ᴴ) (x i) (y i) := by
      simp only [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Matrix.conjTranspose_apply,
        basis, Matrix.of_apply, star_prod, Finset.prod_mul_distrib, Fintype.prod_sum]
    _ = _ := by
      simp only [h, Matrix.one_apply]
      by_cases he : x = y
      · subst y
        simp
      · obtain ⟨i,hi⟩ := Function.ne_iff.mp he
        rw [ite_eq_right he]
        exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

/-- Every measured label gives a product state, ready for the next half-time filter. -/
theorem preparation (B : Fin N → Matrix Bool Bool ℂ) (j : Bits N) :
    Product (vector (basis B) j) :=
  ⟨fun i x => B i x (j i), fun _ => rfl⟩

/-- Each physical outcome has the stated probability and a normalized product
representative. The unnormalized branch retains its outcome amplitude. -/
theorem product_readout (H : Matrix (Bits N) (Bits N) ℂ) (β : ℝ)
    (U : Matrix (Bits N) (Bits N) ℂ) {B : Fin N → Matrix Bool Bool ℂ}
    (hB : ∀ i, B i ∈ unitaryGroup Bool ℂ) (i j : Bits N) :
    let V := basis B
    let ψ := sample H β U i
    Product (vector V j) ∧ ‖vector V j‖ = 1 ∧
      act (projector V j) ψ = amp (act Vᴴ ψ) j • vector V j ∧
      ‖act (projector V j) ψ‖ ^ 2 = transition H β U V i j :=
  ⟨preparation B j, vector_norm (unitary hB) j, collapse _ _ _,
    born H β U (unitary hB) i j⟩

/-- At equilibrium the tensor-basis protocol reproduces the thermal
expectation, with arbitrary choices of basis at each step and site. -/
theorem product_gibbs {H : Matrix (Bits N) (Bits N) ℂ} (hH : H.IsHermitian)
    (β : ℝ) {B : ℕ → Fin N → Matrix Bool Bool ℂ}
    (hB : ∀ k i, B k i ∈ unitaryGroup Bool ℂ) (k : ℕ)
    (A : Matrix (Bits N) (Bits N) ℂ) :
    ∑ i, (run H β (fun t => basis (B t)) k i : ℂ) *
      inner ℂ (sample H β (basis (B k)) i) (act A (sample H β (basis (B k)) i)) =
      thermal H β A :=
  gibbs hH β (B := fun t => basis (B t)) (fun t => unitary (hB t)) k A

end Qatlib.Papers.QImagTime19.MainResults.MettsProduct
