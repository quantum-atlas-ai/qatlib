/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.Reindex
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Qatlib.Foundations.Information.States.PureStateMath.PolymorphicPartialTrace
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Left/right ancilla swap bridge, Kraus discard decomposition, and exact OAA column recovery (`Q = 1`)

Provides lightweight (`Q = 1`, `P = 0`) algebraic bridges connecting left-ancilla (`A × I`) and
right-ancilla (`I × A`) bipartite state conventions over `PolymorphicPartialTrace`:

* `swapMatrix`, `partialTraceRight_eq_partialTraceLeft_swap`,
  `partialTraceLeft_eq_partialTraceRight_swap`: exact subsystem-swap equivalence between
  `partialTraceLeft` and `partialTraceRight`.
* `rightFiberInit`, `rightKraus`, `partialTraceRight_init_eq_kraus_sum`,
  `rightKraus_sum_conjTranspose_mul_eq_one`, `norm_rightKraus_le_one`: Kraus-branch
  decomposition and contraction bound for unitary block discard channels.
* `oaaWord`, `oaaWord_mem_unitaryGroup`, `compress_oaaWord_eq_cubic`,
  `oaaWord_mul_isometry_eq_of_two_smul_compress`: polymorphic oblivious amplitude amplification
  cubic block identity and leak-free full-column recovery when `2 • (Jᴴ * U * J) = V` is unitary.
-/

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Qatlib.Foundations.PureStateMath.AncillaSwapBridge

open Matrix
open Qatlib.Foundations.PureStateMath.PolymorphicPartialTrace
open scoped BigOperators Matrix Matrix.Norms.L2Operator

/-! ## Section 1: Subsystem swap bridge between left and right partial trace -/

/-- Reindex a bipartite matrix on `A × B` to `B × A` by swapping the two subsystems. -/
def swapMatrix {A B R : Type*} (ρ : Matrix (A × B) (A × B) R) : Matrix (B × A) (B × A) R :=
  Matrix.reindex (Equiv.prodComm A B) (Equiv.prodComm A B) ρ

/-- Entrywise evaluation of `swapMatrix`. -/
@[simp] theorem swapMatrix_apply {A B R : Type*} (ρ : Matrix (A × B) (A × B) R)
    (b₁ : B) (a₁ : A) (b₂ : B) (a₂ : A) :
    swapMatrix ρ (b₁, a₁) (b₂, a₂) = ρ (a₁, b₁) (a₂, b₂) := rfl

/-- Swapping twice is the identity. -/
@[simp] theorem swapMatrix_swapMatrix {A B R : Type*} (ρ : Matrix (A × B) (A × B) R) :
    swapMatrix (swapMatrix ρ) = ρ := by
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  rfl

/-- Right partial trace equals left partial trace after swapping subsystems. -/
theorem partialTraceRight_eq_partialTraceLeft_swap {A B R : Type*} [Fintype B] [AddCommMonoid R]
    (ρ : Matrix (A × B) (A × B) R) :
    partialTraceRight ρ = partialTraceLeft (swapMatrix ρ) := by
  ext i j
  rfl

/-- Left partial trace equals right partial trace after swapping subsystems. -/
theorem partialTraceLeft_eq_partialTraceRight_swap {A B R : Type*} [Fintype A] [AddCommMonoid R]
    (ρ : Matrix (A × B) (A × B) R) :
    partialTraceLeft ρ = partialTraceRight (swapMatrix ρ) := by
  ext i j
  rfl

/-- `swapMatrix` commutes with matrix multiplication. -/
theorem swapMatrix_mul {A B R : Type*} [Fintype A] [Fintype B] [NonUnitalNonAssocSemiring R]
    (X Y : Matrix (A × B) (A × B) R) :
    swapMatrix (X * Y) = swapMatrix X * swapMatrix Y := by
  ext ⟨b₁, a₁⟩ ⟨b₂, a₂⟩
  simp only [swapMatrix_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  exact Finset.sum_comm

/-- `swapMatrix` commutes with conjugate transpose. -/
@[simp] theorem swapMatrix_conjTranspose {A B : Type*} (X : Matrix (A × B) (A × B) ℂ) :
    swapMatrix Xᴴ = (swapMatrix X)ᴴ := by
  ext ⟨b₁, a₁⟩ ⟨b₂, a₂⟩
  rfl

/-- `swapMatrix` preserves membership in the unitary group. -/
theorem swapMatrix_mem_unitaryGroup {A B : Type*} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] {W : Matrix (A × B) (A × B) ℂ}
    (hW : W ∈ Matrix.unitaryGroup (A × B) ℂ) :
    swapMatrix W ∈ Matrix.unitaryGroup (B × A) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff'] at hW ⊢
  rw [Matrix.star_eq_conjTranspose, ← swapMatrix_conjTranspose, ← swapMatrix_mul]
  have h1 : Wᴴ * W = 1 := by simpa only [Matrix.star_eq_conjTranspose] using hW
  rw [h1]
  ext ⟨b₁, a₁⟩ ⟨b₂, a₂⟩
  simp [Matrix.one_apply, Prod.ext_iff, and_comm]

/-! ## Section 2: Right-ancilla and left-ancilla initialized fibers and Kraus decomposition -/

/-- Isometric embedding `|i⟩ ↦ |i, z⟩` preparing right ancilla state `z : A`. -/
def rightFiberInit {I A : Type*} [DecidableEq I] [DecidableEq A] (z : A) :
    Matrix (I × A) I ℂ :=
  Matrix.of fun p i => if p = (i, z) then (1 : ℂ) else 0

/-- Isometric embedding `|i⟩ ↦ |z, i⟩` preparing left ancilla state `z : A`. -/
def leftFiberInit {A I : Type*} [DecidableEq A] [DecidableEq I] (z : A) :
    Matrix (A × I) I ℂ :=
  Matrix.of fun p i => if p = (z, i) then (1 : ℂ) else 0

/-- Right-ancilla Kraus branch `(K_y)_{ij} = W_{(i, y), (j, z)}` from ancilla input `z` to `y`. -/
def rightKraus {I A : Type*} (W : Matrix (I × A) (I × A) ℂ) (z y : A) : Matrix I I ℂ :=
  fun i j => W (i, y) (j, z)

/-- Left-ancilla Kraus branch `(K_y)_{ij} = W_{(y, i), (z, j)}` from ancilla input `z` to `y`. -/
def leftKraus {A I : Type*} (W : Matrix (A × I) (A × I) ℂ) (z y : A) : Matrix I I ℂ :=
  fun i j => W (y, i) (z, j)

/-- Swapping subsystems identifies right-ancilla Kraus branches with left-ancilla branches. -/
@[simp] theorem leftKraus_swapMatrix {I A : Type*}
    (W : Matrix (I × A) (I × A) ℂ) (z y : A) :
    leftKraus (swapMatrix W) z y = rightKraus W z y := rfl

/-- Swapping subsystems identifies right-ancilla Kraus branches of `swapMatrix W` with
left-ancilla branches of `W`. -/
@[simp] theorem rightKraus_swapMatrix {A I : Type*}
    (W : Matrix (A × I) (A × I) ℂ) (z y : A) :
    rightKraus (swapMatrix W) z y = leftKraus W z y := rfl

/-- `rightFiberInit z` is an isometry (`Jᴴ * J = 1`). -/
theorem rightFiberInit_isIsometry {I A : Type*} [Fintype I] [DecidableEq I]
    [Fintype A] [DecidableEq A] (z : A) :
    (rightFiberInit (I := I) z)ᴴ * rightFiberInit (I := I) z = 1 := by
  ext i j
  simp [rightFiberInit, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, eq_comm]

/-- `leftFiberInit z` is an isometry (`Jᴴ * J = 1`). -/
theorem leftFiberInit_isIsometry {A I : Type*} [Fintype A] [DecidableEq A]
    [Fintype I] [DecidableEq I] (z : A) :
    (leftFiberInit (I := I) z)ᴴ * leftFiberInit (I := I) z = 1 := by
  ext i j
  simp [leftFiberInit, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, eq_comm]

/-- The diagonal right-ancilla Kraus branch `rightKraus W z z` equals the compressed block
`Jᴴ * W * J`. -/
theorem rightKraus_self_eq_compress {I A : Type*} [Fintype I] [DecidableEq I]
    [Fintype A] [DecidableEq A] (W : Matrix (I × A) (I × A) ℂ) (z : A) :
    rightKraus W z z = (rightFiberInit (I := I) z)ᴴ * W * rightFiberInit (I := I) z := by
  ext i j
  simp [rightKraus, rightFiberInit, Matrix.mul_apply, Matrix.conjTranspose_apply]

/-- Product of `W` with `rightFiberInit z` evaluated at entry `((i, y), j)`. -/
theorem mul_rightFiberInit_apply {I A : Type*} [Fintype I] [DecidableEq I]
    [Fintype A] [DecidableEq A] (W : Matrix (I × A) (I × A) ℂ) (z y : A) (i j : I) :
    (W * rightFiberInit (I := I) z) (i, y) j = rightKraus W z y i j := by
  simp [rightKraus, rightFiberInit, Matrix.mul_apply]

/-- Tracing out the right ancilla after applying `W` to `|z⟩⟨z|`-initialized system state `ρ`
equals the Kraus sum `∑_y K_y ρ K_yᴴ`. -/
theorem partialTraceRight_init_eq_kraus_sum {I A : Type*} [Fintype I] [DecidableEq I]
    [Fintype A] [DecidableEq A] (W : Matrix (I × A) (I × A) ℂ) (z : A) (ρ : Matrix I I ℂ) :
    partialTraceRight (W * rightFiberInit (I := I) z * ρ * (rightFiberInit (I := I) z)ᴴ * Wᴴ) =
      ∑ y : A, rightKraus W z y * ρ * (rightKraus W z y)ᴴ := by
  let B : Matrix (I × A) I ℂ := W * rightFiberInit (I := I) z
  have h1 : W * rightFiberInit (I := I) z * ρ * (rightFiberInit (I := I) z)ᴴ * Wᴴ =
      B * ρ * Bᴴ := by
    dsimp only [B]
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  have hB : ∀ y i j, B (i, y) j = rightKraus W z y i j := fun y i j =>
    mul_rightFiberInit_apply W z y i j
  rw [h1]
  ext i j
  simp only [partialTraceRight_apply, Matrix.sum_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply]
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro k _
  rw [hB y j k]
  congr 1
  apply Finset.sum_congr rfl
  intro l _
  rw [hB y i l]

/-- Tracing out the left ancilla after applying `W` to `|z⟩⟨z|`-initialized system state `ρ`
equals the Kraus sum `∑_y K_y ρ K_yᴴ`. -/
theorem partialTraceLeft_init_eq_kraus_sum {A I : Type*} [Fintype A] [DecidableEq A]
    [Fintype I] [DecidableEq I] (W : Matrix (A × I) (A × I) ℂ) (z : A) (ρ : Matrix I I ℂ) :
    partialTraceLeft (W * leftFiberInit (I := I) z * ρ * (leftFiberInit (I := I) z)ᴴ * Wᴴ) =
      ∑ y : A, leftKraus W z y * ρ * (leftKraus W z y)ᴴ := by
  let B : Matrix (A × I) I ℂ := W * leftFiberInit (I := I) z
  have h1 : W * leftFiberInit (I := I) z * ρ * (leftFiberInit (I := I) z)ᴴ * Wᴴ =
      B * ρ * Bᴴ := by
    dsimp only [B]
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  have hB : ∀ y i j, B (y, i) j = leftKraus W z y i j := fun y i j => by
    dsimp only [B]
    simp [leftKraus, leftFiberInit, Matrix.mul_apply]
  rw [h1]
  ext i j
  simp only [partialTraceLeft_apply, Matrix.sum_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply]
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro k _
  rw [hB y j k]
  congr 1
  apply Finset.sum_congr rfl
  intro l _
  rw [hB y i l]

/-- Completeness of right-ancilla Kraus branches for a unitary dilation `W`:
`∑_y K_yᴴ * K_y = 1`. -/
theorem rightKraus_sum_conjTranspose_mul_eq_one {I A : Type*} [Fintype I] [DecidableEq I]
    [Fintype A] [DecidableEq A] {W : Matrix (I × A) (I × A) ℂ}
    (hW : W ∈ Matrix.unitaryGroup (I × A) ℂ) (z : A) :
    (∑ y : A, (rightKraus W z y)ᴴ * rightKraus W z y) = 1 := by
  have hu : Wᴴ * W = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hW
  ext i j
  have he := congrFun (congrFun hu (i, z)) (j, z)
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type,
    Matrix.one_apply, Prod.mk.injEq, and_true] at he
  rw [Finset.sum_comm] at he
  simpa [rightKraus, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.one_apply] using he

/-- Completeness of left-ancilla Kraus branches for a unitary dilation `W`. -/
theorem leftKraus_sum_conjTranspose_mul_eq_one {A I : Type*} [Fintype A] [DecidableEq A]
    [Fintype I] [DecidableEq I] {W : Matrix (A × I) (A × I) ℂ}
    (hW : W ∈ Matrix.unitaryGroup (A × I) ℂ) (z : A) :
    (∑ y : A, (leftKraus W z y)ᴴ * leftKraus W z y) = 1 := by
  have h := rightKraus_sum_conjTranspose_mul_eq_one (swapMatrix_mem_unitaryGroup hW) z
  simpa only [rightKraus_swapMatrix] using h

private theorem isometry_norm_le_one {D M : Type*} [Fintype D] [Fintype M] [DecidableEq M]
    (U : Matrix D M ℂ) (hU : Uᴴ * U = 1) : ‖U‖ ≤ 1 := by
  have h := Matrix.l2_opNorm_conjTranspose_mul_self U
  rw [hU] at h
  have h₁ : ‖(1 : Matrix M M ℂ)‖ ≤ 1 := by
    rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).2 (fun _ => by simp)
  nlinarith [norm_nonneg U]

/-- Every right-ancilla Kraus branch of a unitary dilation is a contraction (`‖K_y‖ ≤ 1`) in
`L2Operator` norm. -/
theorem norm_rightKraus_le_one {I A : Type*} [Fintype I] [DecidableEq I]
    [Fintype A] [DecidableEq A] {W : Matrix (I × A) (I × A) ℂ}
    (hW : W ∈ Matrix.unitaryGroup (I × A) ℂ) (z y : A) :
    ‖rightKraus W z y‖ ≤ 1 := by
  have hK : rightKraus W z y = (rightFiberInit (I := I) y)ᴴ * W * rightFiberInit (I := I) z := by
    ext i j
    simp [rightKraus, rightFiberInit, Matrix.mul_apply, Matrix.conjTranspose_apply]
  have hWy : ‖(rightFiberInit (I := I) y)ᴴ‖ ≤ 1 := by
    rw [Matrix.l2_opNorm_conjTranspose]
    exact isometry_norm_le_one _ (rightFiberInit_isIsometry y)
  have hWz : ‖rightFiberInit (I := I) z‖ ≤ 1 :=
    isometry_norm_le_one _ (rightFiberInit_isIsometry z)
  have hWnorm : ‖W‖ ≤ 1 :=
    isometry_norm_le_one W
      (by simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hW)
  rw [hK]
  calc
    ‖(rightFiberInit (I := I) y)ᴴ * W * rightFiberInit (I := I) z‖
        ≤ ‖(rightFiberInit (I := I) y)ᴴ * W‖ * ‖rightFiberInit (I := I) z‖ :=
          Matrix.l2_opNorm_mul _ _
    _ ≤ (‖(rightFiberInit (I := I) y)ᴴ‖ * ‖W‖) * ‖rightFiberInit (I := I) z‖ :=
        mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
    _ ≤ (1 * 1) * 1 := by gcongr
    _ = 1 := by norm_num

/-- Every left-ancilla Kraus branch of a unitary dilation is a contraction (`‖K_y‖ ≤ 1`) in
`L2Operator` norm. -/
theorem norm_leftKraus_le_one {A I : Type*} [Fintype A] [DecidableEq A]
    [Fintype I] [DecidableEq I] {W : Matrix (A × I) (A × I) ℂ}
    (hW : W ∈ Matrix.unitaryGroup (A × I) ℂ) (z y : A) :
    ‖leftKraus W z y‖ ≤ 1 := by
  have h := norm_rightKraus_le_one (swapMatrix_mem_unitaryGroup hW) z y
  simpa only [rightKraus_swapMatrix] using h

/-! ## Section 3: Polymorphic OAA cubic block identity and leak-free full-column recovery -/

/-- Single-step oblivious amplitude amplification operator `-(U R Uᴴ R U)` with
`R = 1 - 2 • (J * Jᴴ)`. -/
def oaaWord {H I : Type*} [Fintype H] [DecidableEq H] [Fintype I] [DecidableEq I]
    (J : Matrix H I ℂ) (U : Matrix H H ℂ) : Matrix H H ℂ :=
  -(U * (1 - (2 : ℂ) • (J * Jᴴ)) * Uᴴ * (1 - (2 : ℂ) • (J * Jᴴ)) * U)

/-- For an isometry `J` (`Jᴴ * J = 1`), the reflection `R = 1 - 2 J Jᴴ` is Hermitian and
involutory, hence unitary. -/
theorem reflection_mem_unitaryGroup {H I : Type*} [Fintype H] [DecidableEq H]
    [Fintype I] [DecidableEq I] {J : Matrix H I ℂ} (hJ : Jᴴ * J = 1) :
    (1 - (2 : ℂ) • (J * Jᴴ)) ∈ Matrix.unitaryGroup H ℂ := by
  have hP2 : (J * Jᴴ) * (J * Jᴴ) = J * Jᴴ := by
    calc
      (J * Jᴴ) * (J * Jᴴ) = J * (Jᴴ * J) * Jᴴ := by simp only [Matrix.mul_assoc]
      _ = J * Jᴴ := by rw [hJ, Matrix.mul_one]
  have hPs : (J * Jᴴ)ᴴ = J * Jᴴ := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have hRs : (1 - (2 : ℂ) • (J * Jᴴ))ᴴ = 1 - (2 : ℂ) • (J * Jᴴ) := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.conjTranspose_smul, hPs]
    simp
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, hRs]
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
    Matrix.smul_mul, Matrix.mul_smul, hP2]
  ext a b
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- `oaaWord J U` is unitary whenever `J` is an isometry and `U` is unitary. -/
theorem oaaWord_mem_unitaryGroup {H I : Type*} [Fintype H] [DecidableEq H]
    [Fintype I] [DecidableEq I] {J : Matrix H I ℂ} {U : Matrix H H ℂ}
    (hJ : Jᴴ * J = 1) (hU : U ∈ Matrix.unitaryGroup H ℂ) :
    oaaWord J U ∈ Matrix.unitaryGroup H ℂ := by
  let R : Matrix H H ℂ := 1 - (2 : ℂ) • (J * Jᴴ)
  have hR : R ∈ Matrix.unitaryGroup H ℂ := reflection_mem_unitaryGroup hJ
  have hUstar : Uᴴ ∈ Matrix.unitaryGroup H ℂ := by
    simpa only [Matrix.star_eq_conjTranspose] using Unitary.star_mem hU
  have hprod : U * R * Uᴴ * R * U ∈ Matrix.unitaryGroup H ℂ :=
    (Matrix.unitaryGroup H ℂ).mul_mem
      ((Matrix.unitaryGroup H ℂ).mul_mem
        ((Matrix.unitaryGroup H ℂ).mul_mem
          ((Matrix.unitaryGroup H ℂ).mul_mem hU hR) hUstar) hR) hU
  rw [oaaWord, Matrix.mem_unitaryGroup_iff']
  have hprod' := Matrix.mem_unitaryGroup_iff'.mp hprod
  simpa only [R, star_neg, neg_mul_neg] using hprod'

/-- Polymorphic oblivious amplitude amplification cubic block identity (`P18_amplified`):
`Jᴴ * oaaWord J U * J = 3 • (Jᴴ * U * J) - 4 • ((Jᴴ * U * J) * (Jᴴ * U * J)ᴴ * (Jᴴ * U * J))`. -/
theorem compress_oaaWord_eq_cubic {H I : Type*} [Fintype H] [DecidableEq H]
    [Fintype I] [DecidableEq I] {J : Matrix H I ℂ} {U : Matrix H H ℂ}
    (hJ : Jᴴ * J = 1) (hU : U ∈ Matrix.unitaryGroup H ℂ) :
    Jᴴ * oaaWord J U * J =
      (3 : ℂ) • (Jᴴ * U * J) - (4 : ℂ) • ((Jᴴ * U * J) * (Jᴴ * U * J)ᴴ * (Jᴴ * U * J)) := by
  have hUU : U * Uᴴ = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU
  have hUhU : Uᴴ * U = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
  have hXstar : (Jᴴ * U * J)ᴴ = Jᴴ * Uᴴ * J := by
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [oaaWord, hXstar]
  simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
  have h1 : (2 : ℂ) • (Jᴴ * (U * (J * (Jᴴ * (Uᴴ * (U * J)))))) = (2 : ℂ) • (Jᴴ * (U * J)) := by
    rw [← Matrix.mul_assoc Uᴴ U J, hUhU, Matrix.one_mul,
      ← Matrix.mul_assoc J Jᴴ J, Matrix.mul_assoc J, hJ, Matrix.mul_one]
  have h2 : Jᴴ * (U * (Uᴴ * (J * (Jᴴ * (U * J))))) = Jᴴ * (U * J) := by
    rw [← Matrix.mul_assoc U Uᴴ, hUU, Matrix.one_mul, ← Matrix.mul_assoc Jᴴ J, hJ, Matrix.one_mul]
  have h3 : Jᴴ * (U * (Uᴴ * (U * J))) = Jᴴ * (U * J) := by
    rw [← Matrix.mul_assoc Uᴴ U J, hUhU, Matrix.one_mul]
  rw [h1, h2, h3]
  ext i j
  simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Zero-leakage full-column recovery (`P18_exact`): if `J` is an isometry, `U` and `V` are
unitary, and `2 • (Jᴴ * U * J) = V`, then `oaaWord J U * J = J * V`. -/
theorem oaaWord_mul_isometry_eq_of_two_smul_compress {H I : Type*} [Fintype H] [DecidableEq H]
    [Fintype I] [DecidableEq I] {J : Matrix H I ℂ} {U : Matrix H H ℂ} {V : Matrix I I ℂ}
    (hJ : Jᴴ * J = 1) (hU : U ∈ Matrix.unitaryGroup H ℂ) (hV : V ∈ Matrix.unitaryGroup I ℂ)
    (hblock : (2 : ℂ) • (Jᴴ * U * J) = V) :
    oaaWord J U * J = J * V := by
  let A := oaaWord J U
  have hA : A ∈ Matrix.unitaryGroup H ℂ := oaaWord_mem_unitaryGroup hJ hU
  have hAA : Aᴴ * A = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hA
  have hVV : V * Vᴴ = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hV
  have hVhV : Vᴴ * V = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hV
  have hX : Jᴴ * U * J = ((1 / 2 : ℂ)) • V := by
    rw [← hblock, smul_smul]
    norm_num
  have hAJ : Jᴴ * A * J = V := by
    have hc := compress_oaaWord_eq_cubic hJ hU
    change Jᴴ * A * J = _ at hc
    rw [hc, hX, Matrix.conjTranspose_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, smul_smul, hVV, Matrix.smul_mul, Matrix.one_mul, smul_smul,
      smul_smul, ← sub_smul]
    norm_num
  have hAJstar : Jᴴ * Aᴴ * J = Vᴴ := by
    have h := congrArg Matrix.conjTranspose hAJ
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc] using h
  -- Show `(A * J - J * V)ᴴ * (A * J - J * V) = 0`, hence every entry vanishes.
  let M : Matrix H I ℂ := A * J - J * V
  have hMM : Mᴴ * M = 0 := by
    dsimp only [M]
    rw [Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
    have t1 : Jᴴ * Aᴴ * (A * J) = 1 := by
      calc
        Jᴴ * Aᴴ * (A * J) = Jᴴ * (Aᴴ * A) * J := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hAA, Matrix.mul_one, hJ]
    have t2 : Jᴴ * Aᴴ * (J * V) = 1 := by
      calc
        Jᴴ * Aᴴ * (J * V) = (Jᴴ * Aᴴ * J) * V := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hAJstar, hVhV]
    have t3 : Vᴴ * Jᴴ * (A * J) = 1 := by
      calc
        Vᴴ * Jᴴ * (A * J) = Vᴴ * (Jᴴ * A * J) := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hAJ, hVhV]
    have t4 : Vᴴ * Jᴴ * (J * V) = 1 := by
      calc
        Vᴴ * Jᴴ * (J * V) = Vᴴ * (Jᴴ * J) * V := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hJ, Matrix.mul_one, hVhV]
    rw [t1, t2, t3, t4]
    abel
  have hM0 : M = 0 := by
    ext h i
    have hdiag : (Mᴴ * M) i i = 0 := by rw [hMM]; rfl
    have hsum : (∑ x : H, Complex.normSq (M x i)) = 0 := by
      have hre := congrArg Complex.re hdiag
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.zero_re] at hre
      have hterm : ∀ x : H, (star (M x i) * M x i).re = Complex.normSq (M x i) := fun x => by
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re]
      simpa [Complex.re_sum, Complex.normSq_apply, hterm] using hre
    have hzero : Complex.normSq (M h i) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => Complex.normSq_nonneg _)).mp hsum h (Finset.mem_univ h)
    exact Complex.normSq_eq_zero.mp hzero
  exact sub_eq_zero.mp hM0

end Qatlib.Foundations.PureStateMath.AncillaSwapBridge
