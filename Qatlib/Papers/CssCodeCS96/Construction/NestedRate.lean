/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Coding.Codes.ErrorCorrection.CssBuild.Classical
public import Qatlib.Papers.CssCodeCS96.Construction.SourceSpan

@[expose] public section

/-!
# Physical and logical qubits of nested CSS codes

[Calderbank and Shor](https://arxiv.org/abs/quant-ph/9512032v2),
Sections III and V, give the rate of a CSS code constructed from
nested binary codes. The smaller code is represented as an actual row
space. Its rank and the larger code's parity-check rank determine the
physical register, the logical space, and the rate of the resulting
CSS data.
-/

set_option autoImplicit false

namespace Qatlib.Papers.CssCodeCS96.Construction

open Qatlib.Concepts.ErrorCorrection.CssBuild
open Qatlib.Concepts.CodingDecoding.CssTesters
open Qatlib.Concepts.CodingDecoding.CssTesters.CssCode
open Qatlib.Papers.CssCodeCS96.Construction (mem_cssCodespace_iff)
open Qatlib.Papers.CssCodeCS96.Correction
open scoped Matrix

variable {n : ℕ} {κ : Type*} [Fintype κ]

/-- A generating matrix using one row for each word of the smaller source code. -/
def nestedRows (C : Submodule (ZMod 2) (Fin n → ZMod 2)) : Matrix C (Fin n) (ZMod 2) :=
  fun x i => x.val i

/-- The transposed generator maps coefficient vectors onto the smaller code. -/
theorem nested_rows_range (C : Submodule (ZMod 2) (Fin n → ZMod 2)) [Fintype C] :
    LinearMap.range (nestedRows C)ᵀ.mulVecLin = C := by
  classical
  ext v
  constructor
  · rintro ⟨x, rfl⟩
    change (nestedRows C)ᵀ *ᵥ x ∈ C
    rw [Matrix.mulVec_eq_sum]
    refine C.sum_mem fun j _ => ?_
    rw [Matrix.transpose_transpose, op_smul_eq_smul]
    exact C.smul_mem (x j) j.property
  · intro hv
    let c : C := ⟨v, hv⟩
    refine ⟨Pi.single c 1, ?_⟩
    change (nestedRows C)ᵀ *ᵥ Pi.single c 1 = v
    rw [Matrix.mulVec_single_one]
    rfl

omit [Fintype κ] in
/-- The parity checks of the larger code and the generators of the smaller code
are compatible precisely in the needed direction of the nesting condition. -/
theorem nested_checks_compatible (C₁ : ClCode (Fin n) κ)
    (C₂ : Submodule (ZMod 2) (Fin n → ZMod 2)) (h : C₂ ≤ codeWords C₁) :
    C₁.h * (nestedRows C₂)ᵀ = 0 := by
  ext i j
  have hrow := congrFun ((mem_words C₁ j.val).1 (h j.property)) i
  simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, nestedRows] using hrow

/-- The CSS register and stabilizer checks of the paper's nested presentation. -/
def nestedCss (C₁ : ClCode (Fin n) κ) (C₂ : Submodule (ZMod 2) (Fin n → ZMod 2))
    (h : C₂ ≤ codeWords C₁) : CssData (Fin n) C₂ κ where
  hX := nestedRows C₂
  hZ := C₁.h
  hcompat := by
    have hc := congrArg Matrix.transpose (nested_checks_compatible C₁ C₂ h)
    simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_zero] using hc

omit [Fintype κ] in
/-- The normalized source character vector for a label in the smaller code's dual
is fixed by every stabilizer of the same nested CSS construction. -/
theorem nested_character_mem (C₁ : ClCode (Fin n) κ)
    (C₂ : Submodule (ZMod 2) (Fin n → ZMod 2)) (h : C₂ ≤ codeWords C₁)
    (w : Fin n → ZMod 2) (hw : w ∈ classicalDual C₂) :
    charState (codeWords C₁) w ∈ cssCodespace (nestedCss C₁ C₂ h) := by
  classical
  rw [mem_cssCodespace_iff]
  refine ⟨fun j => ?_, fun i => ?_⟩
  · funext x
    rw [cssPauliX_mulVec_apply]
    change charState (codeWords C₁) w (x + j.val) = _
    have hj := h j.property
    have hwj := mem_classicalDual.mp hw j.val j.property
    by_cases hx : x ∈ codeWords C₁
    · simp only [charState, ite_eq_left hx, ite_eq_left ((codeWords C₁).add_mem hx hj)]
      rw [bitDot_add_left, hwj, add_zero]
    · have hshift : x + j.val ∉ codeWords C₁ := by
        intro hc
        apply hx
        have hs := (codeWords C₁).add_mem hc hj
        rwa [add_assoc, binary_add_self, add_zero] at hs
      rw [charState_eq_zero_of_notMem hshift, charState_eq_zero_of_notMem hx]
  · funext x
    rw [cssPauliZ_mulVec_apply]
    change phaseOfBit (bitDot (C₁.h i) x) * charState (codeWords C₁) w x = _
    by_cases hx : x ∈ codeWords C₁
    · have hc := congrFun ((mem_words C₁ x).1 hx) i
      change bitDot (C₁.h i) x = 0 at hc
      simp [hc, phaseOfBit_zero]
    · simp [charState_eq_zero_of_notMem hx]

/-- The physical and logical counts of Section III and the resulting codespace dimension. -/
theorem nested_code_qubits (C₁ : ClCode (Fin n) κ)
    (C₂ : Submodule (ZMod 2) (Fin n → ZMod 2)) [Fintype C₂]
    (h : C₂ ≤ codeWords C₁) :
    let D := nestedCss C₁ C₂ h
    D.numQubits = n ∧ D.encodedQubits = codeDim C₁ - Module.finrank (ZMod 2) C₂ ∧
      Module.finrank ℂ (cssCodespace D) = 2 ^ (codeDim C₁ - Module.finrank (ZMod 2) C₂) := by
  intro D
  have hr₂ : Matrix.rank (nestedRows C₂) = Module.finrank (ZMod 2) C₂ := by
    rw [← Matrix.rank_transpose]
    change Module.finrank (ZMod 2) (LinearMap.range (nestedRows C₂)ᵀ.mulVecLin) = _
    rw [nested_rows_range]
  have hr₁ := dim_add_rank C₁
  rw [Fintype.card_fin] at hr₁
  have hcount : D.encodedQubits = codeDim C₁ - Module.finrank (ZMod 2) C₂ := by
    change Fintype.card (Fin n) - Matrix.rank (nestedRows C₂) - Matrix.rank C₁.h = _
    rw [Fintype.card_fin, hr₂]
    omega
  refine ⟨Fintype.card_fin n, hcount, ?_⟩
  rw [cssCodespace_finrank, hcount]

/-- The source rate of a nested code is its logical count divided by its physical count. -/
theorem nested_code_rate (C₁ : ClCode (Fin n) κ)
    (C₂ : Submodule (ZMod 2) (Fin n → ZMod 2)) [Fintype C₂] (h : C₂ ≤ codeWords C₁) :
    let D := nestedCss C₁ C₂ h
    D.rate =
      ((codeDim C₁ - Module.finrank (ZMod 2) C₂ : ℕ) : ℚ) / n := by
  intro D
  obtain ⟨hp, hl, _⟩ := nested_code_qubits C₁ C₂ h
  change (D.encodedQubits : ℚ) / D.numQubits = _
  rw [hp, hl]

/-- In the weakly self-dual construction of Section V, the parity-code rate, its
redundancy, and the resulting quantum rate use the same physical block length. -/
theorem weak_self_dual_rate (C₁ : ClCode (Fin n) κ)
    (C₂ : Submodule (ZMod 2) (Fin n → ZMod 2)) [Fintype C₂] (h : C₂ ≤ codeWords C₁)
    (k : ℕ) (h₁ : codeDim C₁ + k = n) (h₂ : Module.finrank (ZMod 2) C₂ = k) :
    let D := nestedCss C₁ C₂ h
    (codeDim C₁ : ℚ) / n = ((n - k : ℕ) : ℚ) / n ∧
      ((n - codeDim C₁ : ℕ) : ℚ) / n = (k : ℚ) / n ∧
      D.encodedQubits = n - 2*k ∧ D.rate = ((n - 2*k : ℕ) : ℚ) / n := by
  intro D
  obtain ⟨_, hl, _⟩ := nested_code_qubits C₁ C₂ h
  have hc : codeDim C₁ = n - k := by omega
  have hr : n - codeDim C₁ = k := by omega
  have hq : D.encodedQubits = n - 2*k := by
    change D.encodedQubits = codeDim C₁ - Module.finrank (ZMod 2) C₂ at hl
    rw [hl, h₂, hc, Nat.sub_sub, two_mul]
  refine ⟨by rw [hc], by rw [hr], hq, ?_⟩
  change (D.encodedQubits : ℚ) / Fintype.card (Fin n) = _
  rw [hq, Fintype.card_fin]

end Qatlib.Papers.CssCodeCS96.Construction
