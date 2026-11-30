/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.LinearAlgebra.Pi

@[expose] public section

/-!
# Two-query reflection on the indexed input blocks of a span program

For Lemma 3.1 of [ItoJeffery2015], make the orthogonal input-block index
explicit as an address register. One addition query loads the input symbol,
a fixed address- and symbol-controlled reflection acts on the fibre, and
the inverse query restores the symbol register to zero. The result is an
operator identity on arbitrary clean amplitudes. The constant-sign true
and false blocks can be acted on separately without queries.

[Fixed preprint](https://arxiv.org/abs/1507.00432v1)
-/

set_option autoImplicit false

namespace Qatlib.Papers.ApproxSpan15.MainResults.ReflectionCircuit

variable {I L E : Type*} [AddGroup L] [DecidableEq L]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Load, controlled reflection, and inverse load, in the order of execution. -/
inductive Instruction
  | load | reflect | unload

/-- The compute–reflect–uncompute circuit. -/
def reflectionWord : List Instruction := [.load, .reflect, .unload]

/-- Count the input-dependent addition and inverse-addition gates. -/
def queryCount (word : List Instruction) : ℕ :=
  (word.filter fun gate => match gate with
    | .reflect => false
    | _ => true).length

/-- Place all input-block amplitudes in the sector where the symbol register is zero. -/
def clean (v : I → E) : I → L → E :=
  fun i l => if l = 0 then v i else 0

/-- The linear action of an addressed query, fixed controlled reflection, or inverse query. -/
noncomputable def action (x : I → L) (S : I → L → Submodule ℂ E)
    [∀ i l, (S i l).HasOrthogonalProjection] :
    Instruction → (I → L → E) →ₗ[ℂ] (I → L → E)
  | .load => LinearMap.pi fun i => LinearMap.pi fun l => LinearMap.proj (l - x i) ∘ₗ LinearMap.proj i
  | .reflect => LinearMap.pi fun i => LinearMap.pi fun l =>
      (S i l).reflection.toLinearEquiv.toLinearMap ∘ₗ LinearMap.proj l ∘ₗ LinearMap.proj i
  | .unload => LinearMap.pi fun i => LinearMap.pi fun l => LinearMap.proj (l + x i) ∘ₗ LinearMap.proj i

/-- Evaluate a list of circuit instructions from left to right. -/
noncomputable def run (x : I → L) (S : I → L → Submodule ℂ E)
    [∀ i l, (S i l).HasOrthogonalProjection] :
    List Instruction → (I → L → E) →ₗ[ℂ] (I → L → E)
  | [] => LinearMap.id
  | g :: gs => run x S gs ∘ₗ action x S g

/-- Lemma 3.1 on the addressed blocks: apply the selected reflections and clean the scratch. -/
theorem run_reflection_word (x : I → L) (S : I → L → Submodule ℂ E)
    [∀ i l, (S i l).HasOrthogonalProjection] (v : I → E) :
    run x S reflectionWord (clean v) =
      clean (fun i => 2 • (S i (x i)).starProjection (v i) - v i) := by
  funext i l
  change (S i (l + x i)).reflection (if l + x i - x i = 0 then v i else 0) =
    if l = 0 then 2 • (S i (x i)).starProjection (v i) - v i else 0
  by_cases hl : l = 0
  · simp [hl, Submodule.reflection_apply]
  · simp [hl]

/-- The addressed reflection circuit uses exactly one load and one inverse load. -/
theorem reflection_word_queries : queryCount reflectionWord = 2 := rfl

end Qatlib.Papers.ApproxSpan15.MainResults.ReflectionCircuit
