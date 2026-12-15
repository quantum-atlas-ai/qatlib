/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Linear.Solvers.QlsReadoutSpec.WalkQSVT.PaidWalkCompilationStat

@[expose] public section

/-!
# Compilation of paid quantum walks

This module compiles controlled calls to a reflected walk into oracle calls and controlled
reflections. For an isometry, compilation preserves legality and oracle-call counts, adds one
known gate per call, and preserves the evaluated matrix. Related mathematical background is
given in [LowSu2026].

## Main statements

* `wordMatrix_compileWalk`: Exact matrix semantics of walk compilation.
* `PaidWalkPaidWalkCompilation_answer`: Legality, accounting, and semantic guarantees.

## References

* [Low and Su, 2026][LowSu2026]
-/

set_option backward.isDefEq.respectTransparency false

open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.QlsReadoutSpec.Amplification
open Qatlib.Concepts.QlsReadoutSpec.WalkQSVT
open Qatlib.Concepts.BlockEncoding
open Qatlib.Concepts.BlockEncoding.Encoding
open Qatlib.Concepts.BlockEncoding.Postselection.Encoding

set_option autoImplicit false
noncomputable section
namespace Qatlib.Concepts.QlsReadoutSpec.WalkQSVT
open Matrix Qatlib.Concepts.QlsReadoutSpec.Amplification Qatlib.Concepts.QlsReadoutSpec.WalkQSVT
open Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding
open Qatlib.Concepts.BlockEncoding.Postselection.Encoding
open scoped Classical BigOperators

/-- The controlled matrix acts by `U` on control labels in `T`, by the identity on other labels,
and has no entries between distinct control labels. -/
private theorem controlled_apply {H : Type} [DecidableEq H] {r : ℕ}
    (U : Matrix H H ℂ) (T : Finset (Fin r)) (p t : Space H r) :
    controlled U T p t = if p.2 = t.2 then
      if p.2 ∈ T then U p.1 t.1 else if p.1 = t.1 then 1 else 0 else 0 := rfl

/-- The product of two matrices controlled on the same set is the controlled product of their
data matrices. -/
private theorem controlled_mul {H : Type} [Fintype H] [DecidableEq H] {r : ℕ}
    (A B : Matrix H H ℂ) (T : Finset (Fin r)) :
    controlled A T * controlled B T = controlled (A * B) T := by
  ext p t
  rw [Matrix.mul_apply]
  have hterm : ∀ k : Space H r,
      controlled A T p k * controlled B T k t
        = if p.2 = k.2 ∧ k.2 = t.2 then
            (if p.2 ∈ T then A p.1 k.1 * B k.1 t.1
             else if p.1 = k.1 ∧ k.1 = t.1 then (1 : ℂ) else 0)
          else 0 := by
    intro k
    by_cases h1 : p.2 = k.2
    · by_cases h2 : k.2 = t.2
      · rw [ite_eq_left (And.intro h1 h2)]
        rw [controlled_apply, controlled_apply, ite_eq_left h1, ite_eq_left h2]
        by_cases hT : p.2 ∈ T
        · have hTk : k.2 ∈ T := h1 ▸ hT
          rw [ite_eq_left hT, ite_eq_left hTk, ite_eq_left hT]
        · have hTk : k.2 ∉ T := fun hkT => hT (h1 ▸ hkT)
          rw [ite_eq_right hT, ite_eq_right hTk, ite_eq_right hT]
          by_cases ha : p.1 = k.1 <;> by_cases hb : k.1 = t.1 <;> simp [ha, hb]
      · rw [ite_eq_right (fun h => h2 h.2)]
        rw [controlled_apply, controlled_apply, ite_eq_left h1, ite_eq_right h2, mul_zero]
    · rw [ite_eq_right (fun h => h1 h.1)]
      rw [controlled_apply, controlled_apply, ite_eq_right h1, zero_mul]
  rw [Finset.sum_congr rfl (fun k _ => hterm k)]
  by_cases hk : p.2 = t.2
  · have hR : controlled (A * B) T p t
        = if p.2 ∈ T then (A * B) p.1 t.1 else if p.1 = t.1 then (1 : ℂ) else 0 := by
      rw [controlled_apply, ite_eq_left hk]
    have hc : ∀ k : Space H r, (p.2 = k.2 ∧ k.2 = t.2) ↔ k.2 = p.2 := by
      intro k
      constructor
      · rintro ⟨_, hkt⟩
        exact hkt.trans hk.symm
      · intro hk2
        exact ⟨hk2.symm, hk2.trans hk⟩
    by_cases hT : p.2 ∈ T
    · rw [hR, ite_eq_left hT, Matrix.mul_apply]
      simp only [hc, ite_eq_left hT]
      rw [show (∑ x : Space H r, if x.2 = p.2 then A p.1 x.1 * B x.1 t.1 else 0)
          = (∑ x : H, ∑ y : Fin r, if y = p.2 then A p.1 x * B x t.1 else 0) from
        Fintype.sum_prod_type' (fun x y => if y = p.2 then A p.1 x * B x t.1 else 0)]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [Finset.sum_ite_eq_of_mem' (Finset.univ) p.2 (fun _ => A p.1 x * B x t.1)
        (Finset.mem_univ _)]
    · rw [hR, ite_eq_right hT]
      simp only [hc, ite_eq_right hT]
      by_cases hp : p.1 = t.1
      · rw [ite_eq_left hp]
        have hite : ∀ x : H,
            (if p.1 = x ∧ x = t.1 then (1 : ℂ) else 0) = if x = t.1 then 1 else 0 := by
          intro x
          by_cases hx : x = t.1
          · rw [ite_eq_left hx, ite_eq_left ⟨hp.trans hx.symm, hx⟩]
          · rw [ite_eq_right hx, ite_eq_right (fun h => hx h.2)]
        rw [show (∑ x : Space H r, if x.2 = p.2 then
              (if p.1 = x.1 ∧ x.1 = t.1 then (1 : ℂ) else 0) else 0)
            = (∑ x : H, ∑ y : Fin r, if y = p.2 then
              (if p.1 = x ∧ x = t.1 then (1 : ℂ) else 0) else 0) from
          Fintype.sum_prod_type' (fun x y =>
            if y = p.2 then (if p.1 = x ∧ x = t.1 then (1 : ℂ) else 0) else 0)]
        rw [show (∑ x : H, ∑ y : Fin r, if y = p.2 then
              (if p.1 = x ∧ x = t.1 then (1 : ℂ) else 0) else 0)
            = ∑ x : H, (if p.1 = x ∧ x = t.1 then (1 : ℂ) else 0) by
          refine Finset.sum_congr rfl (fun x _ => ?_)
          rw [Finset.sum_ite_eq_of_mem' (Finset.univ) p.2
            (fun _ => if p.1 = x ∧ x = t.1 then (1 : ℂ) else 0) (Finset.mem_univ _)]]
        rw [show (∑ x : H, (if p.1 = x ∧ x = t.1 then (1 : ℂ) else 0))
            = ∑ x : H, (if x = t.1 then 1 else 0) from
          Finset.sum_congr rfl (fun x _ => hite x)]
        rw [Finset.sum_ite_eq_of_mem' (Finset.univ) t.1 (fun _ => (1 : ℂ))
          (Finset.mem_univ _)]
      · rw [ite_eq_right hp]
        rw [show (∑ x : Space H r, if x.2 = p.2 then
              (if p.1 = x.1 ∧ x.1 = t.1 then (1 : ℂ) else 0) else 0) = 0 by
          rw [Fintype.sum_prod_type' (fun x y =>
            if y = p.2 then (if p.1 = x ∧ x = t.1 then (1 : ℂ) else 0) else 0)]
          refine Finset.sum_eq_zero (fun x _ => ?_)
          rw [Finset.sum_ite_eq_of_mem' (Finset.univ) p.2
            (fun _ => if p.1 = x ∧ x = t.1 then (1 : ℂ) else 0) (Finset.mem_univ _)]
          rw [ite_eq_right (fun h : p.1 = x ∧ x = t.1 => hp (h.1.trans h.2))]]
  · have hR : controlled (A * B) T p t = 0 := by
      rw [controlled_apply, ite_eq_right hk]
    rw [hR]
    refine Finset.sum_eq_zero (fun k _ => ?_)
    rw [ite_eq_right (fun h : p.2 = k.2 ∧ k.2 = t.2 => hk (h.1.trans h.2))]

/-- Controlling the identity matrix gives the identity matrix. -/
private theorem controlled_one {H : Type} [Fintype H] [DecidableEq H] {r : ℕ}
    (T : Finset (Fin r)) :
    controlled (1 : Matrix H H ℂ) T = 1 := by
  ext p t
  simp only [controlled_apply, Matrix.one_apply]
  by_cases hk : p.2 = t.2
  · rw [ite_eq_left hk]
    have hbranch : (if p.2 ∈ T then (if p.1 = t.1 then (1 : ℂ) else 0)
        else (if p.1 = t.1 then 1 else 0)) = if p.1 = t.1 then 1 else 0 := by
      by_cases hT : p.2 ∈ T <;> simp [hT]
    rw [hbranch]
    by_cases hp : p.1 = t.1
    · rw [ite_eq_left hp, ite_eq_left (Prod.ext hp hk)]
    · rw [ite_eq_right hp, ite_eq_right (fun he => hp (congrArg Prod.fst he))]
  · rw [ite_eq_right hk, ite_eq_right (fun he => hk (congrArg Prod.snd he))]

/-- Conjugate transpose commutes with the controlled-matrix construction. -/
private theorem controlled_conjTranspose {H : Type} [Fintype H] [DecidableEq H] {r : ℕ}
    (A : Matrix H H ℂ) (T : Finset (Fin r)) :
    (controlled A T)ᴴ = controlled Aᴴ T := by
  ext p t
  simp only [Matrix.conjTranspose_apply, controlled_apply]
  by_cases hk : p.2 = t.2
  · by_cases hT : p.2 ∈ T
    · have hTt : t.2 ∈ T := hk ▸ hT
      by_cases hp : p.1 = t.1
      · simp [hk, hTt, hp]
      · simp [hk, hTt]
    · have hTt : t.2 ∉ T := fun ht => hT (hk ▸ ht)
      by_cases hp : p.1 = t.1
      · simp [hk, hTt, hp]
      · simp [hk, hTt, hp, eq_comm]
  · simp [hk]
    intro h
    exact (hk h.symm).elim

/-- The controlled matrix of a unitary is unitary. -/
private theorem controlled_mem_unitary {H : Type} [Fintype H] [DecidableEq H] {r : ℕ}
    (A : Matrix H H ℂ) (T : Finset (Fin r))
    (hA : A ∈ Matrix.unitaryGroup H ℂ) :
    controlled A T ∈ Matrix.unitaryGroup (Space H r) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  have hAA : star A * A = 1 := Matrix.mem_unitaryGroup_iff'.1 hA
  rw [Matrix.star_eq_conjTranspose, controlled_conjTranspose, controlled_mul,
    show (Aᴴ * A : Matrix H H ℂ) = star A * A by rw [Matrix.star_eq_conjTranspose],
    hAA, controlled_one]

/-- The reflection `2 • (G * Gᴴ) - 1` squares to the identity when `G` is an isometry. -/
private theorem reflect_mul_self {H I : Type} [Fintype H] [DecidableEq H]
    [Fintype I] [DecidableEq I] (G : Matrix H I ℂ) (hIso : IsIsometry G) :
    (2 • (G * Gᴴ) - 1) * (2 • (G * Gᴴ) - 1) = 1 := by
  have hPP : (G * Gᴴ) * (G * Gᴴ) = G * Gᴴ := by
    calc (G * Gᴴ) * (G * Gᴴ) = G * (Gᴴ * G) * Gᴴ := by simp only [Matrix.mul_assoc]
      _ = G * Gᴴ := by rw [hIso, Matrix.mul_one]
  have h2c : (2 • (G * Gᴴ) : Matrix H H ℂ) = ((2 : ℂ) • (G * Gᴴ)) :=
    (Nat.cast_smul_eq_nsmul (R := ℂ) 2 (G * Gᴴ)).symm
  rw [show (2 • (G * Gᴴ) - 1) * (2 • (G * Gᴴ) - 1)
      = (((2 : ℂ) • (G * Gᴴ)) - 1) * (((2 : ℂ) • (G * Gᴴ)) - 1) by rw [h2c]]
  have hstep : (((2 : ℂ) • (G * Gᴴ)) - 1) * (((2 : ℂ) • (G * Gᴴ)) - 1)
      = (4 : ℂ) • (G * Gᴴ) - (2 : ℂ) • (G * Gᴴ) - (((2 : ℂ) • (G * Gᴴ)) - 1) := by
    rw [sub_mul, mul_sub, mul_sub]
    rw [smul_mul_smul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one]
    rw [hPP, show ((2 : ℂ) * 2) = 4 from by norm_num]
  have h2smul : (4 : ℂ) • (G * Gᴴ) = (2 : ℂ) • (G * Gᴴ) + (2 : ℂ) • (G * Gᴴ) := by
    rw [show (4 : ℂ) = 2 + 2 from by norm_num, add_smul]
  rw [hstep, h2smul, add_sub_cancel_left, sub_sub_cancel]

/-- The matrix `2 • (G * Gᴴ) - 1` equals its conjugate transpose. -/
private theorem reflect_selfAdjoint {H I : Type} [Fintype H] [DecidableEq H]
    [Fintype I] [DecidableEq I] (G : Matrix H I ℂ) :
    (2 • (G * Gᴴ) - 1 : Matrix H H ℂ)ᴴ = 2 • (G * Gᴴ) - 1 := by
  have hP : (G * Gᴴ : Matrix H H ℂ)ᴴ = G * Gᴴ := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_nsmul, Matrix.conjTranspose_one, hP]

/-- The reflection `2 • (G * Gᴴ) - 1` is unitary when `G` is an isometry. -/
private theorem reflect_mem_unitary {H I : Type} [Fintype H] [DecidableEq H]
    [Fintype I] [DecidableEq I] (G : Matrix H I ℂ) (hIso : IsIsometry G) :
    (2 • (G * Gᴴ) - 1 : Matrix H H ℂ) ∈ Matrix.unitaryGroup H ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose,
    reflect_selfAdjoint, reflect_mul_self G hIso]

/-- The matrix semantics of a word step, interpreting oracle calls as controlled oracle matrices
or their adjoints. -/
private def stepMatrix {H : Type} [Fintype H] [DecidableEq H] {r : ℕ}
    (oracles : ℕ → Matrix H H ℂ) (s : Qatlib.Concepts.QlsReadoutSpec.Amplification.Step H r) : Matrix (Space H r) (Space H r) ℂ :=
  match s with
  | .known U => U
  | .call i T adj => controlled (if adj then (oracles i)ᴴ else oracles i) T

/-- The expansion of a walk step into a known gate or an oracle call paired with the controlled
range reflection in the appropriate order. -/
private def expand {H I : Type} [Fintype H] [DecidableEq H] [Fintype I] {r : ℕ}
    (G : Matrix H I ℂ) : Qatlib.Concepts.QlsReadoutSpec.Amplification.Step H r → Word H r
  | .known V => [.known V]
  | .call j T adj =>
    let R := controlled (2 • (G * Gᴴ) - 1) T
    if adj then [.known R, .call j T true] else [.call j T false, .known R]

/-- Walk compilation is the concatenation of the individual step expansions. -/
private theorem compileWalk_eq {H I : Type} [Fintype H] [DecidableEq H] [Fintype I] {r : ℕ}
    (G : Matrix H I ℂ) (C : Word H r) :
    compileWalk G C = C.flatMap (expand G) := rfl

/-- The matrix of a word beginning with a step is the remaining word matrix multiplied by the
initial step matrix. -/
private theorem wordMatrix_cons {H : Type} [Fintype H] [DecidableEq H] {r : ℕ}
    (oracles : ℕ → Matrix H H ℂ) (s : Qatlib.Concepts.QlsReadoutSpec.Amplification.Step H r) (C : Word H r) :
    wordMatrix oracles (s :: C) = wordMatrix oracles C * stepMatrix oracles s := by
  unfold wordMatrix stepMatrix
  simp only [List.map_cons, List.reverse_cons, List.prod_append, List.prod_cons,
    List.prod_nil, mul_one]
  rfl

/-- The empty word has identity matrix semantics. -/
private theorem wordMatrix_nil {H : Type} [Fintype H] [DecidableEq H] {r : ℕ}
    (oracles : ℕ → Matrix H H ℂ) :
    wordMatrix oracles ([] : Word H r) = 1 := rfl

/-- The matrix of concatenated words is the second word matrix multiplied by the first. -/
private theorem wordMatrix_append {H : Type} [Fintype H] [DecidableEq H] {r : ℕ}
    (oracles : ℕ → Matrix H H ℂ) (C₁ C₂ : Word H r) :
    wordMatrix oracles (C₁ ++ C₂) = wordMatrix oracles C₂ * wordMatrix oracles C₁ := by
  induction C₁ with
  | nil => simp [wordMatrix_nil]
  | cons s C₁ ih =>
    rw [List.cons_append, wordMatrix_cons, wordMatrix_cons, ih, mul_assoc]

/-- The expanded step evaluated with oracle `U` has the same matrix as the original step
evaluated with the reflected walk. -/
private theorem expand_wordMatrix {H I : Type} [Fintype H] [DecidableEq H] [Fintype I] {r : ℕ}
    (G : Matrix H I ℂ) (s : Qatlib.Concepts.QlsReadoutSpec.Amplification.Step H r) (U : Matrix H H ℂ) :
    wordMatrix (fun _ => U) (expand G s) = stepMatrix (fun _ => walk G U) s := by
  cases s with
  | known V =>
    show wordMatrix (fun _ => U) ([.known V] : Word H r) = V
    rw [wordMatrix_cons, wordMatrix_nil, one_mul]
    show stepMatrix (fun _ => U) (.known V) = V
    rfl
  | call j T adj =>
    let R := controlled (2 • (G * Gᴴ) - 1) T
    cases adj with
    | false =>
      show wordMatrix (fun _ => U) ([.call j T false, .known R] : Word H r)
        = controlled (walk G U) T
      rw [wordMatrix_cons, wordMatrix_cons, wordMatrix_nil, one_mul]
      show stepMatrix (fun _ => U) (.known R) * stepMatrix (fun _ => U) (.call j T false)
        = controlled (walk G U) T
      show R * controlled U T = controlled (walk G U) T
      rw [show walk G U = (2 • (G * Gᴴ) - 1) * U from rfl, controlled_mul]
    | true =>
      show wordMatrix (fun _ => U) ([.known R, .call j T true] : Word H r)
        = controlled (walk G U)ᴴ T
      rw [wordMatrix_cons, wordMatrix_cons, wordMatrix_nil, one_mul]
      show stepMatrix (fun _ => U) (.call j T true) * stepMatrix (fun _ => U) (.known R)
        = controlled (walk G U)ᴴ T
      show controlled Uᴴ T * R = controlled (walk G U)ᴴ T
      rw [show walk G U = (2 • (G * Gᴴ) - 1) * U from rfl,
        Matrix.conjTranspose_mul, reflect_selfAdjoint, controlled_mul]

/-- Compiling walk calls and evaluating with `U` gives the same matrix as evaluating the
original word with `walk G U`. -/
private theorem wordMatrix_compileWalk {H I : Type} [Fintype H] [DecidableEq H]
    [Fintype I] [DecidableEq I] (G : Matrix H I ℂ) {r : ℕ} (C : Word H r)
    (U : Matrix H H ℂ) :
    wordMatrix (fun _ => U) (compileWalk G C) = wordMatrix (fun _ => walk G U) C := by
  induction C with
  | nil =>
    rw [compileWalk_eq, List.flatMap_nil, wordMatrix_nil, wordMatrix_nil]
  | cons s C ih =>
    have ih' : wordMatrix (fun _ => U) (C.flatMap (expand G))
        = wordMatrix (fun _ => walk G U) C := by
      rw [← compileWalk_eq]
      exact ih
    rw [compileWalk_eq, List.flatMap_cons, wordMatrix_append, ih',
      wordMatrix_cons, expand_wordMatrix G s U]

/-- The call count of a word with an initial step is the remaining call count plus one exactly
when that step calls the selected slot. -/
private theorem calls_cons {H : Type} {r : ℕ} (s : Qatlib.Concepts.QlsReadoutSpec.Amplification.Step H r) (C : Word H r)
    (slot : ℕ) :
    calls (s :: C) slot = (match s with
        | .call i _ _ => if i = slot then 1 else 0
        | _ => 0) + calls C slot := by
  unfold calls
  rw [List.countP_cons]
  cases s with
  | known V => simp
  | call i T adj =>
    simp only
    by_cases h : i = slot
    · simp [h]
      exact Nat.add_comm _ _
    · simp [h]

/-- The known-gate count of a word with an initial step is the remaining gate count plus one
exactly when that step is a known gate. -/
private theorem gateCount_cons {H : Type} {r : ℕ} (s : Qatlib.Concepts.QlsReadoutSpec.Amplification.Step H r) (C : Word H r) :
    gateCount (s :: C) = (match s with | .known _ => 1 | _ => 0) + gateCount C := by
  unfold gateCount
  rw [List.countP_cons]
  cases s <;> simp [Nat.add_comm]

/-- Expanding a step retains exactly its original call to each oracle slot. -/
private theorem calls_expand {H I : Type} [Fintype H] [DecidableEq H] [Fintype I] {r : ℕ}
    (G : Matrix H I ℂ) (s : Qatlib.Concepts.QlsReadoutSpec.Amplification.Step H r) (slot : ℕ) :
    calls (expand G s) slot = match s with
      | .call i _ _ => if i = slot then 1 else 0
      | _ => 0 := by
  cases s with
  | known V =>
    show calls ([.known V] : Word H r) slot = 0
    rw [calls_cons]
    simp [calls]
  | call j T adj =>
    let R := controlled (2 • (G * Gᴴ) - 1) T
    cases adj with
    | true =>
      show calls ([.known R, .call j T true] : Word H r) slot = if j = slot then 1 else 0
      rw [calls_cons, calls_cons]
      simp [calls]
    | false =>
      show calls ([.call j T false, .known R] : Word H r) slot = if j = slot then 1 else 0
      rw [calls_cons, calls_cons]
      simp [calls]

/-- Every expanded step contains exactly one known gate. -/
private theorem gateCount_expand {H I : Type} [Fintype H] [DecidableEq H] [Fintype I] {r : ℕ}
    (G : Matrix H I ℂ) (s : Qatlib.Concepts.QlsReadoutSpec.Amplification.Step H r) :
    gateCount (expand G s) = 1 := by
  cases s with
  | known V =>
    show gateCount ([.known V] : Word H r) = 1
    rw [gateCount_cons]
    simp [gateCount]
  | call j T adj =>
    let R := controlled (2 • (G * Gᴴ) - 1) T
    cases adj with
    | true =>
      show gateCount ([.known R, .call j T true] : Word H r) = 1
      rw [gateCount_cons, gateCount_cons]
      simp [gateCount]
    | false =>
      show gateCount ([.call j T false, .known R] : Word H r) = 1
      rw [gateCount_cons, gateCount_cons]
      simp [gateCount]

/-- Concatenating all step expansions preserves the call count for each oracle slot. -/
private theorem calls_flatMap {H I : Type} [Fintype H] [DecidableEq H] [Fintype I] {r : ℕ}
    (G : Matrix H I ℂ) (C : Word H r) (slot : ℕ) :
    calls (C.flatMap (expand G)) slot = calls C slot := by
  induction C with
  | nil => rfl
  | cons s C ih =>
    rw [List.flatMap_cons]
    have h1 : calls (expand G s ++ C.flatMap (expand G)) slot
        = calls (expand G s) slot + calls (C.flatMap (expand G)) slot := by
      unfold calls
      rw [List.countP_append]
    rw [h1, calls_expand, calls_cons, ih]

/-- Concatenating all step expansions gives a known-gate count equal to the original word
length. -/
private theorem gateCount_flatMap {H I : Type} [Fintype H] [DecidableEq H] [Fintype I] {r : ℕ}
    (G : Matrix H I ℂ) (C : Word H r) :
    gateCount (C.flatMap (expand G)) = C.length := by
  induction C with
  | nil => rfl
  | cons s C ih =>
    rw [List.flatMap_cons, List.length_cons]
    have h1 : gateCount (expand G s ++ C.flatMap (expand G))
        = gateCount (expand G s) + gateCount (C.flatMap (expand G)) := by
      unfold gateCount
      rw [List.countP_append]
    rw [h1, gateCount_expand, ih, Nat.add_comm]

/-- For a legal one-oracle word, the word length is the known-gate count plus the number of
calls to slot zero. -/
private theorem length_eq_gateCount_add_calls {H : Type} [Fintype H] [DecidableEq H] {r : ℕ}
    (C : Word H r) (hC : legal 1 C) :
    C.length = gateCount C + calls C 0 := by
  induction C with
  | nil => rfl
  | cons s C ih =>
    have hC' : legal 1 C := fun t ht => hC t (List.mem_cons_of_mem _ ht)
    rw [List.length_cons, gateCount_cons, calls_cons, ih hC']
    cases s with
    | known V =>
      simp only
      abel
    | call i T adj =>
      have hi : i < 1 := hC (.call i T adj) List.mem_cons_self
      have hi0 : i = 0 := by omega
      simp [hi0]
      abel

/-- Every step in the expansion of a legal one-oracle step is legal when `G` is an isometry. -/
private theorem legal_expand {H I : Type} [Fintype H] [DecidableEq H] [Fintype I]
    [DecidableEq I] {r : ℕ}
    (G : Matrix H I ℂ) (hIso : IsIsometry G) (s : Qatlib.Concepts.QlsReadoutSpec.Amplification.Step H r)
    (hs : match s with
        | .known U => U ∈ Matrix.unitaryGroup _ ℂ
        | .call i _ _ => i < 1) :
    ∀ t ∈ expand G s, match t with
      | .known U => U ∈ Matrix.unitaryGroup _ ℂ
      | .call i _ _ => i < 1 := by
  cases s with
  | known V =>
    show ∀ t ∈ ([.known V] : Word H r), _
    intro t ht
    have ht' : t = .known V := by simpa using! ht
    subst ht'
    exact hs
  | call j T adj =>
    have hR : (controlled (2 • (G * Gᴴ) - 1) T) ∈ Matrix.unitaryGroup (Space H r) ℂ :=
      controlled_mem_unitary _ T (reflect_mem_unitary G hIso)
    cases adj with
    | true =>
      show ∀ t ∈ ([.known (controlled (2 • (G * Gᴴ) - 1) T), .call j T true] : Word H r), _
      intro t ht
      have ht' : t = .known (controlled (2 • (G * Gᴴ) - 1) T)
          ∨ t = .call j T true := by simpa using! ht
      rcases ht' with rfl | rfl
      · exact hR
      · exact hs
    | false =>
      show ∀ t ∈ ([.call j T false, .known (controlled (2 • (G * Gᴴ) - 1) T)] : Word H r), _
      intro t ht
      have ht' : t = .call j T false
          ∨ t = .known (controlled (2 • (G * Gᴴ) - 1) T) := by simpa using! ht
      rcases ht' with rfl | rfl
      · exact hs
      · exact hR

/-- Concatenating the expansions of a legal one-oracle word preserves legality when `G` is an
isometry. -/
private theorem legal_flatMap {H I : Type} [Fintype H] [DecidableEq H] [Fintype I]
    [DecidableEq I] {r : ℕ}
    (G : Matrix H I ℂ) (hIso : IsIsometry G) (C : Word H r) (hC : legal 1 C) :
    legal 1 (C.flatMap (expand G)) := by
  intro t ht
  rw [List.mem_flatMap] at ht
  obtain ⟨s, hsC, hst⟩ := ht
  exact legal_expand G hIso s (hC s hsC) t hst

/-- Walk compilation preserves legality and oracle-call counts, adds one known gate per call,
and realizes the original word's walk-matrix semantics. -/
theorem PaidWalkPaidWalkCompilation_answer : PaidWalkPaidWalkCompilation := by
  intro H I _ _ _ _ G r C hIso hLegal
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [compileWalk_eq]
    exact legal_flatMap G hIso C hLegal
  · rw [compileWalk_eq]
    exact calls_flatMap G C 0
  · rw [compileWalk_eq, gateCount_flatMap]
    exact length_eq_gateCount_add_calls C hLegal
  · intro U _hU
    exact wordMatrix_compileWalk G C U

end Qatlib.Concepts.QlsReadoutSpec.WalkQSVT
