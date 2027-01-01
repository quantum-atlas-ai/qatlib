/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Sparse.Literals
public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Sparse.Mixture

@[expose] public section

/-!
# The exact paired Poisson law for independently signed literals

Both Hamiltonians use the same signed common clauses. Once that list is
drawn each of the two private lists is drawn independently. Compression
preserves the full joint law of their energy functions.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Sparse

open scoped BigOperators ENNReal

variable {V : Type} [Fintype V]

/-- Conditional probability of a test in the literal convention of
reference 31, with prescribed clause counts. -/
def literalSlice (k : ℕ) (B : Test V) (r s u : ℕ) :=
  𝔼 z : Fin r → Literal V k, 𝔼 x : Fin s → Literal V k, 𝔼 y : Fin u → Literal V k,
    flag (B (literalEnergy z + literalEnergy x) (literalEnergy z + literalEnergy y))

/-- Independent sign compression in the three lists preserves the
actual joint energies, including the common signed part. -/
theorem literal_slice (k : ℕ) (B : Test V) (r s u : ℕ) :
    literalSlice k B r s u = slice k B r s u := by
  let f (g h i : (V → Bool) → ℝ) := flag (B (g+h) (g+i))
  have hy (g h : (V → Bool) → ℝ) :
      (𝔼 y : Fin u → Literal V k, f g h (literalEnergy y)) =
      𝔼 y : Fin u → Signed V k, f g h (evaluate y) := literal_average (f g h)
  let w (g h : (V → Bool) → ℝ) := 𝔼 y : Fin u → Signed V k, f g h (evaluate y)
  have hx (g : (V → Bool) → ℝ) :
      (𝔼 x : Fin s → Literal V k, w g (literalEnergy x)) =
      𝔼 x : Fin s → Signed V k, w g (evaluate x) := literal_average (w g)
  change (𝔼 z : Fin r → Literal V k, 𝔼 x : Fin s → Literal V k, 𝔼 y : Fin u → Literal V k,
    f (literalEnergy z) (literalEnergy x) (literalEnergy y)) = _
  simp_rw [hy]
  change (𝔼 z : Fin r → Literal V k, 𝔼 x : Fin s → Literal V k,
    w (literalEnergy z) (literalEnergy x)) = _
  simp_rw [hx]
  exact literal_average (E := Fin r) (k := k)
    (fun g => 𝔼 x : Fin s → Signed V k, w g (evaluate x))

/-- Literal-signed model with three independent Poisson counts. -/
def literalLaw (k : ℕ) (B : Test V) (r s : ℕ) : ℝ≥0∞ :=
  ∑' i, ∑' j, ∑' l,
    ENNReal.ofReal (poisson r i * poisson s j * poisson s l * literalSlice k B i j l)

/-- Full Poisson mixture in the two sign conventions. -/
theorem literal_law (k : ℕ) (B : Test V) (r s : ℕ) :
    literalLaw k B r s = mixture k B r s := by
  simp only [literalLaw,mixture,literal_slice]

/-- Monotonicity under implication of the paired energy tests. -/
theorem mixture_mono (k : ℕ) {B C : Test V} (h : ∀ f g, B f g → C f g) (r s : ℕ) :
    mixture k B r s ≤ mixture k C r s := by
  refine ENNReal.tsum_le_tsum fun i => ENNReal.tsum_le_tsum fun j =>
    ENNReal.tsum_le_tsum fun l => ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left ?_ (mul_nonneg (mul_nonneg (poisson_nonneg _ _)
        (poisson_nonneg _ _)) (poisson_nonneg _ _)))
  refine Finset.expect_le_expect fun z _ => Finset.expect_le_expect fun x _ =>
    Finset.expect_le_expect fun y _ => ?_
  let f := evaluate z + evaluate x
  let g := evaluate z + evaluate y
  change flag (B f g) ≤ flag (C f g)
  by_cases hb : B f g
  · rw [flag_one hb,flag_one (h f g hb)]
  · rw [flag_zero hb]
    exact flag_nonneg _

end Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Sparse
