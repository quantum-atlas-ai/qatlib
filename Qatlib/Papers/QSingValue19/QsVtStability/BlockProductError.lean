/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Linear.Access.BlockEncoding.EncodingCore.SharpProduct

@[expose] public section

/-!
# Scale and product error in two block-encoding bounds

These examples concern the normalization convention of Definition 43, p. 41, in
[GilyenSuLowWiebe2019], arXiv:1806.01838v1.

* Lemma 49 (pp. 44–45) displays the reciprocal of the scale corresponding to the
  matrix element in its proof. A one-sparse identity already violates the necessary
  norm bound at the displayed scale.
* Lemma 53 (p. 47) uses `‖B‖ ≤ β`, while Definition 43 permits `‖B‖ ≤ β + ε`.
  With one data qubit and independent ancillas as in footnote 25, even unitary targets
  can require the mixed error term. See `product_error_of_norm_le` and
  `product_error_sharp` in `Qatlib.Concepts.BlockEncoding.EncodingCore`.

## References

* [Gilyén et al., 2019][GilyenSuLowWiebe2019]
-/

open Qatlib.Concepts.BlockEncoding
open Qatlib.Concepts.BlockEncoding.EncodingCore
open scoped Matrix.Norms.L2Operator

namespace Qatlib.Papers.QSingValue19

/-- For the one-qubit identity, each row and column has one unit entry. Taking
`q = 1` gives `nᵣ = n_c = 1` in Lemma 49. No choice of ancillary space, isometries
or unitary gives error 1/8 at the displayed scale `√(1/2)`. This is a necessary
scale obstruction independent of how the sparse-access oracles are implemented. -/
theorem lemma49_scale_obstruction {H : Type*} [Fintype H] [DecidableEq H]
    (U : Matrix H H ℂ) (L R : Matrix H (Fin 2) ℂ) :
    ¬ BlockEncoding (1 : Matrix (Fin 2) (Fin 2) ℂ) U L R (Real.sqrt (1 / 2)) (1 / 8) := by
  intro h
  have hn := target_norm_le h
  rw [norm_one] at hn
  have hs : Real.sqrt (1 / 2) < 7 / 8 := by
    rw [Real.sqrt_lt' (by norm_num : (0 : ℝ) < 7 / 8)]
    norm_num
  linarith

/-- With identity targets and identity encoders on one qubit each, both inputs
meet the error budget 1/2. The independent product has error 3/4, exceeding the
budget 1/2 given by the formula in Lemma 53 of arXiv:1806.01838v1. -/
theorem lemma53_counterexample :
    let I₂ := (1 : Matrix (Fin 2) (Fin 2) ℂ)
    let U := (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    let j := (0 : Fin 2)
    BlockEncoding I₂ U (encodingFiber j) (encodingFiber j) (1 / 2) (1 / 2) ∧
    ¬ BlockEncoding (I₂ * I₂) (independentLiftLeft U * independentLiftRight U)
      (jointEncodingFiber j j) (jointEncodingFiber j j) (1 / 2 * (1 / 2)) (1 / 2) := by
  intro I₂ U j
  have h := product_error_sharp (I := Fin 2) j j (α := 1 / 2) (β := 1 / 2)
    (δ := 1 / 2) (ε := 1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have half : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
  dsimp only at h
  rw [half, one_smul] at h
  exact ⟨h.1, fun hp => (by norm_num : ¬ ((1 / 2 : ℝ) * (1 / 2) + 1 / 2 * (1 / 2) +
    1 / 2 * (1 / 2) ≤ 1 / 2)) ((h.2.2 (1 / 2)).mp hp)⟩

end Qatlib.Papers.QSingValue19
