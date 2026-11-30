/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.QuantumGibbs.FormAlgebra.FormHelpers.BlockFormPerturbation

@[expose] public section


/-!
# Block Form Perturbation Bounds Regression

Examples restate the full hypotheses of the block-diagonal form perturbation theorem and apply it: under the stated budget the quotient of two quadratic forms is at most L minus half the margin, the all-ones two-dimensional error has quadratic form four, and the entrywise bound keeps the dimension factor.
-/
set_option autoImplicit false
set_option warningAsError true
namespace QatlibTests.DouBlockPerturbationRegression
open Qatlib.Concepts.QuantumGibbs.FormAlgebra.BlockFormPerturbation
open scoped BigOperators

/-- The full usage hypotheses written out independently; no physical-leakage bound or coercivity certificate is handed to the caller for free. -/
example {N d : ℕ} {L margin mu eps : ℝ}
    (G M G0 M0 EG EM : Matrix (Fin N × Fin d) (Fin N × Fin d) ℂ)
    (hG : G = G0 + EG) (hM : M = M0 + EM)
    (hbG : Qatlib.Concepts.QuantumGibbs.FormAlgebra.BlockFormPerturbation.BlockDiagonal G0) (hbM : Qatlib.Concepts.QuantumGibbs.FormAlgebra.BlockFormPerturbation.BlockDiagonal M0)
    (hrG : Qatlib.Concepts.QuantumGibbs.FormAlgebra.BlockFormPerturbation.RealForm G0) (hrM : Qatlib.Concepts.QuantumGibbs.FormAlgebra.BlockFormPerturbation.RealForm M0) (hpG : Qatlib.Concepts.QuantumGibbs.FormAlgebra.BlockFormPerturbation.PositiveForm G0)
    (heG : Qatlib.Concepts.QuantumGibbs.FormAlgebra.BlockFormPerturbation.EntrywiseBound EG eps) (heM : Qatlib.Concepts.QuantumGibbs.FormAlgebra.BlockFormPerturbation.EntrywiseBound EM eps)
    (hc : Qatlib.Concepts.QuantumGibbs.FormAlgebra.BlockFormPerturbation.Coercive M0 mu) (hs : Qatlib.Concepts.QuantumGibbs.FormAlgebra.BlockFormPerturbation.SectorBound G0 M0 L margin)
    (hm : 0 < mu) (hmargin : 0 < margin) (heps : 0 ≤ eps)
    (hL : 1 ≤ L) (hgap : margin ≤ L)
    (hbudget : (N : ℝ) * d * eps ≤ mu * margin / (2 * (1 + L)))
    (v : Fin N × Fin d → ℂ) (hv : Qatlib.Concepts.QuantumGibbs.FormAlgebra.BlockFormPerturbation.qForm M v ≠ 0) :
    (Qatlib.Concepts.QuantumGibbs.FormAlgebra.BlockFormPerturbation.qForm G v / Qatlib.Concepts.QuantumGibbs.FormAlgebra.BlockFormPerturbation.qForm M v).re ≤ L - margin / 2 :=
  Qatlib.Concepts.QuantumGibbs.FormAlgebra.BlockFormPerturbation.quotient_bound hG hM hbG hbM hrG hrM hpG heG heM hc hs
    hm hmargin heps hL hgap hbudget v hv

-- The all-ones two-dimensional error: the quadratic form is `4` and the squared norm of the vector is `2`; the dimension factor must not simply be dropped.
example : Qatlib.Concepts.QuantumGibbs.FormAlgebra.BlockFormPerturbation.qForm (fun _ _ : Fin 1 × Fin 2 => (1 : ℂ)) (fun _ => 1) = 4 := by
  norm_num [Qatlib.Concepts.QuantumGibbs.FormAlgebra.BlockFormPerturbation.qForm, Fintype.sum_prod_type, Fin.sum_univ_one, Fin.sum_univ_two]
example : (∑ _ : Fin 1 × Fin 2, ‖(1 : ℂ)‖ ^ 2) = 2 := by norm_num

example {N d : ℕ} (E : Matrix (Fin N × Fin d) (Fin N × Fin d) ℂ)
    (eps : ℝ) (heps : 0 ≤ eps) (hE : ∀ i j, ‖E i j‖ ≤ eps)
    (v : Fin N × Fin d → ℂ) :
    ‖∑ i, ∑ j, star (v i) * E i j * v j‖ ≤
      (N : ℝ) * d * eps * (∑ i, ‖v i‖ ^ 2) := Qatlib.Concepts.QuantumGibbs.FormAlgebra.BlockFormPerturbation.qForm_le_bound E eps heps hE v

example (A : Matrix (Fin 0 × Fin 2) (Fin 0 × Fin 2) ℂ)
    (v : Fin 0 × Fin 2 → ℂ) : Qatlib.Concepts.QuantumGibbs.FormAlgebra.BlockFormPerturbation.qForm A v = 0 := by simp [Qatlib.Concepts.QuantumGibbs.FormAlgebra.BlockFormPerturbation.qForm]

end QatlibTests.DouBlockPerturbationRegression
