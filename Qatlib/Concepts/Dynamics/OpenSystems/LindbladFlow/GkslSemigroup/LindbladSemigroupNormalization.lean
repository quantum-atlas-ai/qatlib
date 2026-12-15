/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Dynamics.OpenSystems.LindbladFlow.GkslSemigroup.LindbladSemigroupCoreDefs
import Mathlib.Tactic.NoncommRing

@[expose] public section

/-!
# Normalization of KMS commutator generators

At a reference whose square root is a nonzero scalar matrix, a Hermitian jump
gives twice its standard GKSL dissipator. This compares the definitions used by
the two generator interfaces directly.

For a positive-definite reference, the auxiliary KMS form is the sum of the squared KMS
norms of the jump commutators, by
`Qatlib.Foundations.DirichletForm.KmsDirichlet.kmsGeneratorFam_dirichlet_self`.
For a stationary Hermitian reference, the Heisenberg GKSL formula uses half the sum of
the squared commutators weighted by the trace pairing `tr(ρ Xᴴ Y)`. See
`Qatlib.Concepts.LindbladFlow.GkslSemigroup.gkslHeisenberg_dirichlet_trace`.
The KMS pairing is `tr(Xᴴ √ρ Y √ρ)`. The two pairings agree at a scalar reference.

Under the hypotheses of `kmsGeneratorFam_dirichlet_eq_two`, an auxiliary KMS gap lower bound
`r` gives the GKSL gap lower bound `r / 2` by applying
`Qatlib.Foundations.DirichletForm.KmsDirichlet.kmsGap_transfer` with comparison factor `2`.
Conversely, a GKSL gap lower bound `r` gives the auxiliary bound `2 * r` by the same form
identity, with the variance kept fixed.
-/

set_option autoImplicit false

open Matrix
open scoped MatrixOrder ComplexOrder
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.DirichletForm.KmsDirichlet

namespace Qatlib.Concepts.LindbladFlow.GkslSemigroup

/-- A Hermitian jump at a scalar square-root reference has the double-commutator
normalization, twice the standard GKSL dissipator. -/
theorem kmsGenerator_eq_two_dissipator {D : ℕ} (ρ A X : Operator D)
    (s : ℂ) (hs : s ≠ 0) (hρ : CFC.sqrt ρ = s • (1 : Operator D))
    (hA : A.IsHermitian) :
    kmsGenerator ρ A X =
      (2 : ℂ) • (A * X * A - (1 / 2 : ℂ) • (A * A * X + X * A * A)) := by
  have hinv : (CFC.sqrt ρ)⁻¹ = s⁻¹ • (1 : Operator D) := by
    rw [hρ]
    apply Matrix.inv_eq_left_inv
    simp [smul_smul, hs]
  rw [kmsGenerator_apply, hinv, hρ, hA.eq]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
    smul_smul, mul_inv_cancel₀ hs, inv_mul_cancel₀ hs, one_smul]
  calc
    (A * X - X * A) * A - A * (A * X - X * A) =
        (A * X * A + A * X * A) - (A * A * X + X * A * A) := by
      noncomm_ring
    _ = (2 : ℂ) • (A * X * A - (1 / 2 : ℂ) •
        (A * A * X + X * A * A)) := by
      simp [smul_sub, smul_smul, two_smul]

/-- For zero Hamiltonian and Hermitian jumps, the same jump family in the KMS
interface gives twice the GKSL generator at a scalar square-root reference. -/
theorem kmsGeneratorFam_eq_two_lindbladApply {D : ℕ} (G : GKSL D)
    (ρ X : Operator D) (s : ℂ) (hs : s ≠ 0)
    (hρ : CFC.sqrt ρ = s • (1 : Operator D)) (hham : G.ham = 0)
    (hjumps : ∀ j, (G.jumps j).IsHermitian) :
    kmsGeneratorFam ρ G.jumps X = (2 : ℂ) • lindbladApply G X := by
  simp only [kmsGeneratorFam, LinearMap.sum_apply]
  simp only [lindbladApply, hham, Matrix.zero_mul, Matrix.mul_zero, sub_self,
    smul_zero, zero_add, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [kmsGenerator_eq_two_dissipator ρ (G.jumps j) X s hs hρ (hjumps j),
    (hjumps j).eq]

/-- The Dirichlet form inherits the same factor two for a Hermitian jump family. -/
theorem kmsGeneratorFam_dirichlet_eq_two {D : ℕ} (G : GKSL D)
    (ρ X : Operator D) (s : ℂ) (hs : s ≠ 0)
    (hρ : CFC.sqrt ρ = s • (1 : Operator D)) (hham : G.ham = 0)
    (hjumps : ∀ j, (G.jumps j).IsHermitian) :
    kmsDirichlet ρ (kmsGeneratorFam ρ G.jumps) X =
      2 * kmsDirichlet ρ (lindbladMap G) X := by
  change (kmsInner ρ X (-(kmsGeneratorFam ρ G.jumps X))).re = _
  rw [kmsGeneratorFam_eq_two_lindbladApply G ρ X s hs hρ hham hjumps,
    two_smul, neg_add, kmsInner_add_right, Complex.add_re, two_mul]
  rfl

end Qatlib.Concepts.LindbladFlow.GkslSemigroup
