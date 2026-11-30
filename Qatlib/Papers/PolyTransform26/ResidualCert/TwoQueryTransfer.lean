/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Algebra.Module.LinearMap.Basic
public import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.Module

@[expose] public section

/-!
# Degree weights from two forward queries

[ShenEtAl2026], Theorem 4.1 and Eqs. (4.1)–(4.7), compute the response of
an active, pending, and collected register sequence. This module evaluates the
sequence for two forward queries. The ordered active transfers contribute the
degree-zero, degree-one, and degree-two terms with their stage autocorrelations.
The linear-map statement applies to the numerical transfer blocks after the
signal register is incorporated.

[arXiv:2610.08714v1](https://arxiv.org/html/2610.08714v1)
-/

set_option autoImplicit false
set_option warningAsError true

namespace Qatlib.Papers.PolyTransform26.ResidualCert

variable {X Y S : Type*}
  [AddCommMonoid X] [Module ℂ X] [AddCommMonoid Y] [Module ℂ Y]
  [AddCommMonoid S] [Module ℂ S]

/-- A transfer update applies the four blocks to the active and pending registers,
then combines the emitted output with the collected register. -/
def transferUpdate (A : X →ₗ[ℂ] Y) (B : S →ₗ[ℂ] Y)
    (C : X →ₗ[ℂ] S) (D : S →ₗ[ℂ] S) (α ζ ξ γ : ℂ)
    (r : X × S × S) : Y × S × S :=
  (A r.1 + α • B r.2.1, ζ • r.2.1,
    ξ • (C r.1 + α • D r.2.1) + γ • r.2.2)

/-- The selected forward query acts on the active register and preserves both other registers. -/
def transferQuery (Δ : Y →ₗ[ℂ] X) (r : Y × S × S) : X × S × S :=
  (Δ r.1, r.2.1, r.2.2)

/-- The collected output of three updates with two interposed forward queries.
For the positive real source weights `a, b, c`, the internal tail and prefix
norms are `u = √(b²+c²)` and `z = √(a²+b²)`. The first and last ratios that
reduce to zero or one for normalized positive weights are written directly. -/
noncomputable def twoQueryOutput (A : X →ₗ[ℂ] Y) (B : S →ₗ[ℂ] Y)
    (C : X →ₗ[ℂ] S) (D : S →ₗ[ℂ] S) (Δ : Y →ₗ[ℂ] X)
    (a b c u z : ℂ) (ψ : S) : S :=
  let first := transferQuery Δ (transferUpdate A B C D a u 1 0 (0, ψ, 0))
  let second := transferQuery Δ (transferUpdate A B C D (b / u) (c / u) (b / z) (a / z) first)
  (transferUpdate A B C D 1 0 c z second).2.2

/-- The actual two-query sequence implements a direct response, an autocorrelation-weighted
one-query response, and an autocorrelation-weighted ordered two-query response. -/
theorem two_query_autocorrelation (A : X →ₗ[ℂ] Y) (B : S →ₗ[ℂ] Y)
    (C : X →ₗ[ℂ] S) (D : S →ₗ[ℂ] S) (Δ : Y →ₗ[ℂ] X)
    (a b c u z : ℂ) (hu : u ≠ 0) (hz : z ≠ 0)
    (hweight : a * a + b * b + c * c = 1) (ψ : S) :
    twoQueryOutput A B C D Δ a b c u z ψ =
      D ψ + (a * b + b * c) • C (Δ (B ψ)) + (a * c) • C (Δ (A (Δ (B ψ)))) := by
  have hfirst : transferQuery Δ (transferUpdate A B C D a u 1 0 (0, ψ, 0)) =
      (a • Δ (B ψ), u • ψ, a • D ψ) := by
    simp [transferQuery, transferUpdate]
  have hsecond :
      transferQuery Δ (transferUpdate A B C D (b / u) (c / u) (b / z) (a / z)
        (a • Δ (B ψ), u • ψ, a • D ψ)) =
      (a • Δ (A (Δ (B ψ))) + b • Δ (B ψ), c • ψ,
        (b / z) • (a • C (Δ (B ψ)) + b • D ψ) + (a / z) • (a • D ψ)) := by
    simp [transferQuery, transferUpdate, smul_smul, div_mul_cancel₀ _ hu]
  have hscale (x : ℂ) : z * (x / z) = x := by
    rw [mul_comm, div_mul_cancel₀ _ hz]
  have hcollect (p q : S) :
      z • ((b / z) • p + (a / z) • q) = b • p + a • q := by
    rw [smul_add, smul_smul, smul_smul, hscale, hscale]
  rw [twoQueryOutput, hfirst, hsecond]
  change c • (C (a • Δ (A (Δ (B ψ))) + b • Δ (B ψ)) + (1 : ℂ) • D (c • ψ)) +
    z • ((b / z) • (a • C (Δ (B ψ)) + b • D ψ) + (a / z) • (a • D ψ)) = _
  rw [hcollect]
  simp only [one_smul, map_add, map_smul]
  calc
    _ = (a * a + b * b + c * c) • D ψ +
        (a * b + b * c) • C (Δ (B ψ)) + (a * c) • C (Δ (A (Δ (B ψ)))) := by
      module
    _ = _ := by rw [hweight, one_smul]

end Qatlib.Papers.PolyTransform26.ResidualCert
