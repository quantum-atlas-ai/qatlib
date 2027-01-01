/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Mathlib.Tactic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Probability.ProbabilityMassFunction.Basic

@[expose] public section

set_option backward.isDefEq.respectTransparency false

/-!
# States, steps and printed budgets for QITE and QLanczos

This module records the conventions of [QImagTime19], fixed at
arXiv:1901.07653v3. The normalized Trotter trajectory and the sequence
of gates are separate. Distances between density matrices use the full
trace norm as in Equation (38).

The printed support expressions in (25) and (37) are preserved so
that their literal values can be tested. See `TwoSiteBudget` for the
one-step obstruction, `LatticeEvolution` for a global guarantee and
`DensityEvolution` for a local guarantee at bounded incidence.
`LocalSupport` and `LatticeSupport` keep the original site labels.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults

open Matrix
open scoped BigOperators ComplexOrder Matrix.Norms.L2Operator

/-- A pure state of a register whose orthonormal basis is indexed by `ι`. -/
abbrev State (ι : Type*) : Type _ := EuclideanSpace ℂ ι

/-- The action of an operator (matrix) on a state, `ψ ↦ U ψ`. -/
def act {ι : Type*} [Fintype ι] (U : Matrix ι ι ℂ) (ψ : State ι) : State ι :=
  (EuclideanSpace.equiv ι ℂ).symm (U *ᵥ (EuclideanSpace.equiv ι ℂ) ψ)

/-- The amplitude of a state in the basis index `i`. -/
def amp {ι : Type*} [Fintype ι] (ψ : State ι) (i : ι) : ℂ :=
  (EuclideanSpace.equiv ι ℂ) ψ i

/-- The amplitude function is the Euclidean-space coordinate map. -/
@[simp] theorem amp_apply {ι : Type*} [Fintype ι] (ψ : State ι) :
    (fun i => amp ψ i) = (EuclideanSpace.equiv ι ℂ) ψ := rfl

/-- Renormalisation of a state (`ψ / ‖ψ‖`), Eq. (28). -/
def normalize {ι : Type*} [Fintype ι] (ψ : State ι) : State ι :=
  ((‖ψ‖ : ℝ) : ℂ)⁻¹ • ψ

/-- One renormalised imaginary-time step `e^{-Δτ Ĥ}` applied to `ψ`, Eq. (28). -/
def imaginaryStep {ι : Type*} [Fintype ι] [DecidableEq ι] (H : Matrix ι ι ℂ) (Δτ : ℝ)
    (ψ : State ι) : State ι :=
  normalize (act (NormedSpace.exp ((-Δτ) • H)) ψ)

/-- The `s`-th local factor of the Trotter decomposition, cycling through the
`m` Hamiltonian terms (Eq. (23) with `n·m` factors). -/
def trotterFactor {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ} [NeZero m]
    (H : Fin m → Matrix ι ι ℂ) (s : ℕ) : Matrix ι ι ℂ :=
  H ⟨s % m, Nat.mod_lt _ (Nat.pos_of_neZero m)⟩

/-- The exact (renormalised) Trotterised imaginary-time sequence `|Ψ_s⟩` of
Eq. (23): `n` rounds of the `m` local factors `e^{-Δτ ĥ[l]}`, normalising after
every factor.  With `m·n` factors this is the `|Ψ_{mn}⟩` of Theorem 1. -/
def trotterSeq {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ} [NeZero m]
    (H : Fin m → Matrix ι ι ℂ) (Δτ : ℝ) (ψ0 : State ι) : ℕ → State ι
  | 0 => ψ0
  | s + 1 => imaginaryStep (trotterFactor H s) Δτ (trotterSeq H Δτ ψ0 s)

/-- The state sequence `|Φ_s⟩` produced by the unitaries `Û_s` of the QITE
algorithm (`|Φ_s⟩ = Û_s |Φ_{s-1}⟩`). -/
def qiteSeq {ι : Type*} [Fintype ι] (U : ℕ → Matrix ι ι ℂ) (ψ0 : State ι) :
    ℕ → State ι
  | 0 => ψ0
  | s + 1 => act (U s) (qiteSeq U ψ0 s)

/-- The connected two-point function `⟨ψ|Â B̂|ψ⟩ − ⟨ψ|Â|ψ⟩⟨ψ|B̂|ψ⟩` of Eq. (24). -/
def connectedCorrelation {ι : Type*} [Fintype ι] [DecidableEq ι] (ψ : State ι)
    (A B : Matrix ι ι ℂ) : ℂ :=
  inner ℂ ψ (act (A * B) ψ) - inner ℂ ψ (act A ψ) * inner ℂ ψ (act B ψ)

/-- An all-operator correlation estimate with a supplied separation.
The lattice version of Equation (24) uses Hermitian observables on
disjoint physical regions in `CorrelationStep.Clustering`. -/
def CorrelationLengthBound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (sep : Matrix ι ι ℂ → Matrix ι ι ℂ → ℝ) (C : ℝ) (ψ : State ι) : Prop :=
  ∀ A B : Matrix ι ι ℂ,
    ‖connectedCorrelation ψ A B‖ ≤ ‖A‖ * ‖B‖ * Real.exp (-(sep A B) / C)

/-- The domain width `ν = 2C ln(2√2 n m ε^{-1})` (Eq. (34)). -/
def qiteDomainWidth (C : ℝ) (n m : ℕ) (ε : ℝ) : ℝ :=
  2 * C * Real.log (2 * Real.sqrt 2 * (n : ℝ) * (m : ℝ) / ε)

/-- Ceiling of the printed real expression in Equation (25).
This definition alone gives no bound on the volume of an integer ball.
See `LatticeSupport.neighborhood_card` for a geometric bound. -/
def qiteQubitCount (k : ℕ) (C : ℝ) (_d n m : ℕ) (ε : ℝ) : ℕ :=
  Nat.ceil ((k : ℝ) * (qiteDomainWidth C n m ε) ^ _d)

/-- The local-region domain width of Theorem 2 (Eq. (37), inner logarithm). -/
def theorem2DomainWidth (C : ℝ) (d n S : ℕ) (ε : ℝ) : ℝ :=
  2 * C *
    Real.log (2 * Real.sqrt 2 * (n : ℝ) *
      ((S : ℝ) + C * (Real.log (8 * (n : ℝ) * C * (2 * C) ^ (d + 1) / ε)) ^ d))

/-- Ceiling of the expression in Equation (37). The physical
approximation in `DensityEvolution.local_error` uses a different
radius and includes the original term in its neighborhood. -/
def theorem2QubitCount (k : ℕ) (C : ℝ) (d n S : ℕ) (ε : ℝ) : ℕ :=
  Nat.ceil ((k : ℝ) * (theorem2DomainWidth C d n S ε) ^ d)

universe u

/-- A block-diagonal test for some factorization of the basis.
The blocks may depend on the complementary configuration, and the
relabeling may be arbitrary. Every diagonal matrix passes at zero.
For a common gate on specified sites use `LocalSupport.LocalUnitary`
with `LocalSupport.splitSites`. -/
def ActsOnAtMost {ι : Type u} [Fintype ι] [DecidableEq ι] (q : ℕ)
    (U : Matrix ι ι ℂ) : Prop :=
  ∃ (q' : ℕ), q' ≤ q ∧ ∃ (β : Type u) (_ : Fintype β) (e : ι ≃ Fin (2 ^ q') × β),
    ∀ i j : ι, (e i).2 ≠ (e j).2 → U i j = 0

/-- The identity acts on no qubits at all, hence on at most `q` qubits. -/
theorem actsOnAtMost_one {ι : Type u} [Fintype ι] [DecidableEq ι] (q : ℕ) :
    ActsOnAtMost q (1 : Matrix ι ι ℂ) := by
  refine ⟨0, Nat.zero_le _, ι, inferInstance, (Equiv.uniqueProd ι (Fin 1)).symm, ?_⟩
  intro i j hij
  rw [Matrix.one_apply]
  by_cases h : i = j
  · subst h
    exact absurd rfl hij
  · simp [h]

/-- The pure-state density matrix `|ψ⟩⟨ψ|`. -/
def pureDensity {ι : Type*} [Fintype ι] (ψ : State ι) : Matrix ι ι ℂ :=
  fun i j => amp ψ i * star (amp ψ j)

/-- The partial trace over the second (complement) factor of a bipartite
register `α × β`.  This is the `tr_{∖S}` of Eq. (38) in the model where the
region `S` indexes the `α` factor. -/
def partialTraceRight {α β : Type*} [Fintype β]
    (ρ : Matrix (α × β) (α × β) ℂ) : Matrix α α ℂ :=
  fun i j => ∑ k, ρ (i, k) (j, k)

/-- The Schatten 1-norm (trace norm) `‖A‖₁ = tr sqrt(Aᴴ A)`, used by the trace
distance of Eq. (38).  The square root is taken through the continuous
functional calculus of the Hermitian matrix `Aᴴ A`. -/
def traceNorm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) : ℝ :=
  ∑ i, Real.sqrt
    (Matrix.IsHermitian.eigenvalues
      (Matrix.PosSemidef.isHermitian (Matrix.posSemidef_self_mul_conjTranspose Aᴴ)) i)

/-- The full trace norm of the difference, without a factor of one half. -/
def traceDist {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ σ : Matrix ι ι ℂ) : ℝ := traceNorm (ρ - σ)

end Qatlib.Papers.QImagTime19.MainResults
