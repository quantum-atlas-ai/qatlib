/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.CutContraction.PrefixMoments
public import Qatlib.Papers.QImagTime19.MainResults.FinalSupport.SiteInput
public import Qatlib.Papers.QImagTime19.MainResults.LocalSolver.TangentFit

@[expose] public section

/-!
# Exact moment acquisition from local Hamiltonian blocks

For arXiv:1901.07653v3, Eqs. (23) and (36), the physical data are
the product vectors, term supports and local term matrices. We count
the scalar work after evaluating the small matrix exponentials. The
number and sizes of these preprocessing requests are recorded separately.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.CutContraction

open Finset Matrix LocalSupport LocalFilter LatticeSupport LocalSolver
open LatticeEvolution (index)
open scoped Matrix.Norms.L2Operator

variable {N L m n w r : ℕ} [NeZero m] {S : Fin m → Finset (Fin N)}

open Resource.DenseElimination Resource.PauliTable
open LayerColoring (Incidence)

open FinalSupport

/-- Embed each local Hamiltonian block for the specification of the
normalized Trotter trajectory. -/
def embedded (A : Filters S) : Fin m → Matrix (Bits N) (Bits N) ℂ :=
  fun j => lift (splitSites (S j)) (A j)

/-- Prepare a single table of small matrix exponentials for reuse at
every time step. This is independent of the input state. -/
def filterTable (A : Filters S) (τ : ℝ) : Filters S :=
  fun j => FilterScale.filterOp (A j) τ

/-- Count the number of complex input coefficients for a supplied
matrix family, including all diagonal entries. -/
def blockEntries (S : Fin m → Finset (Fin N)) : ℕ :=
  ∑ j, 4 ^ (S j).card

omit [NeZero m] in
/-- Each family contains at most m times 4^k complex entries, both
before and after local matrix exponentiation. -/
theorem input_size {k : ℕ} (hk : ∀ j, (S j).card ≤ k) :
    blockEntries S ≤ m * 4^k := by
  refine (sum_le_sum fun j _ => Nat.pow_le_pow_right (by decide : 1 ≤ 4) (hk j)).trans_eq ?_
  simp

omit [NeZero m] in
/-- Filtering by each embedded Hamiltonian can be computed on the
original term support. -/
theorem embedded_filter (A : Filters S) (τ : ℝ) (j : Fin m) :
    FilterScale.filterOp (embedded A j) τ =
      lift (splitSites (S j)) (filterTable A τ j) := filter_lift _ _ _

omit [NeZero m] in
/-- The physical family acts only on the supplied supports. -/
theorem embedded_support (A : Filters S) (j : Fin m) : Supported (S j) (embedded A j) :=
  ⟨A j,rfl⟩

omit [NeZero m] in
/-- Local Hermiticity is sufficient for the full term. -/
theorem embedded_hermitian {A : Filters S} (ha : ∀ j, (A j).IsHermitian)
    (j : Fin m) : (embedded A j).IsHermitian := by
  rw [Matrix.IsHermitian, embedded, lift_adjoint, (ha j).eq]

omit [NeZero m] in
/-- A local operator norm cap also bounds the embedded operator. -/
theorem embedded_norm {A : Filters S} (ha : ∀ j, ‖A j‖ ≤ 1)
    (j : Fin m) : ‖embedded A j‖ ≤ 1 := (LocalSolver.lift_norm _ _).trans (ha j)

/-- Normalization of the specified product input. -/
theorem tensor_unit {a : Fin N → State Bool} (ha : ∀ i, ‖a i‖ = 1) :
    ‖tensor a‖ = 1 := by simp [tensor_norm, ha]

variable (h : ∀ j, (S j).Nonempty) (a : Fin N → State Bool) (A : Filters S) (τ : ℝ)

/-- The only state supplied to this contraction is a list of initial
single-qubit vectors. The individual filter entries are reused. -/
def acquire (L : ℕ) (T : Finset (Fin N)) : Run (Label T → ℂ) :=
  readout h (fun i => amp (a i)) (filterTable A τ) L T

/-- Complete Pauli data from the input at any prefix. In particular
the region may be selected independently for every invocation. -/
theorem acquire_value (ha : ∀ i, ‖a i‖ = 1) (L : ℕ) (T : Finset (Fin N)) :
    (acquire h a A τ L T).value =
      moments T (marginal T (trotterSeq (embedded A) τ (tensor a) L)) :=
  readout_value h (embedded_filter A τ) rfl (tensor_unit ha) L T

/-- The work bound depends on the cut width and the visits per site,
with no factor for enumerating global bit strings. -/
theorem acquire_work (hw : Width S w) (hr : Incidence S r) (hL : L ≤ n*m)
    (T : Finset (Fin N)) {q : ℕ} (hq : T.card ≤ q) :
    (acquire h a A τ L T).work ≤ readoutWork N w (n*r) q :=
  readout_work h _ _ hw hr hL _ hq

end Qatlib.Papers.QImagTime19.MainResults.CutContraction
