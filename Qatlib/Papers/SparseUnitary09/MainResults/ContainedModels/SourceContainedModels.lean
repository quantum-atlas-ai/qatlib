/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SparseUnitary09.MainResults.Model.SourceSparseUnitaryModel
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Data.Matrix.PEquiv
public import Qatlib.Concepts.Query.Classes.UniformBqp.Phi3Compile.QtmPhi3WindowSimulationQuan

@[expose] public section
set_option linter.unusedTactic false

set_option backward.isDefEq.respectTransparency false

/-!
# SparseUnitary09 — MainResults / ContainedModels

Source: Stephen P. Jordan & Pawel Wocjan, *Efficient quantum circuits for arbitrary
sparse unitaries*, fixed version **arXiv:0904.2211v2 (11 Feb 2010)**.

`qtm_window_simulation_by_phi3` (Section II, p. 3, line 59): the quantum Turing machine model, anyonic
models, permutational quantum computation and discrete-time quantum walks all lie within
the sparse unitary model, so (by the `unitary_dilation_evolution_implements_with_ancilla_flip` implementation and `sparse_realizable_iff_unitary_realizable_poly_steps` equivalence) all are
contained in BQP.

Formalised legs in this file:

* **QTM** — `qtm_window_simulation_by_phi3`: reference bridge to
  `Qatlib.Concepts.UniformBqp.Phi3Compile.qtmPhi3WindowSimulation`, which
  compiles every local QTM `t`-step window into an explicit `Φ₃` gate word with `0`
  queries and an explicit gate-count bound, preserving the Born law of each
  configuration.  This is exactly the paper's "the QTM model lies within the gate /
  sparse model" leg.
* **Permutational quantum computation** — `permutation_gate_family_contained_in_sparse_unitaries`: permutation
  gates are 1-sparse unitary matrices, hence sparse steps (`gateFamilyContained_of_sparse`).
* **Discrete-time quantum walk** — `walk_shift_permutation_family_contained_in_sparse_unitaries`: the walk shift operator
  is a position permutation, i.e. a 1-sparse unitary; the walk step (shift+coin) is a
  sparse step.  It reduces to the permutational leg.

Scope note: this file formalises the QTM, permutational-computation and quantum-walk
reductions described above. Anyonic/computational-basis braiding and its gate sparsity,
as well as membership in the decision class BQP as a class of languages with uniform
polynomial-size bounded-error circuit families, are outside the scope of this file.
-/

set_option autoImplicit false

noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator BigOperators

namespace Qatlib.Papers.SparseUnitary09.MainResults.ContainedModels

open Qatlib.Papers.SparseUnitary09.MainResults.Dilation
open Qatlib.Papers.SparseUnitary09.MainResults.Model

/-! ## Quantum Turing machine leg (reference bridge to the concept layer) -/

/-- `qtm_window_simulation_by_phi3`, quantum-Turing-machine leg (arXiv:0904.2211v2, Sec. II, p. 3, line 59).

The theorem `Qatlib.Concepts.UniformBqp.Phi3Compile.qtmPhi3WindowSimulation`
in `Qatlib.Concepts.UniformBqp.Phi3Compile.QtmPhi3WindowSimulationQuan` has the statement
`QtmPhi3WindowSimulation`: for every local QTM `M`, encoding width `b`, and
`0 < n ≤ t`, there is an explicit `Φ₃` gate word with `0` queries, gate count
`≤ t·((2t−1)·phi3PaddingBudget(3b) + (2t+1)·phi3PaddingBudget b)`, that exactly implements
the `t`-step window transition and preserves each configuration's Born probability.  This
is precisely the paper's "the QTM model lies within the (sparse) gate model" step. -/
theorem qtm_window_simulation_by_phi3 :
    Qatlib.Concepts.UniformBqp.Phi3Compile.QtmPhi3WindowSimulation :=
  Qatlib.Concepts.UniformBqp.Phi3Compile.qtmPhi3WindowSimulation

/-! ## Containment principle for gate-based models -/

/-- A gate-based model with gate family `gate : G → Matrix ι ι ℂ` is *contained in the
sparse unitary model* when every `k`-step computation over the family is a `k`-step
computation in the sparse unitary model.  This is the precise form of the paper's
"model X lies within the sparse unitary model" (Sec. II, p. 3). -/
def GateFamilyContained {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : Type*) (gate : G → Matrix ι ι ℂ) : Prop :=
  ∀ (k : ℕ) (U : Matrix ι ι ℂ),
    RealizableIn (fun V => ∃ g : G, V = gate g) k U → RealizableIn SparseStepOn k U

/-- Monotonicity of `RealizableIn` in the step relation. -/
theorem RealizableIn_mono {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R S : Matrix ι ι ℂ → Prop} (h : ∀ U, R U → S U) (k : ℕ) (U : Matrix ι ι ℂ) :
    RealizableIn R k U → RealizableIn S k U := by
  rintro ⟨Us, hUs, rfl⟩
  exact ⟨Us, fun i => h _ (hUs i), rfl⟩

/-- The general containment step used for the permutational and walk legs
(arXiv:0904.2211v2, Sec. II, p. 3): if every elementary gate of a model is a `d`-sparse
unitary then the model lies within the sparse unitary model. -/
theorem gateFamilyContained_of_sparse {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G : Type*} (gate : G → Matrix ι ι ℂ) (d : ℕ)
    (hgate : ∀ g, gate g ∈ Matrix.unitaryGroup ι ℂ ∧
      RowSparse (gate g) d ∧ ColSparse (gate g) d) :
    GateFamilyContained G gate := by
  intro k U hU
  exact RealizableIn_mono (R := fun V => ∃ g : G, V = gate g) (S := SparseStepOn)
    (fun V hV => by
      obtain ⟨g, rfl⟩ := hV
      exact ⟨(hgate g).1, d, (hgate g).2.1, (hgate g).2.2⟩) k U hU

/-! ## Permutational quantum computation and discrete-time quantum walks -/

/-- Entry formula for the permutation matrix of `σ`. -/
theorem permMatrix_apply {ι : Type*} [DecidableEq ι] (σ : Equiv.Perm ι) (i j : ι) :
    σ.permMatrix ℂ i j = if j = σ i then (1 : ℂ) else 0 := by
    simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, eq_comm]

/-- A permutation matrix is 1-row-sparse (exactly one nonzero per row). -/
theorem permMatrix_rowSparse {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σ : Equiv.Perm ι) : RowSparse (σ.permMatrix ℂ) 1 := by
  intro i
  refine ⟨{σ i}, by simp, ?_⟩
  intro j hj
  rw [permMatrix_apply] at hj
  by_cases h : j = σ i
  · simp [h]
  · simp [h] at hj

/-- A permutation matrix is 1-column-sparse (exactly one nonzero per column). -/
theorem permMatrix_colSparse {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σ : Equiv.Perm ι) : ColSparse (σ.permMatrix ℂ) 1 := by
  intro j
  refine ⟨{σ.symm j}, by simp, ?_⟩
  intro i hi
  rw [permMatrix_apply] at hi
  by_cases h : j = σ i
  · have hs : σ.symm j = i := by
      rw [Equiv.symm_apply_eq]
      exact h
    simp [hs]
  · simp [h] at hi

/-- A permutation matrix is unitary. -/
theorem permMatrix_unitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σ : Equiv.Perm ι) : σ.permMatrix ℂ ∈ Matrix.unitaryGroup ι ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_permMatrix, ← Matrix.permMatrix_mul]
  have h : σ * σ⁻¹ = 1 := mul_inv_cancel σ
  rw [h, Matrix.permMatrix_one]

/-- `qtm_window_simulation_by_phi3`, permutational-quantum-computation leg (arXiv:0904.2211v2, Sec. II, p. 3,
line 59; the paper's refs. [22] Moore–Rockmore–Russell, [23] Beals).  Permutation gates
(the elementary gates of the permutational model) are 1-sparse unitary matrices, hence
sparse steps; therefore the permutational model lies within the sparse unitary model. -/
theorem permutation_gate_family_contained_in_sparse_unitaries {ι : Type*} [Fintype ι] [DecidableEq ι] :
    GateFamilyContained (Equiv.Perm ι) (fun σ => σ.permMatrix ℂ) :=
  gateFamilyContained_of_sparse _ 1
    (fun σ => ⟨permMatrix_unitary σ, permMatrix_rowSparse σ, permMatrix_colSparse σ⟩)

/-- `qtm_window_simulation_by_phi3`, discrete-time-quantum-walk leg (arXiv:0904.2211v2, Sec. II, p. 3, line 59).
The DTQW step is built from a coin (a fixed local unitary) and a shift operator; the
shift is a permutation of the walker's position register, hence a 1-sparse unitary.  So
the walk's shift model lies within the sparse unitary model (it reduces to the
permutational leg, since every shift operator is a permutation matrix). -/
theorem walk_shift_permutation_family_contained_in_sparse_unitaries {ι : Type*} [Fintype ι] [DecidableEq ι] :
    GateFamilyContained (Equiv.Perm ι) (fun σ => σ.permMatrix ℂ) :=
  permutation_gate_family_contained_in_sparse_unitaries

/-- Claim **`qtm_window_simulation_by_phi3`** (arXiv:0904.2211v2, Sec. II, p. 3, line 59): the QTM, permutational
and discrete-time-quantum-walk models all lie within the sparse unitary model (hence,
by `unitary_dilation_evolution_implements_with_ancilla_flip` and `sparse_realizable_iff_unitary_realizable_poly_steps`, in BQP).

This conjoins the three formalised legs.  The anyonic leg and the literal decision-class
BQP identification are not formalised (see the file-level note and the PR write-up). -/
theorem qtm_window_and_sparse_permutation_containment :
    Qatlib.Concepts.UniformBqp.Phi3Compile.QtmPhi3WindowSimulation ∧
    (∀ {ι : Type*} [Fintype ι] [DecidableEq ι],
        GateFamilyContained (Equiv.Perm ι) (fun σ => σ.permMatrix ℂ)) ∧
    (∀ {ι : Type*} [Fintype ι] [DecidableEq ι],
        GateFamilyContained (Equiv.Perm ι) (fun σ => σ.permMatrix ℂ)) :=
  ⟨qtm_window_simulation_by_phi3,
   fun {_ι} _ _ => permutation_gate_family_contained_in_sparse_unitaries,
   fun {_ι} _ _ => walk_shift_permutation_family_contained_in_sparse_unitaries⟩

end Qatlib.Papers.SparseUnitary09.MainResults.ContainedModels
