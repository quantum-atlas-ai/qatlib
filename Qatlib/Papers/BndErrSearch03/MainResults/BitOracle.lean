/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.BndErrSearch03.MainResults.RoutedLayer
public import Qatlib.Papers.BndErrSearch03.MainResults.Events

@[expose] public section

/-!
# The standard bit query and a clean scratch register

The oracle of [HoyerMoscaDeWolf2003, p. 3] leaves the workspace
and index unchanged and XORs the addressed bit into one qubit. The
workspace is written first here. An implementation must restore the
index and response bit on every data basis column.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.BndErrSearch03.MainResults.Search

open Matrix Qatlib.Foundations.PureStateMath

variable {L R : Type} [Fintype R] [DecidableEq R] [Fintype L] [DecidableEq L]

/-- The classical basis action of a standard quantum bit query. -/
def bitQuery (x : L → Bool) (z : R × L × Bool) : R × L × Bool :=
  (z.1, z.2.1, z.2.2 ^^ x z.2.1)

omit [Fintype L] [DecidableEq L] [Fintype R] [DecidableEq R] in
/-- The standard oracle is self-inverse. -/
theorem bitQuery_involutive (x : L → Bool) :
    Function.Involutive (bitQuery (R := R) x) := by
  rintro ⟨r,i,b⟩
  simp [bitQuery]

/-- The only input-dependent primitive of a standard leaf-query circuit. -/
def oracle (x : L → Bool) : Gate (R × L × Bool) := permMatrix (bitQuery x)

/-- A word of input-independent unitaries and standard XOR queries on
one workspace with a dedicated address register and response bit. -/
inductive Queries (L R : Type) [Fintype R] [DecidableEq R] [Fintype L] [DecidableEq L] :
    ℕ → ((L → Bool) → Gate (R × L × Bool)) → Prop where
  | free (U : Gate (R × L × Bool)) (h : U ∈ unitaryGroup _ ℂ) :
      Queries L R 0 (fun _ => U)
  | read : Queries L R 1 oracle
  | mul {p q : ℕ} {U V : (L → Bool) → Gate (R × L × Bool)} :
      Queries L R p U → Queries L R q V → Queries L R (p+q) (fun x => U x * V x)

/-- Every standard word is unitary, including on nonblank scratch space. -/
theorem Queries.unitary {q : ℕ} {U : (L → Bool) → Gate (R × L × Bool)}
    (h : Queries L R q U) (x : L → Bool) : U x ∈ unitaryGroup _ ℂ := by
  induction h with
  | free _ ha => exact ha
  | read => exact permMatrix_unitary (bitQuery_involutive x)
  | mul _ _ ih ik => exact (unitaryGroup _ ℂ).mul_mem ih ik

/-- On a blank address-response pair the data evolves by U and the
scratch registers are returned to their original basis state. -/
def Clean (i₀ : L) (U : Gate R) (D : Gate (R × L × Bool)) : Prop :=
  ∀ r z a, D (r,a) (z,i₀,false) = if a = (i₀,false) then U r z else 0

namespace Clean

variable {i₀ : L} {U V : Gate R} {D E : Gate (R × L × Bool)}

omit [Fintype L] [Fintype R] [DecidableEq R] in
/-- An input-independent operation can be extended by identity on the scratch. -/
theorem lift (i₀ : L) (U : Gate R) :
    Clean i₀ U (TensorGate U (1 : Gate (L × Bool))) := by
  intro r z a
  simp [tensorGate_apply, Matrix.one_apply, mul_ite]

omit [DecidableEq R] in
/-- Two implementations can reuse a single clean query register. -/
theorem mul (h : Clean i₀ U D) (g : Clean i₀ V E) :
    Clean i₀ (U * V) (D * E) := by
  intro r z a
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.mul_apply]
  simp only [g _ _ _, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  by_cases ha : a = (i₀,false) <;> simp [h _ _ _, ha]

omit [DecidableEq R] in
/-- Measuring only the data after the simulated algorithm gives the
same event probability as the original data unitary. -/
theorem measure (h : Clean i₀ U D) (seed : R) (b : R → Bool) :
    mass (fun z => D z (seed,i₀,false)) (fun z => b z.1) =
    mass (fun r => U r seed) b := by
  unfold mass
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_eq_single (i₀,false)]
  · simp [h _ _ _]
  · intro a _ ha
    simp [h _ _ _, ha]
  simp

end Clean

end Qatlib.Papers.BndErrSearch03.MainResults.Search
