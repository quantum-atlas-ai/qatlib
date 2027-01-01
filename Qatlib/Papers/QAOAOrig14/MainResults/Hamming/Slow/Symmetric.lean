/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow.Permutations

@[expose] public section

/-!
# Symmetry of the actual time-ordered propagator

Uniqueness of the Schrödinger solution transfers the permutation
symmetry of the Hamiltonian to its full evolution. The initial
uniform ket therefore evolves inside the n+1 weight sectors.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow

open Adiabatic
open Qatlib.Papers.SwitchAdiab12.MainResults.Evolution

variable {n : ℕ}

/-- Relabeling before the evolution has exactly the same effect as
relabeling the evolved amplitudes, for any scaled time. -/
theorem commute (σ : Equiv.Perm (Fin n)) (T s : ℝ) (v : Register n) :
    reindex σ (U (path n) T s v) = U (path n) T s (reindex σ v) := by
  let f (t : ℝ) := reindex σ (state (path n) T v t)
  have hd (t : ℝ) : HasDerivAt f ((-Complex.I * (T:ℂ)) • path n t (f t)) t := by
    have h := ((reindex σ).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t
      (state_derivative (path_continuous n) T v t)
    change HasDerivAt f (reindex σ ((-Complex.I * (T:ℂ)) •
      path n t (state (path n) T v t))) t at h
    rw [map_smul,path_commute] at h
    exact h
  have he := determined (path_continuous n) (path_self n) hd s
  have h0 : f 0 = reindex σ v := by unfold f; rw [state_initial (path_continuous n)]
  rw [h0] at he
  exact he

/-- The Schrödinger propagator preserves the entire symmetric subspace
defined by the normalized weight basis. -/
theorem invariant (T s : ℝ) {v : Register n} (hv : v.ofLp ∈ symmetric n) :
    (U (path n) T s v).ofLp ∈ symmetric n := by
  rw [mem_symmetric] at hv ⊢
  intro x y h
  obtain ⟨σ,hσ⟩ := perm_of_index h
  change permute σ x = y at hσ
  have he : reindex σ v = v := by
    ext z
    rw [reindex_apply]
    exact hv _ _ (Fin.ext (weight_permute σ z))
  rw [← hσ,← reindex_apply,commute,he]

/-- The actual evolving ket stays inside the n+1 dimensional subspace. -/
theorem run_symmetric (n : ℕ) (T s : ℝ) : (run n T s).ofLp ∈ symmetric n :=
  invariant T s (v := uniform (Fin n)) (mem_symmetric.mpr (fun _ _ _ => rfl))

/-- Equal-weight labels have identical amplitudes, including their phases. -/
theorem equal_amplitudes (T s : ℝ) {x y : Fin n → Bool} (h : index x = index y) :
    run n T s x = run n T s y := mem_symmetric.mp (run_symmetric n T s) x y h

end Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow
