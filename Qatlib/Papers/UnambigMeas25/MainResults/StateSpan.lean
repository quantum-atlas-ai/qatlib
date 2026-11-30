/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.UnambigMeas25.MainResults.FourierDiag
public import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Dimension of the span of translated states

[UnambigMeas25], Proposition 9 ([arXiv:2510.07298v2](https://arxiv.org/abs/2510.07298v2)).
Full Fourier support gives a basis of the entire state space.
The dimension formula also applies to each subfamily indexed by a finite set
of translations. It does not assume unit normalization.
-/

public section

set_option autoImplicit false

namespace Qatlib.Papers.UnambigMeas25.MainResults

open Qatlib.Papers.UnambigMeas25.MainResults

/-- Under full Fourier support, every finite subfamily of the translated states
spans a subspace of dimension equal to its number of labels. -/
theorem finrank_span_translates {n : ℕ} {ψ : F2Vec n → F2Vec n → ℂ}
    (hsym : IsSymmetricSet ψ) (hfull : HasFullDualSupport ψ) (T : Finset (F2Vec n)) :
    Module.finrank ℂ (Submodule.span ℂ (ψ '' (T : Set (F2Vec n)))) = T.card := by
  classical
  have hli : LinearIndependent ℂ ψ := Fintype.linearIndependent_iff.mpr
    fun c hc x => prop9_linear_indep hsym hfull c hc x
  have hrest := hli.comp (fun i : T => (i : F2Vec n)) Subtype.val_injective
  rw [show ψ '' (T : Set (F2Vec n)) = Set.range (fun i : T => ψ i) by
    ext v
    exact ⟨fun ⟨i, hi, hv⟩ => ⟨⟨i, hi⟩, hv⟩, fun ⟨i, hv⟩ => ⟨i, i.2, hv⟩⟩]
  simpa [Function.comp_def] using finrank_span_eq_card hrest

/-- Under full Fourier support, all translated states together span the entire
complex state space. -/
theorem span_translates_eq_top {n : ℕ} {ψ : F2Vec n → F2Vec n → ℂ}
    (hsym : IsSymmetricSet ψ) (hfull : HasFullDualSupport ψ) :
    Submodule.span ℂ (Set.range ψ) = ⊤ := by
  classical
  apply Submodule.eq_top_of_finrank_eq
  have hset : ψ '' ((Finset.univ : Finset (F2Vec n)) : Set (F2Vec n)) = Set.range ψ := by
    ext v
    exact ⟨fun ⟨i, _, hv⟩ => ⟨i, hv⟩, fun ⟨i, hv⟩ => ⟨i, Finset.mem_univ i, hv⟩⟩
  rw [← hset, finrank_span_translates hsym hfull, Finset.card_univ,
    Module.finrank_fintype_fun_eq_card]

end Qatlib.Papers.UnambigMeas25.MainResults
