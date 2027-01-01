/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Graph.Model
public import Qatlib.Papers.QAOAOrig14.MainResults.Graph.Overlap
public import Qatlib.Papers.QAOAOrig14.MainResults.Graph.Product
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Operator locality with the original MaxCut angles

Use the scaled cone at D=1 and half the cost angle only after proving
that both Heisenberg maps are equal on every operator. This identity
includes the global phase from the constant part of C.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults

open Qatlib.Papers.QAOADepthCut22.MainResults.Circuit
open Matrix

variable {V : Type} [DecidableEq V] {p : ℕ} {u v : V}

namespace Graph

variable {G : SimpleGraph V} [G.LocallyFinite]


variable [Fintype V]

/-- Contribution of one unordered edge to the objective. -/
def score (e : Sym2 V) (x : V → Bool) : ℝ := (1 - parity x e)/2

omit [DecidableEq V] [Fintype V] in
/-- An edge contributes either zero or one. -/
theorem score_range (e : Sym2 V) (x : V → Bool) :
    0 ≤ score e x ∧ score e x ≤ 1 := by
  induction e using Sym2.inductionOn with
  | _ a b =>
    rw [score,cut_indicator]
    split <;> simp

variable (E : Finset (Sym2 V))

/-- A global phase drops out even at the operator level. -/
theorem rescale (γ : ℝ) (A : Matrix (V → Bool) (V → Bool) ℂ) :
    pull (evolve γ (driver (cut E))) A =
      pull (evolve (γ/2) (driver (scaledCost 1 E))) A := by
  rw [pull,pull,evolve_driver,evolve_driver,Matrix.diagonal_conjTranspose,
    Matrix.diagonal_conjTranspose]
  ext x y
  simp only [Matrix.mul_diagonal,Matrix.diagonal_mul,Pi.star_apply,Complex.star_def,
    ← Complex.exp_conj,map_mul,map_neg,Complex.conj_I,Complex.conj_ofReal,
    scaled_affine,Nat.cast_one,Real.sqrt_one,div_one]
  rw [mul_right_comm _ (A x y),mul_right_comm _ (A x y),← Complex.exp_add,← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- Relate every depth in the paper's convention to the existing
clipped-circuit theorem without changing the observable. -/
theorem rescale_all (β γ : Fin p → ℝ) (A : Matrix (V → Bool) (V → Bool) ℂ) :
    pull (circuit p β γ (cut E)) A =
      pull (circuit p β (fun i => γ i/2) (scaledCost 1 E)) A := by
  induction p with
  | zero => rfl
  | succ p ih =>
    rw [circuit,circuit,pull_mul,pull_mul,ih,step,step,pull_mul,pull_mul,rescale]

/-- The diagonal readout of one edge acts only on its two endpoints. -/
theorem score_support (G : SimpleGraph V) [G.LocallyFinite] (u v : V) :
    ActsOn (sitesAt G 0 u v) (driver (score s(u,v))) := by
  intro i hi
  refine ⟨?_,diagonal_comm _ _⟩
  have hu : u ≠ i := fun h => hi (h ▸ Finset.mem_union_left _ (root_mem G 0 v u))
  have hv : v ≠ i := fun h => hi (h ▸ Finset.mem_union_right _ (root_mem G 0 u v))
  change bitX i * driver _ = driver _ * bitX i
  ext x y
  rw [driver,Matrix.mul_diagonal,Matrix.diagonal_mul,bitX,Matrix.of_apply]
  split
  · next he =>
    subst y
    simp [score,parity_mk,toggle,hu,hv]
  · simp

end Graph

end Qatlib.Papers.QAOAOrig14.MainResults
