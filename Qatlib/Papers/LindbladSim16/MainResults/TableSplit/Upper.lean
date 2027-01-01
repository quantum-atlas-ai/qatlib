/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.TableSplit.Universal

@[expose] public section

/-!
# Uniform exact upper bounds for the original and padded hard families
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.TableSplit

open Matrix hiding gram
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.BooleanFourier.CubeExpansion
open Qatlib.Concepts.LindbladFlow.GkslSemigroup
open Qatlib.Concepts.LindbladFlow.GkslSemigroup.LindbladSemigroupCore
open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.Euler
open Qatlib.Papers.LindbladSim16.MainResults.GateBound

variable {W I J : Type} {n m a b k g : ℕ} {t : ℝ}

open Qatlib.Papers.LindbladSim16.MainResults.PhaseNoise

variable {R S : Type} {p d : ℕ}

open Qatlib.Papers.LindbladSim16.MainResults.Syndrome
open Qatlib.Papers.LindbladSim16.MainResults.SignLogic (Supported)

variable [Fintype W] [DecidableEq W]

private theorem smallPrice :
    8*SignLogic.linearPrice ≤ 32*TableSplit.coefficient := by
  have h (x y : ℕ) : 8*(8+8*x+y) ≤ 32*(196858+428*x+y) := by omega
  exact h Wires.cellPrice (Native.denseCost 1)

private theorem small {T : Module.End ℂ (Operator (dim W))} (hn : n < 8)
    (h : ∃ w ≤ 7*2^n, ∃ k ≤ SignLogic.linearPrice*2^n, ∃ u : Program W (Fin w) k,
      (realize u).map = T) : Within (W:=W) n T := by
  obtain ⟨w,hw,k,hk,u,he⟩ := h
  refine ⟨w,k,?_,?_,u,he⟩
  · refine (Nat.mul_le_mul (show n+1 ≤ 8 by omega) hw).trans ?_
    rw [←mul_assoc]
    exact Nat.mul_le_mul_right _ (by decide)
  · refine (Nat.mul_le_mul (show n+1 ≤ 8 by omega) hk).trans ?_
    rw [←mul_assoc]
    exact Nat.mul_le_mul_right _ smallPrice

/-- Every unpadded truth-table evolution has an exact realization
with O(m/(1+log₂ m)) gates and work wires, at every time t ≥ 0. -/
theorem table (f : Table n) (ht : 0 ≤ t) :
    Within (W:=Sites n) n ((input (family f)).spec.flow t ht) := by
  by_cases hn : 8 ≤ n
  · refine embedded (Function.Embedding.refl _) f _ ?_ (fun _ _ => rfl) hn ht
    intro j w hw
    exact (hw (Finset.mem_map.mpr ⟨w,Finset.mem_univ _,rfl⟩)).elim
  · exact small (by omega) (NamedGates.table_program f ht)

/-- The same budget works with m polynomially bounded by the number
of data wires. The added wires are not assumed to be initialized. -/
theorem padded (f : Table (2*k)) (ht : 0 ≤ t) :
    Within (W:=Padded k) (2*k) ((input (paddedFamily f)).spec.flow t ht) := by
  by_cases hn : 8 ≤ 2*k
  · let e : Sites (2*k) ↪ Padded k := ⟨Sum.inl,Sum.inl_injective⟩
    refine embedded e f _ ?_ (fun _ _ => rfl) hn ht
    intro j w hw
    cases w with
    | inl r => exact (hw (Finset.mem_map.mpr ⟨r,Finset.mem_univ _,rfl⟩)).elim
    | inr _ => rfl
  · exact small (by omega) (NamedGates.padded_program f ht)

end Qatlib.Papers.LindbladSim16.MainResults.TableSplit
