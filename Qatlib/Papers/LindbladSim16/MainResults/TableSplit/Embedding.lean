/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Syndrome.Flow
public import Qatlib.Papers.LindbladSim16.MainResults.SignLogic.Cubes

@[expose] public section

/-!
# Pauli phases on arbitrary subsets of the data wires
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

variable [Fintype R]

/-- Extend a Pauli mask by identities outside the chosen image. -/
def embed (e : R ↪ W) (s : SignCube R) : SignCube W :=
  Function.extend e s (fun _ => true)

omit [Fintype W] [DecidableEq W] in
theorem supports (e : R ↪ W) (s : SignCube R) :
    Supported (Finset.univ.map e) (embed e s) := by
  intro w hw
  have hn : ¬∃ r, e r = w := by simpa using hw
  exact Function.extend_apply' s _ w hn

theorem restriction (e : R ↪ W) (s : SignCube W)
    (hs : Supported (Finset.univ.map e) s) (i : Fin (dim W)) :
    phase s i = character (occupied e i) (fun r => s (e r)) := by
  let x := (basis W).symm i
  have he : (∏ w ∈ Finset.univ.map e, if w ∈ x then boolSign (s w) else 1) =
      ∏ w, if w ∈ x then boolSign (s w) else 1 := by
    refine Finset.prod_subset (Finset.subset_univ _) fun w _ hw => ?_
    simp [hs w hw,boolSign]
  rw [phase,character,←Fintype.prod_extend_by_one _ (fun w => boolSign (s w)),
    ←he,Finset.prod_map,occupied,character,Finset.prod_filter]

theorem embed_phase (e : R ↪ W) (s : SignCube R) (i : Fin (dim W)) :
    phase (embed e s) i = character (occupied e i) s := by
  rw [restriction _ _ (supports e s)]
  simp only [embed,e.injective.extend_apply]

end Qatlib.Papers.LindbladSim16.MainResults.TableSplit
