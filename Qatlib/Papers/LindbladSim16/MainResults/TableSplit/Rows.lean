/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.TableSplit.Embedding
public import Qatlib.Papers.LindbladSim16.MainResults.GateBound.Padded

@[expose] public section

/-!
# Splitting the truth-table sign family by address prefix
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

variable (e : Sites (p+a) ↪ W)

/-- Physical positions of the high address bits. -/
def high : Fin p ↪ W where
  toFun i := e (some (i.castAdd a))
  inj' := fun _ _ h => Fin.ext (congrArg (fun i : Fin (p+a) => i.val) (Option.some.inj (e.injective h)))

/-- The flag and remaining address bits. -/
def low : Sites a → W
  | none => e none
  | some j => e (some (Fin.natAdd p j))

/-- Truth table in a block of suffix addresses. -/
def label (f : Table (p+a)) (x : Reg p) : Table a :=
  fun y => f ((regAppendEquiv p a).symm (x,y))

theorem append_phase (f : Table (p+a)) (x : Reg p) (y : Reg a) (i : Fin (dim W)) :
    character (occupied e i) (augment f ((regAppendEquiv p a).symm (x,y))) =
      character (occupied (high e) i) x *
        character (occupied (low e) i) (augment (label f x) y) := by
  simp only [character,occupied,Finset.prod_filter]
  rw [Fintype.prod_option,Fin.prod_univ_add,Fintype.prod_option]
  have hh (j : Fin p) : high e j = e (some (j.castAdd a)) := rfl
  simp only [augment,Native.prefix_read,Native.suffix_read,label,low,hh]
  rw [mul_left_comm]
  rfl

/-- Use exactly the rows of the supplied table, leaving every other
qubit unchanged. The suffix group is indexed by all truth tables on
the remaining a address bits. -/
def splitRows (f : Table (p+a)) (s : Fin (2^(p+a)) → SignCube W)
    (hs : ∀ j, Supported (Finset.univ.map e) (s j))
    (hr : ∀ j r, s j (e r) = family f j r) :
    Split s (Reg p) (Reg a) (Table a) (Sites a) where
  order := (regAppendEquiv p a).symm.trans (numbering _)
  key := label f
  front := embed (high e)
  back := augment
  wire := low e
  row i x y := by
    rw [embed_phase,restriction e _ (hs _) i]
    simp only [hr,Equiv.trans_apply,family,Equiv.symm_apply_apply]
    exact append_phase e f x y i

end Qatlib.Papers.LindbladSim16.MainResults.TableSplit
