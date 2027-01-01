/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Syndrome.Moments
public import Qatlib.Papers.LindbladSim16.MainResults.PhaseNoise.Exact

@[expose] public section

/-!
# An exact physical correlation certificate for split tables
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Syndrome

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

variable [Fintype W] [DecidableEq W] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype R] [DecidableEq R] [Fintype S] [DecidableEq S]

/-- Tail factors refer to individual data wires. -/
def occupied (w : R → W) (i : Fin (dim W)) : Finset R :=
  Finset.univ.filter (fun r => w r ∈ (basis W).symm i)

/-- Split a row address into a prefix and a suffix. Rows sharing a
prefix use a common prefix mask. Prefixes sharing a label also use
the same list of tail masks. -/
structure Split (s : Fin m → SignCube W) (I S J R : Type) [Fintype R] where
  /-- Bijection to the given row order. -/
  order : I × S ≃ Fin m
  /-- Tail group for each prefix. -/
  key : I → J
  /-- Prefix phase mask. -/
  front : I → SignCube W
  /-- Group-specific suffix masks on a smaller coordinate set. -/
  back : J → S → SignCube R
  /-- Data wire at each tail coordinate. -/
  wire : R → W
  /-- The original one-row phase is the product of its two parts. -/
  row : ∀ i a b, phase (s (order (a,b))) i =
    phase (front a) i * character (occupied wire i) (back (key a) b)

variable {s : Fin m → SignCube W} (L : Split s I S J R)

def rows (S : Type) [Fintype S] [DecidableEq S] (m : ℕ) (t : ℝ) (ht : 0 ≤ t) :=
  Law.bundle (fun _ : S => coin m t ht)

def Split.conditional (ht : 0 ≤ t) (r : J × Bool) :=
  tail (rows S m t ht) (L.back r.1) r.2

def Split.law (ht : 0 ≤ t) (d : ℕ) : Law (Record I J R d) :=
  draw ((rows S m t ht).observe oddSwitch) (L.conditional ht) d

def Split.value (z : Record I J R d) (i : Fin (dim W)) :=
  total L.key z (fun a => phase (L.front a) i) (occupied L.wire i)

/-- The grouped law and the original row law have identical
multipliers on every matrix entry of the data. -/
theorem Split.exact (ht : 0 ≤ t) (hm : 0 < m) (hd : Fintype.card I < 2^d)
    (i j : Fin (dim W)) :
    (L.law ht d).mean (fun z => L.value z i * L.value z j) =
      Real.exp (t*(average s i j-1)) := by
  simp only [Split.law,Split.value]
  rw [draw_mean _ _ _ _ _ _ _ hd,←exp_product s hm,
    ←L.order.prod_comp (fun v => Real.exp ((t/m)*(mode (s v) i j-1))),Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun a _ => ?_
  have hx : |phase (L.front a) i * phase (L.front a) j| = 1 := mode_abs _ _ _
  refine (block (L.back (L.key a)) (occupied L.wire i) (occupied L.wire j) hx m ht).trans ?_
  refine Finset.prod_congr rfl fun b _ => ?_
  rw [mode,L.row,L.row,mul_mul_mul_comm]

end Qatlib.Papers.LindbladSim16.MainResults.Syndrome
