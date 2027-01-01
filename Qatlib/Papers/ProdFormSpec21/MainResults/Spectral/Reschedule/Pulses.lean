/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.Reschedule.OrderedSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A symmetric pass and four signed pulses per overlapping pair

We use the ordered product convention in Eq. (1) of [ProdFormSpec21].
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.Reschedule

open Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.TrotterFormula.LieStrang
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder InnerProductSpace

variable {D N k d w m n L : ℕ} {τ υ : Type*}
variable {F G A B : Matrix (Fin D) (Fin D) ℂ}
variable {xs ys zs : List (Matrix (Fin D) (Fin D) ℂ)}
variable {op : τ → Matrix (Fin D) (Fin D) ℂ} {sites : τ → Finset (Fin N)}
variable {us vs : List τ} {gs hs : List (List τ)}
variable {ps : List (τ × τ)} {bs : List (List (τ × τ))}
variable {t ε gap δ J C : ℝ}

/-- Pulses use the original local generators, with real multipliers. -/
def pulse (op : τ → Matrix (Fin D) (Fin D) ℂ) (z : τ × ℝ) :=
  z.2 • op z.1

/-- Each pulse keeps the sites of the term that it uses. -/
def area (sites : τ → Finset (Fin N)) (z : τ × ℝ) := sites z.1

/-- A row of pulses chosen from a list by a fixed endpoint selector. -/
def taps (p : υ → τ) (c : ℝ) (l : List υ) :=
  l.map fun z => (p z, c)

/-- Half of the symmetric part, in the prescribed parallel rounds. -/
def halfPass (gs : List (List τ)) := gs.map (taps id (1/2))

/-- Two opposite half passes realize the original generator sum. -/
def mirror (gs : List (List τ)) := halfPass gs ++ (halfPass gs).reverse

/-- For a matching of pairs, the whole correction block needs just four rows. -/
def block (ps : List (τ × τ)) :=
  [taps Prod.fst (1/2) ps, taps Prod.snd 1 ps,
    taps Prod.fst (-(1/2)) ps, taps Prod.snd (-1) ps]

/-- One complete step with the term rounds and pair matchings supplied separately. -/
def program (gs : List (List τ)) (bs : List (List (τ × τ))) :=
  mirror gs ++ bs.flatMap block

/-- The row Hamiltonian uses precisely the selected terms. -/
theorem tap_sum (op : τ → Matrix (Fin D) (Fin D) ℂ)
    (p : υ → τ) (c : ℝ) (l : List υ) :
    ((taps p c l).map (pulse op)).sum = c • (l.map fun z => op (p z)).sum := by
  induction l with
  | nil => simp [taps]
  | cons a l ih =>
    change c • op (p a) + ((taps p c l).map (pulse op)).sum = _
    rw [ih, List.map_cons, List.sum_cons, smul_add]

/-- Writing one block as four matrices exposes the cancellation and the sign. -/
theorem block_terms (op : τ → Matrix (Fin D) (Fin D) ℂ) (ps : List (τ × τ)) :
    let X := (1/2:ℝ) • (ps.map fun z => op z.1).sum
    let Y := (ps.map fun z => op z.2).sum
    labelledLayers (pulse op) (block ps) = [X, Y, -X, -Y] := by
  dsimp only
  unfold block
  simp only [labelled_cons, tap_sum, one_smul, neg_smul]
  rfl

/-- The number of parallel rows covers every individual correction. -/
theorem program_length (gs : List (List τ)) (bs : List (List (τ × τ))) :
    (program gs bs).length = 2*gs.length + 4*bs.length := by
  have hb : (bs.flatMap block).length = 4*bs.length := by
    induction bs with
    | nil => simp
    | cons ps bs ih =>
      rw [List.flatMap_cons, List.length_append, ih]
      change 4 + _ = _
      rw [List.length_cons]
      omega
  rw [program, List.length_append, hb, mirror, List.length_append, List.length_reverse,
    halfPass, List.length_map]
  omega

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.Reschedule
