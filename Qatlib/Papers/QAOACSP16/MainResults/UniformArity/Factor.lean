/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOACSP16.MainResults.UniformArity.Tilt
public import Qatlib.Papers.QAOACSP16.MainResults.UniformArity.Displacement
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exponential moments on an arbitrary active set

The same independently sampled labels supply both the phase offset
and the integer jump. Only the offset is needed after the sign
comparison, and its exponential moment factors exactly.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults.Holes

open Greedy
open Qatlib.Concepts.MonteCarloMean.FinDistBounds

variable {V : Type} [Fintype V] [DecidableEq V] {m h : ℕ} (hh : 3 ≤ h)

/-- One offset per complete table parameter, retaining its sign. -/
def drift (_ : Fin m) (q : Bool × (V → Bool)) := shift q.1

private theorem factor (a : ℝ) (S : Finset (Fin m)) :
    (independentSampleLaw (fun _ : Fin m => law V hh)).expect
      (fun ω => Real.exp (a*subtotal drift S ω)) =
        ((signs hh).expect (fun t => Real.exp (a*shift t)))^S.card := by
  induction S using Finset.induction_on with
  | empty => simp [subtotal,Avg.constant]
  | @insert i S hi ih =>
    let p := fun _ : Fin m => law V hh
    let g (q : Bool × (V → Bool)) := Real.exp (a*shift q.1)
    have he (ω : Fin m → Bool × (V → Bool)) :
        Real.exp (a*subtotal drift (insert i S) ω) =
          g (ω i) * Real.exp (a*subtotal drift S ω) := by
      rw [subtotal,Finset.sum_insert hi,mul_add,Real.exp_add]
      rfl
    have hf := Smooth.fresh p drift (insert i S) i g (fun x => Real.exp (a*x))
    rw [Finset.erase_insert hi,Smooth.test] at hf
    have hg : (p i).expect g = (signs hh).expect (fun t => Real.exp (a*shift t)) := by
      unfold p law g
      rw [Avg.nested]
      simp only [Avg.constant]
    rw [funext he,hf,hg,Finset.card_insert_of_notMem hi,pow_succ',ih]

/-- Positive tilt of the actual displacement in the comparison. -/
theorem factor_plus (S : Finset (Fin m)) :
    (independentSampleLaw (fun _ : Fin m => law V hh)).expect
      (fun ω => Real.exp (subtotal drift S ω / 64)) = (plus hh)^S.card := by
  simpa only [plus,show ∀ x : ℝ, 1/64*x = x/64 by intro x;ring] using
    factor (V := V) hh (1/64) S

/-- Negative tilt at the same choice of labels. -/
theorem factor_minus (S : Finset (Fin m)) :
    (independentSampleLaw (fun _ : Fin m => law V hh)).expect
      (fun ω => Real.exp (-subtotal drift S ω / 64)) = (minus hh)^S.card := by
  simpa only [minus,show ∀ x : ℝ, -1/64*x = -x/64 by intro x;ring] using
    factor (V := V) hh (-1/64) S

end Qatlib.Papers.QAOACSP16.MainResults.Holes
