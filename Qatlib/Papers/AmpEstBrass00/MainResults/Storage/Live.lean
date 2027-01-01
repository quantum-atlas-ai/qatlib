/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AmpEstBrass00.MainResults.Adaptive.Exact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Live register configurations for adaptive counting
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AmpEstBrass00.MainResults.Storage

open scoped Classical
open Real (sqrt pi)

open Real (sin)
open Qatlib.Concepts.AEMeanReadout.LocalAEBackend
open Qatlib.Concepts.AmplitudeCore.PreparedReadout
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Papers.AmpEstBrass00.MainResults.Appendix
open AmplitudeReadoutRefined BHMTTh17
open Qatlib.Papers.AmpEstBrass00.MainResults.Adaptive
open Qatlib.Papers.AmpEstBrass00.MainResults.Access
open Qatlib.Foundations.PureStateMath
variable {M : ℕ}


/-- In a measurement node either the current word is running, or its
measured label accompanies a configuration of the selected continuation.
An output node allows the entire interval from zero through N. -/
def Live (N : ℕ) : Routine → Type
  | .emit _ => Fin (N+1)
  | .measure _ m _ k => Wires m (Fin N) ⊕ (Σ i : Fin m, Live N (k i))

/-- All output labels, even on branches of probability zero, can be
stored as integers in the promised range. -/
def outputsFit (N : ℕ) : Routine → Prop
  | .emit v => 0 ≤ v ∧ v ≤ (N:ℤ)
  | .measure _ _ _ k => ∀ i, outputsFit N (k i)

/-- A common set of D distinguishable basis configurations suffices
for this decision tree, with the current location and history included. -/
def fits (N D : ℕ) (r : Routine) :=
  outputsFit N r ∧ Nonempty (Live N r ↪ Fin D)

theorem store_result {N D : ℕ} (h : N+1 ≤ D) (v : ℤ)
    (hv : 0 ≤ v) (hu : v ≤ N) : fits N D (.emit v) := by
  refine ⟨⟨hv,hu⟩,?_⟩
  rw [Live]
  exact Function.Embedding.nonempty_iff_card_le.mpr (by simpa using h)

/-- A history label followed by a code for its branch determines the
entire dependent configuration. -/
def pack {m d : ℕ} {V : Fin m → Type} (e : ∀ i, V i ↪ Fin d) :
    (Σ i, V i) ↪ Fin m × Fin d where
  toFun z := (z.1,e z.1 z.2)
  inj' := by
    rintro ⟨i,u⟩ ⟨j,v⟩ h
    change (i,e i u) = (j,e j v) at h
    obtain rfl : i = j := congrArg Prod.fst h
    have he : u = v := (e i).injective (congrArg Prod.snd h)
    rw [he]

theorem store_step {N D d m : ℕ} (neg : Bool) (hm : 2 ≤ m)
    (k : Fin m → Routine) (h : m*(2*N+d) ≤ D)
    (hk : ∀ i, fits N d (k i)) : fits N D (.measure neg m hm k) := by
  refine ⟨fun i => (hk i).1,?_⟩
  let e (i : Fin m) : Live N (k i) ↪ Fin d := Classical.choice (hk i).2
  let A := Wires m (Fin N)
  have hc : Fintype.card (A ⊕ (Fin m × Fin d)) ≤ Fintype.card (Fin D) := by
    simpa only [A,Wires,Fintype.card_sum,Fintype.card_prod,Fintype.card_bool,
      Fintype.card_fin,mul_add] using h
  obtain ⟨f⟩ := Function.Embedding.nonempty_iff_card_le.mpr hc
  rw [Live]
  exact ⟨(Function.Embedding.sumMap (Function.Embedding.refl A) (pack e)).trans f⟩

end Qatlib.Papers.AmpEstBrass00.MainResults.Storage
