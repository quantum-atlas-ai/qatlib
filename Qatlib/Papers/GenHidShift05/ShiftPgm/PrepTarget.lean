/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.GenHidShift05.ShiftPgm.OraclePreparation

/-!
# Source targets for the hidden-shift state preparation

[ChildsVanDam2007HiddenShift], fixed arXiv preprint pp. 3–4 and 11.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection (outerProduct)
open Qatlib.Foundations.QueryWordCore.Circuit
open scoped BigOperators

namespace Qatlib.Papers.GenHidShift05.ShiftPgm.PrepTarget

open OraclePreparation

/-- The physical oracle, unit-amplitude record law, and reduced mixture in Eqs. (1)–(3). -/
def PreparedMixture : Prop :=
  ∀ (M N : ℕ) (_ : NeZero M) (_ : NeZero N)
    (A : Type) (_ : AddGroup A) (_ : Fintype A) (_ : DecidableEq A)
    (s : ZMod N) (f : Address M N → A),
    (∀ (b : ℕ) (hb : b+1<M) (x : ZMod N),
      f (⟨b, by omega⟩, x) = f (⟨b+1,hb⟩, x+s)) →
    Function.Injective (fun x => f (⟨0, NeZero.pos M⟩,x)) →
    valueOracle f ∈ Matrix.unitaryGroup (Address M N × A) ℂ ∧
      Normalized (queried f) ∧
      (∀ p a, queried f (p,a) = Uniform (Fin M) p.1*Uniform (ZMod N) p.2*Ket (f p) a) ∧
      oracleDensity f = shiftDensity s ∧
      (∀ z : ZMod N, Normalized (fibre (M:=M) s z)) ∧
      (∀ z : ZMod N,
        (∑ p : Address M N, BornProb (queried f) (p, f (⟨0,NeZero.pos M⟩,z))) =
          (N:ℝ)⁻¹)

/-- The source's exact row promise gives the actual Born distribution and partial trace. -/
theorem prepared_mixture : PreparedMixture := by
  intro M N hM _ A _ _ _ s f step inj
  refine ⟨valueOracle_unitary f, queried_normalized f, queried_apply f,
    source_preparation s f step inj, fibre_normalized s, fun z => ?_⟩
  let f₀ := fun x : ZMod N => f (⟨0, hM.pos⟩,x)
  have hf : f = fun p => f₀ (offset s p) :=
    funext (source_rows hM.pos s f step)
  calc
    _ = ∑ p : Address M N, BornProb (queried (fun q => f₀ (offset s q))) (p, f₀ z) := by
      rw [← hf]
    _ = _ := fibre_probability s z f₀ inj

/-- Exact preparation query budget together with the actual independently prepared state. -/
def PreparedCopies : Prop :=
  ∀ (M N : ℕ) (_ : NeZero M) (_ : NeZero N)
    (A : Type) (_ : AddGroup A) (_ : Fintype A) (_ : DecidableEq A)
    (s : ZMod N) (f₀ : ZMod N → A), Function.Injective f₀ →
      ∀ (k : ℕ) (p q : Fin k → Address M N),
        Matrix.traceRight (outerProduct (queriedCopies (fun a : Address M N => f₀ (offset s a)) k)) p q =
          ∏ i : Fin k, shiftDensity s (p i) (q i) ∧
        (((batch (M:=M) (N:=N) (A:=A) k).map QueryCount).sum) = k

/-- Each provided product input consumes one value query per reduced copy. -/
theorem prepared_copies : PreparedCopies := by
  intro M N _ _ A _ _ _ s f₀ hinj
  exact prepare_copies s f₀ hinj

end Qatlib.Papers.GenHidShift05.ShiftPgm.PrepTarget
