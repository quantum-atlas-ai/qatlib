/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.OneStep.Spin
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The four terms after conjugating an edge through one mixer

Two unchanged sites, two single flips and a double flip give exactly
four amplitudes. The formula acts on the whole register.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults

open Qatlib.Papers.QAOADepthCut22.MainResults.Circuit
open Matrix
open Qatlib.Papers.QAOADepthCut22.MainResults

variable {V : Type} [DecidableEq V] [Fintype V] {u v : V}

namespace OneStep


open Definitions

private theorem distribute (u v : V) (β : ℝ) :
    pull (evolve β (mixer V)) (bitZ u * bitZ v) =
      pull (evolve β (mixer V)) (bitZ u) * pull (evolve β (mixer V)) (bitZ v) := by
  let U := evolve β (mixer V)
  have h : U * Uᴴ = 1 := (evolve_unitary β mixer_hermitian).2
  change pull U _ = pull U _ * pull U _
  unfold pull
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc U Uᴴ, h, Matrix.one_mul]

/-- Four contributions in Eq. (13) after pulling the marked parity
through the full one-layer mixer. -/
theorem parity_action (h : u ≠ v) (β : ℝ) (y : (V → Bool) → ℂ) (x : V → Bool) :
    (pull (evolve β (mixer V)) (driver (fun z => parity z s(u,v))) *ᵥ y) x =
      (sgn (x u) (x v) : ℂ) *
        ((Real.cos (2*β) : ℂ)^2 * y x -
          Complex.I * Real.cos (2*β) * Real.sin (2*β) *
            (y (toggle u x) + y (toggle v x)) -
          (Real.sin (2*β) : ℂ)^2 * y (toggle v (toggle u x))) := by
  rw [parity_driver,distribute,← Matrix.mulVec_mulVec,spin_action,spin_action,spin_action,
    show toggle u x v = x v by simp [toggle,h.symm],← Hyper.pair_spin,Complex.ofReal_mul]
  ring_nf
  rw [Complex.I_sq]
  ring

end OneStep

end Qatlib.Papers.QAOAOrig14.MainResults
