/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.ChainDepth.Excitation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Ordered propagation along the chain

We use the ordered product convention in Eq. (1) of [ProdFormSpec21].
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.ChainDepth

open Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.TrotterFormula.LieStrang
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder InnerProductSpace

open PhaseCircuit

variable {D n w m r L : ℕ}
variable {σ : Fin D ≃ (Fin (n+1) → Bool)}
variable {i k : Fin n} {j q : Fin (n+1)} {x y : Fin D}
variable {us vs : List (Fin n)} {gs : List (List (Fin n))}
variable {v u : Fin D → ℂ} {A B : Matrix (Fin D) (Fin D) ℂ}
variable {t a E : ℝ}

/-- The physical list is multiplied in reverse chronological order.
Here r counts the first r edges, starting at the left endpoint. -/
def prefixEdges (n r : ℕ) (hr : r ≤ n) : List (Fin n) :=
  ((List.finRange r).map (Fin.castLE hr)).reverse

/-- The next active pulse multiplies on the left. -/
theorem prefix_succ (hr : r+1 ≤ n) :
    prefixEdges n (r+1) hr =
      (⟨r, hr⟩ : Fin n) :: prefixEdges n r (by omega) := by
  rw [prefixEdges, List.finRange_succ_last, List.map_append, List.reverse_append,
    List.map_map]
  rfl

/-- The ordered chain has a nonzero end-to-end transition at every positive
time less than π. Its exact modulus is a power of the single-bond sine. -/
theorem prefix_amplitude (σ : Fin D ≃ (Fin (n+1) → Bool)) (hr : r ≤ n)
    (ht : 0 < t) (hu : t < Real.pi) :
    let v := productStep t ((prefixEdges n r hr).map (bond σ)) *ᵥ basis (point σ 0)
    Front σ r v ∧ ‖v (point σ ⟨r, by omega⟩)‖ = Real.sin t ^ r := by
  induction r with
  | zero =>
    have hb : ‖basis (point σ 0) (point σ 0)‖ = Real.sin t ^ 0 := by simp [basis]
    simpa [prefixEdges, productStep] using And.intro (initial_front σ) hb
  | succ r ih =>
    let i : Fin n := ⟨r,hr⟩
    rw [prefix_succ hr]
    let v := productStep t ((prefixEdges n r (by omega)).map (bond σ)) *ᵥ basis (point σ 0)
    obtain ⟨hf, hl⟩ := ih (by omega)
    change Front σ r v at hf
    change ‖v (point σ i.castSucc)‖ = _ at hl
    dsimp only
    rw [show productStep t (List.map (bond σ)
      (i :: prefixEdges n r (by omega))) =
        HamiltonianEvolution (bond σ i) t * productStep t
          ((prefixEdges n r (by omega)).map (bond σ)) from rfl, ← mulVec_mulVec]
    refine ⟨single_front i t hf, ?_⟩
    change ‖(HamiltonianEvolution (bond σ i) t *ᵥ v) (point σ i.succ)‖ = _
    rw [advance_norm σ i ht hu (hf i.succ (by simp [i])), point_swap, exchange,
      Equiv.swap_apply_right, hl, pow_succ']

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.ChainDepth
