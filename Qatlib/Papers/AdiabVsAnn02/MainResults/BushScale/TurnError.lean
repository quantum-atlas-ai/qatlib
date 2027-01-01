/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale.TerminalLine
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Norm control of the terminal root state up to a phase
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale

open Real Coherent Tunneling Matrix Finset BushGap Critical
variable {n i j k : ℕ} {s t u v : ℝ}

open Filter
open scoped Topology
variable {l : Filter ℕ} {U : Ultrafilter ℕ} {a b r h d z ε δ : ℝ}
  {S : ℕ → ℝ} {I J : ℕ → ℕ}
variable {w y : ℝ}
variable {m p q : ℕ} {M E L g : ℝ} {b₀ c₀ : Fin 2}

open StrongField (coupling localCost coupling_nonneg form edge_half)
variable {x y c : ℝ} {f v : Site n → ℝ} {z₀ : Fin (n+1)}
  {A B D E F G H : ℕ → ℝ}

/-- Error from the ordinary-spin width and a chosen reference direction. -/
def turnError (n : ℕ) (s r : ℝ) :=
  √(16*residual n s+2*(turnRatio s (driverScale n s)-r)^2)

/-- Projection onto the true-root coordinate remains accurate if the
reference direction is moved by a bounded amount. -/
theorem change_direction (h : x^2+y^2 ≤ 1) (a r : ℝ) :
    1-(x^2+y^2)+(y-r*x)^2 ≤ 2*(1-(x^2+y^2)+(y-a*x)^2)+2*(a-r)^2 := by
  have hx : x^2 ≤ 1 := (le_add_of_nonneg_right (sq_nonneg _)).trans h
  linarith only [h,sq_nonneg (y-a*x-(a-r)*x),mul_le_of_le_one_right (sq_nonneg (a-r)) hx]

/-- A normalized real ground vector lies close to a scalar multiple of
the prescribed terminal root line. -/
theorem ground_line (hs : s ∈ Set.Icc (1/2:ℝ) 1) (hd : residual n s ≤ 1/16)
    (hv : Ground (bushHLam n 1 s) v) (r : ℝ) :
    ∃ c : ℂ, ‖ket v-c • lineState n r‖ ≤ turnError n s r := by
  refine ⟨((v (0,Fin.last n)*rootNorm r:ℝ):ℂ),?_⟩
  apply le_sqrt_of_sq_le
  rw [line_distance hv.1]
  have hh := row_le hv.1 (Fin.last n)
  have he := ground_loss hs hd hv
  unfold rowMass at *
  linarith only [change_direction hh (turnRatio s (driverScale n s)) r,he]

/-- Replace the scalar by a phase, preserving the same order of accuracy. -/
theorem ground_phase (hs : s ∈ Set.Icc (1/2:ℝ) 1) (hd : residual n s ≤ 1/16)
    (hv : Ground (bushHLam n 1 s) v) (he : turnError n s r < 1) :
    ∃ a : ℂ, ‖a‖ = 1 ∧ ‖ket v-a • lineState n r‖ ≤ 2*turnError n s r := by
  obtain ⟨c,hc⟩ := ground_line hs hd hv r
  exact phase (ket_unit hv.1) (line_unit n r) he hc

/-- Lift the normalized terminal direction to the space of all bit strings. -/
def finalState (n : ℕ) (r : ℝ) := expand n (lineState n r)

/-- Normalization holds on the full bit space. -/
theorem final_unit (n : ℕ) (r : ℝ) : ‖finalState n r‖ = 1 := by
  rw [finalState,expand_norm,line_unit]

/-- The only ordinary string contributing to this full state is the
all-true string. The two amplitudes occur in the specified ratio. -/
theorem final_amplitude (c : Fin 2) (w : Annealing.Bits n) (r : ℝ) :
    finalState n r (c,w) =
      if w = fun _ => true then
        ((if c = 0 then 1/rootNorm r else r/rootNorm r:ℝ):ℂ) else 0 := by
  rw [finalState,expand_apply,WeightSector.embed_apply]
  by_cases hw : w = fun _ => true
  · subst w
    simp [all_index,slice,lineState,ket,endVector]
  have he : WeightSector.index w ≠ Fin.last n := by
    intro he
    have hh : hammingWeight w = n := congrArg Fin.val he
    have hv : (0,w) = solution n := (solution_iff (0,w)).mp (by simp [clause,bushCost,hh])
    exact hw (congrArg Prod.snd hv)
  simp [slice,lineState,ket,endVector,hw,he]

end Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale
