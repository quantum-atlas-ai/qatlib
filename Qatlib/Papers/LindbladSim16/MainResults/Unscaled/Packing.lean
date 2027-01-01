/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.SpinPauli.Readout
public import Qatlib.Papers.LindbladSim16.MainResults.GateBound.Budget

@[expose] public section

/-!
# A gate count obstruction at unit physical time and fixed tolerance
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Unscaled

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.SchattenDiamond.DiamondNorm
open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.GateBound
open Qatlib.Papers.LindbladSim16.MainResults.SpinPauli (Wires evolution)

variable {n g : ℕ} {A : Type} [Fintype A] [DecidableEq A]

open Qatlib.Concepts.ReferenceError.RefTraceError

private theorem small_gap (n : ℕ) : accuracy n ≤ 1/128 := by
  have hp : 1 ≤ (2:ℝ)^n := one_le_pow₀ one_le_two
  rw [accuracy,div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

/-- At tolerance 1/8, two different tables require distinguishable
lists of local gates, even with a shared finite auxiliary register. -/
theorem distinct {f f' : Table n} {u v : Program (Wires n) A g}
    (h₁ : finiteDiamondNorm ((realize u).map - evolution f) ≤ ENNReal.ofReal (1/8))
    (h₂ : finiteDiamondNorm ((realize v).map - evolution f') ≤ ENNReal.ofReal (1/8))
    (h : ∀ i, (u i).describe (resolution (n+1) g) = (v i).describe (resolution (n+1) g)) :
    f = f' := by
  have ha : (0:ℝ) ≤ 1/8 := by norm_num
  have hb := (accuracy_pos (n+1)).le
  have h₃ := same_code h
  have h₄ := Circuit.diamond_triangle _ _ _ ha hb (reverse_error ha h₁) h₃
  exact SpinPauli.separated (add_nonneg (add_nonneg ha hb) ha)
    (by linarith only [small_gap (n+1)])
    (Circuit.diamond_triangle _ _ _ (add_nonneg ha hb) ha h₄ h₂)

/-- A fixed gate budget that works for every spin table has to be
exponential in the number of address bits. -/
theorem fixed (u : Table n → Program (Wires n) (Fin (2*g)) g)
    (h : ∀ f, finiteDiamondNorm ((realize (u f)).map - evolution f) ≤
      ENNReal.ofReal (1/8)) :
    2^n ≤ (548+66*(n+1))*g := by
  by_cases hg : g ≤ 2^(n+1)
  · let c (f : Table n) (i : Fin g) := (u f i).describe (resolution (n+1) g)
    have hinj : Function.Injective c := fun f f' he =>
      distinct (h f) (h f') (congrFun he)
    have hc := Fintype.card_le_of_injective _ hinj
    rw [table_count,Fintype.card_fun,Fintype.card_fin,description_count,Fintype.card_fin] at hc
    have hb := hc.trans (Nat.pow_le_pow_left (budget_power hg) g)
    rw [← pow_mul] at hb
    exact (Nat.pow_le_pow_iff_right one_lt_two).mp hb
  · rw [pow_succ] at hg
    exact (show 2^n ≤ g by omega).trans (Nat.le_mul_of_pos_left _ (by omega))

end Qatlib.Papers.LindbladSim16.MainResults.Unscaled
