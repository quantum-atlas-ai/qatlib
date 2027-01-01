/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Critical.Gap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exact matrix action on weight-localized reference vectors
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale

open Real Coherent Tunneling Matrix Finset BushGap Critical
variable {n i j k : ℕ} {s t u v : ℝ}

open Filter
open scoped Topology
variable {l : Filter ℕ} {U : Ultrafilter ℕ} {a b r h d z p ε δ : ℝ}
  {S : ℕ → ℝ} {I J : ℕ → ℕ}
variable {w y : ℝ}
variable {m p q : ℕ} {M E L g : ℝ} {b₀ c₀ : Fin 2}
variable {X Y : Shape} {x y₀ : Site n → ℝ}

open StrongField (clip)

/-- Multiply a scalar envelope by the moving two-spin reference. -/
def trial (n : ℕ) (s : ℝ) (f : ℕ → ℝ) (z : Site n) :=
  axis n z.2 s z.1*f z.2

/-- Raw action on any extended amplitude vector. -/
theorem matrix_action (X : Shape) (s : ℝ) (b : Fin 2) (hi : i ≤ n) :
    (bushHLam n 1 s *ᵥ Critical.restrict n X) (b,⟨i,by omega⟩) = toll n i s b*X b i-
      (rootHop n s*X b.rev i+drive s*(prevEdge n i*X b (i-1)+edge n i*X b (i+1))) := by
  simp only [bushHLam,bushHP,add_mulVec,smul_mulVec,mulVec_diagonal,Pi.add_apply,
    Pi.smul_apply,smul_eq_mul,driver_apply,unitDriver,sub_mulVec,one_mulVec,Pi.sub_apply]
  rw [show branch (Critical.restrict n X) b = clip n (X b) from rfl]
  have he := spin_row hi (X b)
  unfold Critical.restrict toll localBase rootHop drive N strength
  simp only [clip,bushCost,decide_eq_true_eq]
  linarith only [he,congrArg (fun w => s*w) he]

/-- Each local action reduces to a potential and two scalar differences. -/
theorem trial_action (hs : s < 1) (b : Fin 2) (hi : i ≤ n) (f : ℕ → ℝ) :
    (bushHLam n 1 s *ᵥ trial n s f) (b,⟨i,by omega⟩) =
      axis n i s b*(site n i s b*f i+leftHop n i s b*(f i-f (i-1))+
        rightHop n i s b*(f i-f (i+1))) := by
  let F : Shape := fun b i => axis n i s b*f i
  have hf (k : ℕ) : Critical.amplitude n s F b k = f k :=
    mul_div_cancel_left₀ _ (axis_pos n k hs b).ne'
  have hl := left_action n i hs F b
  have hr := right_action n i hs F b
  rw [hf] at hl hr
  rw [show trial n s f = Critical.restrict n F from rfl,matrix_action F s b hi,site]
  unfold F at *
  linarith only [hl,hr,congrArg (fun a => f i*a) (block_action n i hs b)]

/-- Multiplication by the reference alone turns the row into its scalar potential. -/
theorem reference_action (n : ℕ) (hs : s < 1) :
    bushHLam n 1 s *ᵥ trial n s (fun _ => 1) =
      (fun z => site n z.2 s z.1 * trial n s (fun _ => 1) z) := by
  funext ⟨b,i⟩
  have hi := Nat.le_of_lt_succ i.isLt
  rw [trial_action hs b hi]
  simp [trial,mul_comm]

end Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale
