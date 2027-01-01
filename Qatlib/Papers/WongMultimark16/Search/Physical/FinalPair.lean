/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.WongMultimark16.Search.Physical.Scales
public import Qatlib.Papers.WongMultimark16.Search.Physical.Transfer
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Second-stage coupling, including reverse marked edges

We analyze the continuous-time search of [WongMultimark2016] in the full vertex space.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.WongMultimark16.Search.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
open Qatlib.Papers.Connectivity14.MainResults.Physical.Simplex
variable {m p k : ℕ} {R : Finset (Label m)} {F : Finset (Vertex m)}
variable {a b c t γ δ ε β : ℝ} {i : Label m} {v : Vertex m} {x y : Vec m}

/-- The ratio of the row and marked amplitudes is the exact exchange
frequency. -/
theorem Layout.last_ratio (h : Layout R F k) (hk : 0 < k) :
    lastCoupling m k * ρ F.card = ρ (rows R).card := by
  rw [lastCoupling,h.count,rows_card,rho_product,rho_product]
  calc
    _ = (Real.sqrt k * ρ k) * (ρ R.card * ρ m) := by ring
    _ = _ := by rw [sqrt_rho hk,one_mul]

/-- The reverse coupling from a marked vertex carries its full row. -/
theorem Layout.return_ratio (h : Layout R F k) (hm : 0 < m) :
    ρ F.card * k = (m:ℝ) * lastCoupling m k * ρ (rows R).card := by
  rw [lastCoupling,h.count,rows_card,rho_product,rho_product]
  calc
    _ = ρ R.card * (k*ρ k) := by ring
    _ = ((m:ℝ) * (ρ m)^2) * (Real.sqrt k * ρ R.card) := by rw [size_rho,rho_square hm];ring
    _ = _ := by ring

/-- Only a bridge mismatch remains in the first normalized equation. -/
theorem Layout.last_rows (h : Layout R F k) (hk : 0 < k) (γ : ℝ) :
    shifted F γ (uniform (rows R)) + (lastCoupling m k:ℂ) • uniform F =
      (γ:ℂ) • (uniform (rows R) - uniform (back R)) := by
  have hr : (lastCoupling m k:ℂ)*ρ F.card = ρ (rows R).card := by
    exact_mod_cast h.last_ratio hk
  simp only [uniform,map_smul,from_rows h.subset,← mul_smul,hr,
    show (back R).card = (rows R).card by rw [back_card,rows_card]]
  module

/-- The exact normalized equation separates the common rate error
from the reverse bridge correction. -/
theorem Layout.last_marks (h : Layout R F k) (hm : 0 < m) (γ : ℝ) :
    shifted F γ (uniform F) + (lastCoupling m k:ℂ) • uniform (rows R) =
      (γ:ℂ) • (uniform F - uniform (reverseSet F)) +
      (((m:ℝ)*γ-1:ℝ):ℂ) • (uniform F - (lastCoupling m k:ℂ) • uniform (rows R)) := by
  have he : (ρ F.card:ℂ) • ((k:ℂ) • indicator (rows R)) =
      ((m:ℂ)*lastCoupling m k) • uniform (rows R) := by
    rw [uniform,← mul_smul,← mul_smul]
    congr 1
    exact_mod_cast h.return_ratio hm
  rw [uniform,map_smul,h.from_marks]
  rw [smul_add,smul_comm (_ : ℂ) (γ:ℂ),smul_sub,he]
  simp only [uniform,reverse_card]
  push_cast
  module

/-- Norm of a normalized active-row state and its opposite columns. -/
theorem row_norms (hm : 0 < m) (hp : 0 < R.card) :
    ‖uniform (rows R)‖ = 1 ∧ ‖uniform (back R)‖ = 1 := by
  exact ⟨uniform_norm (by rw [rows_card]; positivity),
    uniform_norm (by rw [back_card]; positivity)⟩

/-- Both normalized marked supports have norm one. -/
theorem Layout.mark_norms (h : Layout R F k) (hk : 0 < k) (hp : 0 < R.card) :
    ‖uniform F‖ = 1 ∧ ‖uniform (reverseSet F)‖ = 1 := by
  exact ⟨uniform_norm (by rw [h.count]; positivity),
    uniform_norm (by rw [reverse_card,h.count]; positivity)⟩

end Qatlib.Papers.WongMultimark16.Search.Physical
