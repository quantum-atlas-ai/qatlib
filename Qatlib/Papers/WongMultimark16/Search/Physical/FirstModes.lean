/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.WongMultimark16.Search.Physical.BridgeCorrection
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exact first-stage equations before normalization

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

/-- Unnormalized input mode, including its component on the marked vertices. -/
def incoming (F : Finset (Vertex m)) (β : ℝ) :=
  whole m + (markedWeight β:ℂ) • indicator F

/-- Unnormalized mode on the active rows with the first bridge correction. -/
def outgoing (R : Finset (Label m)) (F : Finset (Vertex m)) (β : ℝ) :=
  indicator (rows R) + (markedWeight β:ℂ) • indicator F +
  (ρ m:ℂ)^2 • (indicator (back R) + correction R F β)

/-- A useful identity when the physical rate is supplied directly. -/
theorem rate_eq (hm : 0 < m) (he : (m:ℝ)*γ = β) :
    (γ:ℂ) = (ρ m:ℂ)^2 * β := by
  rw [← he,Complex.ofReal_mul,Complex.ofReal_natCast,← mul_assoc,mul_comm (_^2),
    rho_complex hm,one_mul]

/-- The leading marked potential cancels even for a detuned first pulse. -/
theorem Layout.incoming_eq (h : Layout R F k) (hb : 1 < β) (he : (m:ℝ)*γ = β) :
    shifted F γ (incoming F β) = ((γ:ℂ)*markedWeight β) •
      (indicator F - indicator (reverseSet F) - (k:ℂ) • indicator (rows R)) := by
  have e : (markedWeight β:ℂ) * ((m:ℂ)*γ-1) = 1 := by
    have h₀ : (m:ℂ)*γ = β := by exact_mod_cast he
    rw [h₀]
    exact_mod_cast weight_cancel hb
  rw [incoming,map_add,from_whole,map_smul,h.from_marks,smul_add,← mul_smul,e]
  module

/-- The corrected opposite columns cancel all exceptional endpoints
and leave the uniform-state term and a small free adjacency defect. -/
theorem bridge_eq (hm : 0 < m) (hb : 1 < β) (he : (m:ℝ)*γ = β)
    (R : Finset (Label m)) (F : Finset (Vertex m)) :
    shifted F γ ((ρ m:ℂ)^2 • (indicator (back R) + correction R F β)) =
      (γ:ℂ) • indicator (back R) -
      ((γ:ℂ)*markedWeight β) • (indicator F - indicator (reverseSet F)) +
      ((γ:ℂ)*(ρ m:ℂ)^2) • (indicator (back R) - (R.card:ℂ) • whole m -
        op (adjacency m) (correction R F β)) := by
  have hc : (m:ℂ)*γ = β := by exact_mod_cast he
  rw [map_smul,map_add,from_back,correction_shift hb he,Complex.ofReal_mul]
  have ha : (γ:ℂ)*((m:ℂ)+1) = (β:ℂ)+γ := by rw [mul_add,mul_one,mul_comm,hc]
  rw [smul_sub (γ:ℂ),← mul_smul,ha,rate_eq hm he]
  module

/-- The reverse equation holds for all five configurations simultaneously. -/
theorem Layout.outgoing_eq (h : Layout R F k) (hm : 0 < m) (hb : 1 < β) (he : (m:ℝ)*γ = β) :
    shifted F γ (outgoing R F β) =
      ((γ:ℂ)*(1-k*markedWeight β)) • indicator (rows R) +
      ((γ:ℂ)*(ρ m:ℂ)^2) • (indicator (back R) - (R.card:ℂ) • whole m -
        op (adjacency m) (correction R F β)) := by
  have ht : outgoing R F β =
      (indicator (rows R) + incoming F β - whole m) +
        (ρ m:ℂ)^2 • (indicator (back R) + correction R F β) := by
    unfold outgoing incoming
    abel
  rw [ht,map_add,map_sub,map_add,from_rows h.subset,h.incoming_eq hb he,from_whole,
    bridge_eq hm hb he]
  module

end Qatlib.Papers.WongMultimark16.Search.Physical
