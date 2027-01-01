/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.WongMultimark16.Search.Physical.FirstFrequency
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Isolating the rate mismatch in both residual vectors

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

/-- Exact detuning coefficient in the incoming equation. -/
theorem detuning_in (hb : 1 < β) (k : ℕ) :
    firstCenter k - β*k*markedWeight β = (β-firstCenter k)*markedWeight β := by
  unfold firstCenter
  linear_combination -((k:ℝ)+1) * weight_cancel hb

/-- Exact detuning coefficient in the reverse equation. -/
theorem detuning_out (hb : 1 < β) (k : ℕ) :
    1 - k*markedWeight β = (β-firstCenter k)*markedWeight β := by
  unfold firstCenter
  linear_combination -weight_cancel hb

/-- After normalization this error carries four factors of ρ. -/
def inDefect (R : Finset (Label m)) (F : Finset (Vertex m)) (k : ℕ) (β : ℝ) :=
  (((β-firstCenter k)*markedWeight β:ℝ):ℂ) • indicator (rows R) +
    ((β*markedWeight β:ℝ):ℂ) • (indicator F - indicator (reverseSet F)) +
    (firstCenter k:ℂ) • (outgoing R F β - indicator (rows R))

/-- The part of the reverse residual not multiplied by the large row state. -/
def remainder (R : Finset (Label m)) (F : Finset (Vertex m)) (k : ℕ) (β : ℝ) :=
  (ρ m:ℂ)^2 •
    ((β:ℂ) • (indicator (back R) - op (adjacency m) (correction R F β)) +
     (((firstCenter k - β)*R.card:ℝ):ℂ) • whole m +
     ((firstCenter k * R.card * markedWeight β:ℝ):ℂ) • indicator F)

/-- After normalization this error carries only three factors of ρ. -/
def outDefect (R : Finset (Label m)) (F : Finset (Vertex m)) (k : ℕ) (β : ℝ) :=
  ((β*(β-firstCenter k)*markedWeight β:ℝ):ℂ) • indicator (rows R) + remainder R F k β

/-- Exact first defect in the original vertex space. -/
theorem Layout.first_equation (h : Layout R F k) (hm : 0 < m) (hp : 0 < R.card)
    (hb : 1 < β) (he : (m:ℝ)*γ = β) :
    shifted F γ (initialMode F β) + (firstCoupling m R.card k:ℂ) • rowMode R F β =
      (ρ m:ℂ)^4 • inDefect R F k β := by
  rw [initialMode,rowMode,map_smul,h.incoming_eq hb he,← mul_smul (firstCoupling m R.card k:ℂ),
    first_scale hp,rate_eq hm he,inDefect,← detuning_in hb k]
  push_cast
  module

/-- The only possible leading reverse defect is proportional to the
dimensionless rate mismatch times the square root of the clique size. -/
theorem Layout.return_equation (h : Layout R F k) (hm : 0 < m)
    (hb : 1 < β) (he : (m:ℝ)*γ = β) :
    shifted F γ (rowMode R F β) + (firstCoupling m R.card k:ℂ) • initialMode F β =
      ((ρ R.card:ℂ)*(ρ m:ℂ)^3) • outDefect R F k β := by
  rw [initialMode,rowMode,map_smul,h.outgoing_eq hm hb he,
    ← mul_smul (firstCoupling m R.card k:ℂ),return_scale,rate_eq hm he,
    outDefect,remainder,incoming,mul_assoc β,← detuning_out hb k]
  push_cast
  module

end Qatlib.Papers.WongMultimark16.Search.Physical
