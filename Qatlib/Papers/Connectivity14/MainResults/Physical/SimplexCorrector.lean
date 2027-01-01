/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.Connectivity14.MainResults.Physical.SimplexCritical
public import Qatlib.Papers.Connectivity14.MainResults.Physical.SimplexFlat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# First-stage trial modes on the full vertex set

We work with the physical search Hamiltonians of [MeyerWong2015].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.Connectivity14.MainResults.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {n m k : ℕ} {x y t s a b c h d g E r δ ε γ : ℝ}
variable {A H B : Matrix ι ι ℂ} {u v w : EuclideanSpace ℂ ι}

namespace Simplex

variable {i j l o p q : Label m} {u v w z : Vertex m}

/-- Coefficient cancelling the mismatch at the marked vertex to first order. -/
def coeff (c : ℝ) := 4*c-2

/-- Trial input. The marked correction cancels the leading oracle residual. -/
def source (u : Vertex m) := flat m + (ρ m:ℂ)^2 • ket u

/-- Trial output, including a column correction and the reversed vertex. -/
def destination (u : Vertex m) (c : ℝ) :=
  club u.1 + (ρ m:ℂ) • ket u + (ρ m:ℂ)^2 • column u.1 +
    (ρ m:ℂ)^3 • ket (flip u) + ((coeff c:ℂ)*(ρ m:ℂ)^3) • ket u

/-- Output of the centered matrix on the corrected starting state. -/
theorem source_action (hm : 0 < m) (u : Vertex m) (c : ℝ) :
    centered u ((m:ℝ)/2+c) (source u) =
      (ρ m:ℂ) • club u.1 + (ρ m:ℂ)^2 • (((2*c-1:ℝ):ℂ) • ket u + ket (flip u)) := by
  have hz : ((m:ℂ)*(ρ m:ℂ)^2-1) • ((ρ m:ℂ) • club u.1) = 0 := by
    rw [rho_complex hm,sub_self,zero_smul]
  rw [source,map_add,map_smul,center_flat,center_ket hm]
  rw [← add_zero ((ρ m:ℂ) • club u.1 + _),← hz]
  push_cast
  module

/-- Leading bounded vector remaining after the output cancellation. -/
def correction (u : Vertex m) (c : ℝ) :=
  club u.2.val - column u.1 + (coeff c:ℂ) • club u.1

/-- Higher-order remainder supported only at the two endpoints of the
inter-clique edge containing the mark. -/
def remainder (u : Vertex m) (c : ℝ) :=
  ((1+coeff c*(c-1):ℝ):ℂ) • ket u + ((coeff c-1:ℝ):ℂ) • ket (flip u)

/-- Terms multiplied by the identically zero factor Mρ²−1. -/
def cancelled (u : Vertex m) (c : ℝ) :=
  (1+(coeff c:ℂ)*(ρ m:ℂ)^2) • club u.1 - column u.1 -
    ((coeff c:ℂ)/2*ρ m) • ket u - (ρ m:ℂ) • ket (flip u) +
    (ρ m:ℂ)^2 • club u.2.val + (ρ m:ℂ) • flat m

/-- Output of the centered matrix on the corrected destination. All
order-ρ errors outside the exchange term cancel, including for the
supplemental rate. -/
theorem destination_action (hm : 0 < m) (u : Vertex m) (c : ℝ) :
    centered u ((m:ℝ)/2+c) (destination u c) =
      (ρ m:ℂ) • flat m + (ρ m:ℂ)^2 • correction u c + (ρ m:ℂ)^3 • remainder u c := by
  have hz : ((m:ℂ)*(ρ m:ℂ)^2-1) • cancelled u c = 0 := by
    rw [rho_complex hm,sub_self,zero_smul]
  rw [← add_zero ((ρ m:ℂ) • flat m + _ + _),← hz]
  simp only [destination,map_add,map_smul,center_club,center_ket hm,center_column hm,
    center_flip hm,correction,remainder,cancelled,coeff]
  push_cast
  module

end Simplex

end Qatlib.Papers.Connectivity14.MainResults.Physical
