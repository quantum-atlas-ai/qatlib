/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.WongMultimark16.Search.Physical.RateWindow
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Figure 6b with the extra mark anywhere outside a full clique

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

/-- A completely marked clique and one additional accepted vertex. -/
def packed (i : Label m) (v : Vertex m) := insert v (rows {i})

/-- The size of the marked event in Figure 6b. -/
theorem packed_card (hv : v.1 ≠ i) : (packed i v).card = m+1 := by
  have he : v ∉ rows {i} := by simpa [in_rows]
  simp [packed,he,rows_card]

/-- The uniform clique state lies in the marked subspace. -/
theorem packed_club (i : Label m) (v : Vertex m) :
    op (oracle (packed i v)) (club i) = club i := by
  ext1 u
  by_cases h : u.1 = i <;> simp [oracle_at,packed,club_at,in_rows,h]

/-- The total probability of success on the uniform clique state. -/
theorem packed_certain (hm : 0 < m) (i : Label m) (v : Vertex m) :
    chance (packed i v) (club i) = 1 := by
  rw [chance_eq,packed_club,club_norm hm,one_pow]

/-- Leading and subleading components of the marked part of the input. -/
theorem packed_flat (hv : v.1 ≠ i) :
    op (oracle (packed i v)) (flat m) =
      (ρ m:ℂ) • club i + (ρ m:ℂ)^2 • ket v := by
  ext1 u
  by_cases he : u = v
  · subst u
    simp [oracle_at,packed,flat_at,club_at,ket_at,hv]
  by_cases hu : u.1 = i <;>
    simp [oracle_at,packed,flat_at,club_at,ket_at,he,in_rows,hu,sq]

/-- First correction to the state concentrated on the full clique. -/
def fullMode (i : Label m) := club i + (ρ m:ℂ)^2 • column i

/-- Exact initial equation at every rate. The extra mark costs a single ket. -/
theorem full_flat (hv : v.1 ≠ i) (γ : ℝ) :
    shifted (packed i v) γ (flat m) + (ρ m:ℂ) • fullMode i =
      (ρ m:ℂ)^2 • ((ρ m:ℂ) • column i - ket v) := by
  rw [shifted_act,packed_flat hv,flat_action,fullMode]
  module

/-- The reverse equation cancels the large bridge contribution.
The detuning here is γ−1, once the energy −Mγ has been removed. -/
theorem full_return (hm : 0 < m) (i : Label m) (v : Vertex m) (γ : ℝ) :
    shifted (packed i v) γ (fullMode i) + (ρ m:ℂ) • flat m =
      ((γ-1:ℝ):ℂ) • (club i - (ρ m:ℂ) • flat m) +
      (ρ m:ℂ)^2 • ((γ:ℂ) • column i - op (oracle (packed i v)) (column i)) := by
  have ht : (ρ m:ℂ)^2 • (((m:ℂ)*ρ m) • flat m) = (ρ m:ℂ) • flat m := by
    rw [← mul_smul,mul_comm (_^2),mul_right_comm,rho_complex hm,one_mul]
  rw [fullMode,map_add,map_smul,shifted_act,packed_club,club_action,shifted_act,
    column_action hm,smul_sub (_^2),smul_comm (_^2) (γ:ℂ),smul_sub (_^2),smul_sub (_^2),ht]
  have hz : (ρ m:ℂ)^2 • (((m:ℂ)*γ) • column i) = (γ:ℂ) • column i := by
    rw [← mul_smul,mul_comm (_^2),mul_right_comm,rho_complex hm,one_mul]
  rw [hz]
  push_cast
  module

end Qatlib.Papers.WongMultimark16.Search.Physical
