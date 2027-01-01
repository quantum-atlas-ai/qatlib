/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Hermite.Axis
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# An auxiliary finite spin with the same quartic continuum scale
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Hermite

open Real

open Critical BushGap Finset Filter Oscillator
open scoped Topology

variable {n i j k l m p : ℕ} {s a b h u v x y z α β d r e ε δ σ τ : ℝ}
variable {f g c : ℕ → ℝ} {q : Bool} {E L μ T K R : ℝ} {D : Grid}

/-- The square root of the number of sites. -/
def radius (n : ℕ) := √(N n)

/-- The coordinate before multiplying by the chosen width. -/
def node (n i : ℕ) := (2*(i:ℝ)-n)/radius n

/-- Physical oscillator coordinate of a site on the auxiliary spin. -/
def location (n : ℕ) (σ : ℝ) (i : ℕ) := σ*node n i

/-- Mesh on the auxiliary spin. -/
def spacing (n : ℕ) (σ : ℝ) := 2*σ/radius n

/-- Multiplier of the ordered harmonic ladder. -/
def slope (σ : ℝ) := kineticRate/(2*σ^2)

/-- Nonnegative finite correction at a node, in units of the harmonic multiplier. -/
def error (n i : ℕ) := N n*(1-2*span (pos n i))^2/2+2*Critical.deficit n i

/-- Auxiliary finite spin potential before adding back the common scalar shift. -/
def field (n : ℕ) (σ a : ℝ) (i : ℕ) :=
  quartic a (location n σ i)+slope σ*error n i

/-- Transverse energy on the auxiliary spin. -/
def kinetic (n : ℕ) (σ : ℝ) (f : ℕ → ℝ) :=
  ∑ i ∈ range n, slope σ*Coherent.edge n i*(f (i+1)-f i)^2

/-- Quadratic form of the auxiliary spin, before rotation. -/
def cost (n : ℕ) (σ a : ℝ) (f : ℕ → ℝ) :=
  weighted n (field n σ a) f+kinetic n σ f

/-- Positive square root on every finite chain. -/
theorem radius_pos (n : ℕ) : 0 < radius n := sqrt_pos.mpr (size_pos n)

/-- Radius normalization. -/
theorem radius_sq (n : ℕ) : radius n^2 = N n := sq_sqrt (size_pos n).le

/-- Positive physical oscillator mesh. -/
theorem spacing_pos (n : ℕ) (hs : 0 < σ) : 0 < spacing n σ :=
  div_pos (by positivity) (radius_pos _)

/-- The oscillator scaling does not reverse the spectral order. -/
theorem slope_pos (hs : 0 < σ) : 0 < slope σ := div_pos kinetic_pos (by positivity)

/-- Exact coordinate shift on the finite chain. -/
theorem location_add (n i j : ℕ) (σ : ℝ) :
    location n σ (i+j) = location n σ i+j*spacing n σ := by
  rw [location,location,node,node,spacing,Nat.cast_add]
  ring

/-- Strict monotonicity along all lattice indices. -/
theorem location_strict (n : ℕ) (hs : 0 < σ) : StrictMono (location n σ) := by
  apply strictMono_nat_of_lt_succ
  intro i
  rw [location_add,Nat.cast_one,one_mul]
  exact lt_add_of_pos_right _ (spacing_pos n hs)

/-- Coordinates expressed using the same midpoint as in the physical bush analysis. -/
theorem midpoint (n i : ℕ) : node n i = radius n*(1-2*pos n i) := by
  rw [node,div_eq_iff (radius_pos _).ne',
    show radius n*(1-2*pos n i)*radius n = radius n^2*(1-2*pos n i) by ring,
    radius_sq,pos]
  have ht := size_pos n
  rw [mul_sub,mul_one,mul_left_comm,mul_div_cancel₀ _ ht.ne',N]
  ring

/-- A direct formula for the finite correction after removing the quadratic well. -/
theorem error_eq (hi : i ≤ n) :
    error n i = N n-prevEdge n i-Coherent.edge n i-node n i^2/2 := by
  have hh := span_sq (Set.Ioo_subset_Icc_self (pos_range hi))
  rw [error,Critical.deficit,Critical.middle,midpoint,mul_pow,radius_sq]
  linarith only [congrArg (N n * ·) hh]

/-- The finite correction is positive semidefinite at the level of each site. -/
theorem error_nonneg (hn : 1 ≤ n) (hi : i ≤ n) : 0 ≤ error n i :=
  add_nonneg (div_nonneg (mul_nonneg (size_pos _).le (sq_nonneg _)) zero_le_two)
    (mul_nonneg zero_le_two (deficit_small hn hi).1)

end Qatlib.Papers.AdiabVsAnn02.MainResults.Hermite
