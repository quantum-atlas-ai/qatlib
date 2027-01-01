/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.WongMultimark16.Search.Physical.Generator
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Inverting the diagonal part on the exceptional vertices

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

/-- The diagonal part of the shifted Hamiltonian at dimensionless rate β. -/
def potential (F : Finset (Vertex m)) (β : ℝ) : Vec m →L[ℂ] Vec m :=
  (β:ℂ) • ContinuousLinearMap.id ℂ (Vec m) - op (oracle F)

/-- The marked inverse diagonal entry at the first stage. -/
def markedWeight (β : ℝ) := (β-1)⁻¹

/-- Invert the correct energy at each end of a bridge, including a
bridge whose two endpoints are both marked. -/
def inverseEntry (F : Finset (Vertex m)) (β : ℝ) (v : Vertex m) :=
  if v ∈ F then markedWeight β else β⁻¹

/-- Inverse of the diagonal part applied to a counting vector. -/
def lifted (F : Finset (Vertex m)) (β : ℝ) (S : Finset (Vertex m)) : Vec m :=
  ∑ v ∈ S, (inverseEntry F β v:ℂ) • ket v

/-- Separating the potential does not alter the physical generator. -/
theorem shifted_split (F : Finset (Vertex m)) (γ : ℝ) (x : Vec m) :
    shifted F γ x = potential F (m*γ) x - (γ:ℂ) • op (adjacency m) x := by
  have he : potential F (m*γ) x = (((m:ℝ)*γ:ℝ):ℂ) • x - op (oracle F) x := rfl
  rw [shifted_act,he,Complex.ofReal_mul,Complex.ofReal_natCast]

/-- Coordinates of the oracle on a single vertex ket. -/
theorem oracle_ket (F : Finset (Vertex m)) (v : Vertex m) :
    op (oracle F) (ket v) = if v ∈ F then ket v else 0 := by
  ext1 u
  by_cases hu : u = v
  · subst u
    split <;> simp_all [oracle_at]
  by_cases hv : v ∈ F <;> simp [oracle_at,ket_at,hv,hu]

/-- The inverse weight cancels the offset on a marked vertex. -/
theorem weight_cancel (hb : 1 < β) : markedWeight β * (β-1) = 1 :=
  inv_mul_cancel₀ (sub_pos.mpr hb).ne'

/-- Each single-vertex term is inverted exactly. -/
theorem potential_ket (hb : 1 < β) (F : Finset (Vertex m)) (v : Vertex m) :
    potential F β ((inverseEntry F β v:ℂ) • ket v) = ket v := by
  have e : potential F β (ket v) = (β:ℂ) • ket v - op (oracle F) (ket v) := rfl
  rw [map_smul,e,oracle_ket,inverseEntry]
  by_cases hv : v ∈ F
  · rw [ite_eq_left hv,ite_eq_left hv,show (β:ℂ) • ket v - ket v = ((β:ℂ)-1) • ket v by rw [sub_smul,one_smul],← mul_smul]
    have he : (markedWeight β:ℂ) * ((β:ℂ)-1) = 1 := by exact_mod_cast weight_cancel hb
    rw [he,one_smul]
  · rw [ite_eq_right hv,ite_eq_right hv,sub_zero,← mul_smul,← Complex.ofReal_mul,
      inv_mul_cancel₀ (show β ≠ 0 by linarith),Complex.ofReal_one,one_smul]

/-- Exact inverse on any set. No disjointness hypothesis is needed. -/
theorem potential_lifted (hb : 1 < β) (F S : Finset (Vertex m)) :
    potential F β (lifted F β S) = indicator S := by
  simp only [lifted,map_sum,potential_ket hb,sum_kets]

end Qatlib.Papers.WongMultimark16.Search.Physical
