/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.NetworkTimes
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Normalized states outside two or three vertices

We study the Hamiltonian and search guarantees of [ChakrabortyEtAl2016].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.SpatialWalk15.MainResults.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
open MeasureTheory SimpleGraph
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {n k r m : ℕ} {p : unitInterval}
variable {H A B : Matrix V V ℂ} {M : Matrix V V ℝ} {s w x y z u v : EuclideanSpace ℂ V}
variable {a b c d t ε δ η σ : ℝ}

variable {G : SimpleGraph V} [DecidableRel G.Adj]

variable {l i j : V} {D : Finset V}

/-- Equal amplitude on the complement of a specified set of sites. -/
def fieldState (D : Finset V) (a : ℝ) := (a:ℂ) • ∑ i ∈ Dᶜ, ket i

/-- The normalized central direction when the complement is nonempty. -/
def outside (D : Finset V) := fieldState D (ρ Dᶜ.card)

/-- Every retained vertex has exactly the same amplitude. -/
theorem field_at (D : Finset V) (a : ℝ) (i : V) :
    fieldState D a i = if i ∈ D then 0 else (a:ℂ) := by
  rw [← read_ket,fieldState,inner_smul_right,inner_sum]
  simp only [read_ket,ket_at,Finset.sum_ite_eq,Finset.mem_compl]
  split <;> simp_all

/-- The squared norm counts retained sites, with no asymptotic step. -/
theorem field_norm (D : Finset V) (a : ℝ) :
    ‖fieldState D a‖^2 = (Dᶜ.card:ℝ)*a^2 := by
  rw [EuclideanSpace.norm_sq_eq]
  have he (i : V) : ‖fieldState D a i‖^2 = if i ∈ Dᶜ then a^2 else 0 := by
    by_cases h : i ∈ D <;> simp [field_at,h,Complex.norm_real]
  simp_rw [he]
  rw [← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,
    Finset.sum_const,nsmul_eq_mul]

/-- Unit norm of the corrected direction. -/
theorem outside_norm (h : 0 < Dᶜ.card) : ‖outside D‖ = 1 := by
  have he : ‖outside D‖^2 = 1 := by
    rw [outside,field_norm,rho_sq]
    field_simp
  nlinarith [norm_nonneg (outside D)]

/-- Orthogonality to each deleted site. -/
theorem outside_zero (hi : i ∈ D) : outside D i = 0 := by
  rw [outside,field_at,ite_eq_left hi]

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
/-- A nonadjacent triple consists of three different vertices. -/
theorem Triple.distinct (h : Triple G l i j) :
    l ≠ i ∧ l ≠ j ∧ i ≠ j := ⟨h.1,h.2.1,h.2.2.1⟩

omit [DecidableRel G.Adj] in
/-- Size of the complement in the Bell protocol. -/
theorem Triple.remaining (h : Triple G l i j) :
    ({l,i,j} : Finset V)ᶜ.card = Fintype.card V - 3 := by
  obtain ⟨hl,hr,hi⟩ := h.distinct
  simp [Finset.card_compl,hl,hr,hi]
  omega

omit [DecidableRel G.Adj] in
/-- The denominator printed in the three-site protocol gives a state of
squared norm (n−3)/(n−2). -/
theorem Triple.printed_norm (h : Triple G l i j) :
    ‖fieldState {l,i,j} (ρ (Fintype.card V - 2))‖^2 =
      ((Fintype.card V - 3 : ℕ):ℝ) / ((Fintype.card V - 2 : ℕ):ℝ) := by
  rw [field_norm,h.remaining,rho_sq]
  ring

omit [DecidableRel G.Adj] in
/-- The printed vector is strictly subunit, even allowing the
complement to be empty. -/
theorem Triple.subunit (h : Triple G l i j) (hn : 3 ≤ Fintype.card V) :
    ‖fieldState {l,i,j} (ρ (Fintype.card V - 2))‖^2 < 1 := by
  rw [h.printed_norm,div_lt_one (by exact_mod_cast (by omega : 0 < Fintype.card V - 2))]
  exact_mod_cast (by omega : Fintype.card V - 3 < Fintype.card V - 2)

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
