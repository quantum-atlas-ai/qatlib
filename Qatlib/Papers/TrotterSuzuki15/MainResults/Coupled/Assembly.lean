/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Coupled.Quarter
public import Qatlib.Papers.TrotterSuzuki15.MainResults.Coupled.PrimitiveCost
public import Qatlib.Papers.TrotterSuzuki15.MainResults.Coupled.Shears
public import Qatlib.Papers.TrotterSuzuki15.MainResults.Coupled.Global
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# All charged components of the exact coupled product
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Coupled

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang Trajectory
open DomainFlow Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology
variable {D : Type} [NormedAddCommGroup D] [InnerProductSpace ℂ D]
variable {M : ℕ} {x p : Fin M → Operator D}


/-- A collective momentum shear is a collective position shear
in the quarter-rotated frame. All six diagonal frame changes
are charged, including the inverse transformation. -/
theorem Canonical.center_momenta (c : Canonical x p) (h : Available (primitive x p)) :
    Builds (primitive x p) (7*M+M^2) (collective p) := by
  obtain ⟨g,hg,ug⟩ := c.positions h
  obtain ⟨f,hf,uf⟩ := c.momenta h
  have hc : Written (primitive x p) (M+(M+M)) (quarter g f) :=
    (ug 1).mul ((uf 1).mul (ug 1))
  exact ((c.center_positions h).frame hc (c.rotate_square hg hf)).mono (by omega)

/-- The diagonal and collective shears of a single kind commute.
Their difference has the cost of one application of each. -/
theorem relative_cost {S : Set (Operator D)} {n : ℕ} (hm : 0 < M)
    (h : ∀ i j, ad (x i) (x j) = 0) (hx : Builds S M (diagonalPart x))
    (hc : Builds S n (collective x)) : Builds S (M+n) (relative x) := by
  have hz := (central_self h).separated hm
  rw [relative,left_sub,self_ad,sub_zero] at hz
  exact hx.sub hc hz

/-- Relative position shears cost at most M²+2M physical pulses. -/
theorem Canonical.relative_positions (c : Canonical x p)
    (hm : 0 < M) (h : Available (primitive x p)) :
    Builds (primitive x p) (2*M+M^2) (relative x) :=
  (relative_cost hm c.xx (c.positions h) (c.center_positions h)).mono (by omega)

/-- Relative momentum shears cost at most M²+8M physical pulses. -/
theorem Canonical.relative_momenta (c : Canonical x p)
    (hm : 0 < M) (h : Available (primitive x p)) :
    Builds (primitive x p) (8*M+M^2) (relative p) :=
  (relative_cost hm c.pp (c.momenta h) (c.center_momenta h)).mono (by omega)

/-- The exact coupled equation on a short arc. Each of the six
sector shears is synthesized using only the original single terms.
The total count includes every transformation and its inverse. -/
theorem Canonical.local_product (c : Canonical x p) (hm : 0 < M)
    (h : Available (primitive x p)) {κ : ℝ} (hk : 0 ≤ κ) (hk' : κ ≤ 1) :
    ∃ W : ℝ → Gate D, Short W (target x p κ) ∧
      ∀ t, Written (primitive x p) (21*M+6*M^2) (W t) := by
  obtain ⟨ha,hb⟩ := rate_bounds M hk hk'
  obtain ⟨W,hW,uW,hfix⟩ := (c.collective_pair hm).build_short
    (c.center_positions h) (c.center_momenta h) ha
  obtain ⟨V,hV,uV,_⟩ := (c.relative_pair hm).build_short
    (c.relative_positions hm h) (c.relative_momenta hm h) hb
  obtain ⟨h₁,h₂,h₃,h₄⟩ := (c.separate hm).flip
  have he := hfix _ hV.skew (by rw [map_add,map_smul,h₂,h₁,smul_zero,zero_add])
    (by rw [map_add,map_smul,h₄,h₃,smul_zero,zero_add])
  refine ⟨fun t => W t * V t,?_,fun t => ((uW t).mul (uV t)).mono (by omega)⟩
  rw [split_target x p hm κ]
  exact hW.mul hV he

end Qatlib.Papers.TrotterSuzuki15.MainResults.Coupled
