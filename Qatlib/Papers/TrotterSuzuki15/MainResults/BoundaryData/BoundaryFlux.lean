/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.BoundaryData.PhysicalCompletion
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A nonzero physical boundary flux forces different unitary groups
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.BoundaryData

open Filter Set
open scoped Topology ContDiff
variable {d n : ℕ} {R x y : ℝ}
open DomainFlow DomainFlow.Gauge MeasureTheory
open Coupled.Schrodinger
open Anharmonic Anharmonic.EvenPower
variable {U : ℝ → Gate (Hilbert 1)} {z : ℕ → Hilbert 1}
open Symplectic SourceTermCount
variable {k m : ℕ} {C t ε : ℝ}
open EvenCore
variable {q : ℕ} {z : Hilbert 1}


namespace Cayley
local notation "H₁" => Hilbert 1
variable {u v w : H₁} {G F : Gate H₁}
local notation "D₁" => Coupled.Schrodinger.derivative (M := 1) 0
local notation "X₁" => Coupled.Schrodinger.position (M := 1) 0
local notation "P₁" => Coupled.Schrodinger.momentum (M := 1) 0
open scoped ComplexConjugate


variable {A : Operator (Wave 1)}

/-- A pair in the weak skew graph of the infinitesimal
direction. The state need not be smooth. -/
def WeakPair (A : Operator (Wave 1)) (u v : H₁) :=
  ∀ f : Wave 1, inner ℂ u (inclusion 1 (A f)) = -inner ℂ v (inclusion 1 f)

/-- A weak graph pair with nonzero real flux obstructs dense
range of the incoming Cayley map. -/
def Flux (A : Operator (Wave 1)) :=
  ∃ u v, WeakPair A u v ∧ RCLike.re (inner ℂ u v) ≠ 0

/-- The weak skew relation in Cayley coordinates. -/
theorem WeakPair.cayley (h : WeakPair A u v) (f : Wave 1) :
    inner ℂ (u-v) (incoming A f) = inner ℂ (-(u+v)) (outgoing A f) := by
  rw [incoming,outgoing,LinearMap.smul_apply,LinearMap.smul_apply,LinearMap.add_apply,
    LinearMap.sub_apply,LinearMap.comp_apply,inner_smul_right,inner_smul_right,inner_neg_left,
    inner_add_left,inner_sub_left,inner_sub_right,inner_sub_right,inner_add_right,inner_add_right,h]
  ring

/-- With dense incoming range, every weak graph pair must
satisfy the corresponding unitary relation. -/
theorem WeakPair.forced (h : WeakPair A u v) (hg : Extends A G)
    (hd : DenseRange (incoming A)) : G (u-v) = -(u+v) := by
  have he (x : H₁) : inner ℂ (u-v) x = inner ℂ (-(u+v)) (G x) := by
    refine hd.induction_on (p := fun y => inner ℂ (u-v) y =
      inner ℂ (-(u+v)) (G y)) x (isClosed_eq (continuous_const.inner continuous_id)
        (continuous_const.inner G.continuous)) fun f => ?_
    rw [hg f,h.cayley]
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  obtain ⟨x,hx⟩ := G.surjective (G (u-v) - -(u+v))
  have hh : inner ℂ (G (u-v) - -(u+v)) (G x) = 0 := by
    rw [inner_sub_left,LinearIsometryEquiv.inner_map_map,he,sub_self]
  rwa [hx] at hh

/-- A nonvanishing flux witnesses a genuine missing
direction in the partial isometry. -/
theorem Flux.not_dense (h : Flux A) (hg : Extends A G) : ¬ DenseRange (incoming A) := by
  obtain ⟨u,v,hw,hv⟩ := h
  intro hd
  have hh := congrArg (fun x : H₁ => ‖x‖^2) (hw.forced hg hd)
  rw [LinearIsometryEquiv.norm_map,norm_neg,@norm_sub_sq ℂ,@norm_add_sq ℂ] at hh
  exact hv (by linarith)

/-- Reflection across the closed incoming range gives a
different completion whenever that range is proper. -/
theorem Extends.alternative (h : Extends A G) (hd : ¬ DenseRange (incoming A)) :
    ∃ F : Gate H₁, Extends A F ∧ G ≠ F := by
  let K := (LinearMap.range (incoming A)).topologicalClosure
  let _ : CompleteSpace K := (LinearMap.range (incoming A)).isClosed_topologicalClosure.completeSpace_coe
  refine ⟨K.reflection.trans G,fun f => ?_,?_⟩
  · have hi : incoming A f ∈ K := subset_closure (LinearMap.mem_range_self _ f)
    exact (congrArg G (Submodule.reflection_mem_subspace_eq_self hi)).trans (h f)
  intro he
  apply hd
  intro y
  change y ∈ K
  apply (Submodule.reflection_eq_self_iff _).mp
  exact G.injective (DFunLike.congr_fun he y).symm

/-- An explicit flux implies the existence of two different
groups for the same physical monomial derivative. -/
theorem distinct (h : Flux (generators q).sum) :
    ∃ U V, Solves (generators q).sum U ∧ Solves (generators q).sum V ∧ U ≠ V := by
  obtain ⟨G,hG⟩ := completion q
  obtain ⟨F,hF,hd⟩ := hG.alternative (h.not_dense hG)
  obtain ⟨U,hu,h₁⟩ := hG.integrate
  obtain ⟨V,hv,h₂⟩ := hF.integrate
  refine ⟨U,V,hu,hv,fun he => ?_⟩
  subst V
  exact hd (h₁.unique h₂)

end Cayley

end Qatlib.Papers.TrotterSuzuki15.MainResults.BoundaryData
