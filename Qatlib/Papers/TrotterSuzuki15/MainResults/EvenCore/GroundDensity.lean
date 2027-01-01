/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.EvenCore.CreationRange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Density of the vacuum together with the creation range
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.EvenCore

open Filter Set
open scoped Topology ContDiff
variable {d n : ℕ} {R x y : ℝ}
open DomainFlow DomainFlow.Gauge MeasureTheory
open Coupled.Schrodinger
open Anharmonic Anharmonic.EvenPower
variable {U : ℝ → Gate (Hilbert 1)} {z : ℕ → Hilbert 1}
open Symplectic SourceTermCount
variable {k m : ℕ} {C t ε : ℝ}


namespace Population
variable {u v w z : Hilbert 1}
variable {f g : Wave 1}
local notation "X₁" => Coupled.Schrodinger.position (M := 1) 0
local notation "D₁" => Coupled.Schrodinger.derivative (M := 1) 0


/-- Pairings with creation-orthogonal vectors are determined
on all compact tests by one nonzero Gaussian moment. -/
theorem pair_scalar (h : ∀ f : Wave 1, inner ℂ z (inclusion 1 (up f)) = 0)
    {v : Packet} (hv : weightedMass v ≠ 0) (u : Packet) :
    inner ℂ z (includeTest u) =
      (weightedMass u/weightedMass v)*inner ℂ z (includeTest v) := by
  let c := weightedMass u/weightedMass v
  have he : weightedMass (u - c • v) = 0 := by
    rw [map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ hv,sub_self]
  have hl := pairing_zero h _ he
  rw [map_sub,map_smul,inner_sub_right,inner_smul_right,sub_eq_zero] at hl
  exact hl

/-- The vacuum spans the orthogonal complement of the creation
range in the completed physical space. -/
theorem vacuum_unique (h : ∀ f : Wave 1, inner ℂ z (inclusion 1 (up f)) = 0)
    (hg : inner ℂ z (inclusion 1 (mode 0)) = 0) : z = 0 := by
  obtain ⟨v,hv⟩ := detects_ground
  have hm : weightedMass v ≠ 0 := fun he => hv (pairing_zero ground_orthogonal v he)
  let y := inclusion 1 (mode 0)
  let a := inner ℂ y (includeTest v)
  let b := inner ℂ z (includeTest v)
  have hh (w : Hilbert 1) : inner ℂ z w*a = inner ℂ y w*b := by
    refine include_dense.induction_on
      (p := fun w => inner ℂ z w*a = inner ℂ y w*b) w (isClosed_eq
        ((continuous_const.inner continuous_id).mul continuous_const)
        ((continuous_const.inner continuous_id).mul continuous_const)) fun u => ?_
    unfold y
    rw [pair_scalar h hm,pair_scalar ground_orthogonal hm]
    unfold a b y
    ring
  have hb := hh y
  rw [show inner ℂ z y = 0 from hg,inner_self_eq_norm_sq_to_K,
    show ‖y‖ = 1 from (number_mode 0).norm] at hb
  have hb₀ : b = 0 := by simpa using hb.symm
  have hz := hh z
  rw [hb₀,mul_zero,mul_eq_zero] at hz
  exact (inner_self_eq_zero (𝕜 := ℂ)).mp (hz.resolve_right hv)

/-- Linear combinations of the ground state and a raised
Schwartz vector, interpreted in physical L². -/
def spansUp : (ℂ × Wave 1) →ₗ[ℂ] Hilbert 1 where
  toFun y := inclusion 1 (y.1 • mode 0 + up y.2)
  map_add' y y' := by
    simp only [Prod.fst_add,Prod.snd_add,add_smul,map_add]
    abel
  map_smul' c y := by
    simp only [Prod.smul_fst,Prod.smul_snd,RingHom.id_apply,smul_add,map_smul,
      smul_eq_mul,mul_smul,map_add]

/-- Together the ground state and the creation range are
dense. This fact will give the sharp successive spectral gaps. -/
theorem creation_dense : DenseRange spansUp := by
  let K := LinearMap.range spansUp
  intro z
  change z ∈ K.topologicalClosure
  rw [← K.orthogonal_orthogonal_eq_closure]
  apply (Kᗮ.mem_orthogonal z).mpr
  intro w hw
  have h (a : ℂ) (f : Wave 1) :
      inner ℂ w (inclusion 1 (a • mode 0 + up f)) = 0 :=
    (K.mem_orthogonal' w).mp hw _ (LinearMap.mem_range_self spansUp (a,f))
  have he : w = 0 := vacuum_unique (fun f => by simpa using h 0 f) (by simpa using h 1 0)
  rw [he,inner_zero_left]

end Population

end Qatlib.Papers.TrotterSuzuki15.MainResults.EvenCore
