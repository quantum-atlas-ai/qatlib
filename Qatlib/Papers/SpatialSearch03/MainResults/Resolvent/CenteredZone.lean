/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.SecondConstant
public import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Centered integer representatives of the discrete Brillouin zone

The reference is [ChildsGoldstone2004], [arXiv:quant-ph/0306054v2](https://arxiv.org/abs/quant-ph/0306054v2).
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.SpatialSearch03.MainResults.Resolvent

open Finset Matrix
open Qatlib.Foundations.PureStateMath
open ThetaSums
open scoped ComplexConjugate

open Filter
open scoped Topology

variable {d n r : ℕ}

open scoped Classical

/-- The half-open choice agrees with valMinAbs, including the Nyquist mode. -/
def inZone (n : ℕ) (m : Frequency d) : Prop :=
  ∀ i, m i * 2 ∈ Set.Ioc (-(n:ℤ)) (n:ℤ)

theorem inZone_centered [NeZero n] (v : V n d) : inZone n (centredVec n v) :=
  fun i => (v i).valMinAbs_mem_Ioc

theorem inZone_iff [NeZero n] (m : Frequency d) :
    inZone n m ↔ m ∈ Set.range (centredVec (d:=d) n) := by
  constructor
  · intro hm
    refine ⟨fun i => (m i : ZMod n),?_⟩
    funext i
    exact (ZMod.valMinAbs_spec _ _).mpr ⟨rfl,hm i⟩
  · rintro ⟨v,rfl⟩
    exact inZone_centered v

theorem inZone_eventually (m : Frequency d) :
    ∀ᶠ n : ℕ in atTop, inZone n m := by
  obtain ⟨r,_,hr⟩ := integerCube_cover {m}
  have hx := integerCube_mem.mp (hr (mem_singleton_self m))
  filter_upwards [eventually_ge_atTop (2*r+1)] with n hn i
  have h := hx i
  constructor <;> omega

/-- A frequency divided by the side length in units of one turn. -/
def modeChart (n : ℕ) (m : Frequency d) : Space d :=
  WithLp.toLp 2 fun i => (m i : ℝ) / n

theorem modeChart_mem (hn : 0 < n) {m : Frequency d} (hm : inZone n m) :
    modeChart n m ∈ cell d := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  intro i
  have hlo : -(n:ℝ) < (m i : ℝ) * 2 := by exact_mod_cast (hm i).1
  have hhi : (m i : ℝ) * 2 ≤ (n:ℝ) := by exact_mod_cast (hm i).2
  change -(1:ℝ)/2 < (m i : ℝ) / n ∧ (m i : ℝ) / n ≤ 1/2
  rw [lt_div_iff₀ hp,div_le_iff₀ hp]
  constructor <;> linarith

theorem modeChart_sq (n : ℕ) (m : Frequency d) :
    ‖modeChart n m‖^2 = frequencySq m / (n:ℝ)^2 := by
  rw [← real_radius,frequencySq,sum_div]
  apply sum_congr rfl
  intro i _
  exact div_pow _ _ _

/-- The finite lattice dispersion multiplied by n². -/
def scaledEnergy (n : ℕ) (m : Frequency d) :=
  (n:ℝ)^2 * band (angles (modeChart n m))

theorem scaledEnergy_centered [NeZero n] (v : V n d) :
    scaledEnergy n (centredVec n v) = (n:ℝ)^2 * energy v := by
  unfold scaledEnergy band energy dispersion
  congr 2
  apply sum_congr rfl
  intro i _
  rw [angles,Circle.coe_exp,Complex.exp_ofReal_mul_I_re]
  change 1 - Real.cos (2 * Real.pi * (((v i).valMinAbs : ℝ) / n)) =
    1 - Real.cos (2 * Real.pi * ((v i).valMinAbs : ℝ) / n)
  rw [mul_div_assoc]

theorem scaledEnergy_zero (n d : ℕ) : scaledEnergy n (0 : Frequency d) = 0 := by
  have h : modeChart n (0 : Frequency d) = 0 := by
    ext i
    change ((0:ℤ):ℝ) / n = 0
    simp
  rw [scaledEnergy,h,band_angles]
  simp

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
