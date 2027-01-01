/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical.Shapes
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A genuine normalized eigenstate for each predicted sign

We study the physical search on strongly regular graphs in [JanmarkMeyerWong2014].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical

open SimpleGraph Qatlib.Foundations.GraphModelMath.SrgQuotient
open Matrix Filter Set Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder


namespace Spectrum

open ScalarModels
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {n k l m : ℕ} {u v w : V} {γ t E s q : ℝ}

/-- A quantitative error shared by the two choices of energy. -/
def radius (n k : ℕ) := 4*ρ k + 238*ρ n

omit [DecidableEq V] in
/-- Relative normalization does not require a lower bound on the norm
beyond nonvanishing when the distance is measured after rescaling. -/
theorem normalize {v z : EuclideanSpace ℂ V} (hv : v ≠ 0) :
    let u := (‖v‖:ℂ)⁻¹ • v
    ‖u‖ = 1 ∧ ‖(Real.sqrt 2:ℂ) • u - z‖ ≤
      2*‖v-z‖ + |‖z‖-Real.sqrt 2| := by
  have hp := norm_pos_iff.mpr hv
  let u := (‖v‖:ℂ)⁻¹ • v
  have hu : ‖u‖ = 1 := by
    rw [show u = _ • _ from rfl,norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos hp,inv_mul_cancel₀ hp.ne']
  have he : (‖v‖:ℂ) • u = v := smul_inv_smul₀ (Complex.ofReal_ne_zero.mpr hp.ne') _
  have hh : ‖(Real.sqrt 2:ℂ) • u - v‖ = |‖v‖-Real.sqrt 2| := by
    calc
      _ = ‖(Real.sqrt 2:ℂ) • u - (‖v‖:ℂ) • u‖ := by rw [he]
      _ = _ := by
        rw [← sub_smul,norm_smul,hu,mul_one,← Complex.ofReal_sub,
          Complex.norm_real,Real.norm_eq_abs,abs_sub_comm]
  refine ⟨hu,(norm_sub_le_norm_sub_add_norm_sub _ v _).trans ?_⟩
  change ‖(Real.sqrt 2:ℂ) • u - v‖ + _ ≤ _
  rw [hh]
  linarith only [abs_sub_le ‖v‖ ‖z‖ (Real.sqrt 2),abs_norm_sub_norm_le v z]

/-- An oriented unit eigenstate, with the √2 rescaling left explicit
for the two overlap tests. -/
def accurate (G : SimpleGraph V) [DecidableRel G.Adj] (w : V) (n k m : ℕ) (q s : ℝ)
    (v : EuclideanSpace ℂ V) : Prop :=
  ‖v‖ = 1 ∧ op (driven G w n k m) v = ((ρ n*s:ℝ):ℂ) • v ∧
  |s-q| ≤ 56*ρ n ∧
  ‖(Real.sqrt 2:ℂ) • v - (initial V - (q:ℂ) • ket w)‖ ≤ radius n k

/-- Both approximate modes are realized by true full-space
eigenvectors. The sign q is the sign of the shifted energy. -/
theorem exists_mode (h : G.IsSRGWith n k l m) (hn : 65536 ≤ n) (hk : 0 < k)
    (hb : k+1 < n) (hm : 0 < m) (w : V) (hq : |q| = 1) :
    ∃ s v, accurate G w n k m q s v := by
  obtain ⟨s,hr,hs,hs',he⟩ := admits h hn hk hb hm hq
  have hz : s ≠ 0 := abs_pos.mp (by linarith)
  let z := candidate G w n k m s
  let v := (‖z‖:ℂ)⁻¹ • z
  obtain ⟨hv,hv'⟩ := normalize (z := guide w q) (nonzero h hk hb w hz)
  change ‖v‖ = 1 at hv
  change ‖(Real.sqrt 2:ℂ) • v - guide w q‖ ≤ 2*‖z-guide w q‖ + _ at hv'
  have hh : ‖-(q:ℂ)‖ = 1 := by rw [norm_neg,Complex.norm_real,Real.norm_eq_abs,hq]
  have hq' : (q:ℂ)*(q:ℂ) = 1 := by
    rw [← pow_two,← Complex.ofReal_pow,← sq_abs q,hq,one_pow,Complex.ofReal_one]
  refine ⟨s,-(q:ℂ) • v,by rw [norm_smul,hh,hv,mul_one],?_,he,?_⟩
  · have hx : op (driven G w n k m) z = ((ρ n*s:ℝ):ℂ) • z :=
      solution h hk hb hm w hz hr
    unfold v
    rw [map_smul,map_smul,hx]
    module
  · have hx : (-(q:ℂ)) • guide w q = initial V - (q:ℂ) • ket w := by
      rw [guide,neg_smul,smul_sub,smul_smul,hq',one_smul,neg_sub]
    rw [← hx,smul_comm (Real.sqrt 2:ℂ),← smul_sub,norm_smul,hh,one_mul]
    refine hv'.trans ?_
    have hc : ‖z-guide w q‖ ≤ 2*ρ k+118*ρ n := shape h hn hk hb hm w hq hs hs' he
    rw [radius]
    linarith only [hc,guide_bound h (by omega) w hq]

end Spectrum

end Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical
