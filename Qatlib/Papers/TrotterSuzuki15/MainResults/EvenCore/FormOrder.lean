/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.EvenCore.FormImage
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Quadratic-form order and agreement with the physical operator graph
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
variable {p x' : Hilbert 1}
local notation "P₁" => Coupled.Schrodinger.momentum (M := 1) 0


/-- Value of the physical even-power quadratic form from the
momentum and position-power images. -/
def value (p x : Hilbert 1) := (‖p‖^2 + ‖x‖^2)/2

/-- On the entire weak form domain the harmonic form exists
and is bounded by the even-power form plus half the state
norm squared. In particular the paper's unit shift suffices. -/
theorem Form.order (h : Form d z p x') (hd : 0 < d) :
    ∃ v : Hilbert 1, Form 1 z p v ∧
      value p v ≤ ‖z‖^2/2 + value p x' ∧ value p v ≤ ‖z‖^2 + value p x' := by
  obtain ⟨v,hv,hb⟩ := h.position_image hd
  refine ⟨v,⟨h.1,by rwa [pow_one]⟩,?_⟩
  unfold value
  constructor <;> linarith [sq_nonneg ‖z‖]

/-- An arbitrary observable controlled by the smooth energy
form has a physical weak image on the full operator domain. -/
theorem Applied.image (h : Applied d z w) {A : Operator (Wave 1)}
    (ha : ∀ f : Wave 1, Weak A (inclusion 1 f) (inclusion 1 (A f)))
    (hb : ∀ f : Wave 1, ‖inclusion 1 (A f)‖^2 ≤
      RCLike.re (inner ℂ (inclusion 1 f) (inclusion 1 (energyOp d f)))) :
    ∃ v : Hilbert 1, Weak A z v ∧ ‖v‖^2 ≤ 2*mean z w := by
  refine weak_image (mul_nonneg (by norm_num) h.nonnegative) fun g => ?_
  rw [mean,mul_div_cancel₀ _ two_ne_zero]
  apply h.transfer (fun z w => ‖inner ℂ z (inclusion 1 (A g))‖^2 ≤
    RCLike.re (inner ℂ z w)*‖inclusion 1 g‖^2)
  · exact isClosed_le ((continuous_fst.inner continuous_const).norm.pow 2)
      ((RCLike.continuous_re.comp (continuous_fst.inner continuous_snd)).mul continuous_const)
  exact fun f => (ha f).bound (hb f) g

/-- Every operator-domain vector belongs to the full weak
form domain, without any assumption that it is smooth. -/
theorem Applied.form (h : Applied d z w) : ∃ p x, Form d z p x := by
  obtain ⟨p,hp,_⟩ := h.image (A := P₁) (fun f => (form_smooth d f).1) (fun f => by
    rw [quadratic,← norm_wave]
    exact le_add_of_nonneg_right (sq_nonneg _))
  obtain ⟨x,hx,_⟩ := h.image (A := X₁^d) (fun f => (form_smooth d f).2) (fun f => by
    rw [quadratic,← norm_wave]
    exact le_add_of_nonneg_left (sq_nonneg _))
  exact ⟨p,x,hp,hx⟩

/-- The full operator pairing agrees exactly with the closed
quadratic form. -/
theorem Form.mean_eq (h : Form d z p x') (hw : Applied d z w) :
    mean z w = value p x' := by
  have he : inner ℂ p p + inner ℂ x' x' = inner ℂ w z := by
    apply h.transfer (fun u a b => inner ℂ p a + inner ℂ x' b = inner ℂ w u)
    · exact isClosed_eq ((continuous_const.inner (component 1)).add
        (continuous_const.inner (component 2))) (continuous_const.inner (component 0))
    intro f
    rw [h.1,h.2,hw,energyOp,ham,two_mul,pow_add,LinearMap.add_apply,
      Module.End.mul_apply,Module.End.mul_apply,map_add,inner_add_right]
  rw [mean,value,inner_re_symm,← he,map_add,inner_self_eq_norm_sq,inner_self_eq_norm_sq]

end Population

end Qatlib.Papers.TrotterSuzuki15.MainResults.EvenCore
