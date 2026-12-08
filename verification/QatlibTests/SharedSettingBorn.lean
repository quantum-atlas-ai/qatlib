/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

import Qatlib.Concepts.MonteCarloMean.FinDistBounds.MultiShotShadow
import Qatlib.Concepts.MbqcFlow.FlowDecision.MeasurementStatisticsExt
import Mathlib.Tactic

/-!
# A collision check with one random basis shared by two shots

Elben et al., arXiv:1812.02624v2, §II.A, pp. 2–3, Eq. (4).
The finite experiment draws one of the six signed Pauli axes and performs
two computationally labeled basis measurements on fresh copies of |0⟩.
-/

set_option autoImplicit false
namespace ElbenRepeatedSetting

/-- Gaussian rational matrix entries. -/
abbrev C := Rat × Rat
/-- Addition of Gaussian rational entries. -/
def add (a b : C) : C := (a.1 + b.1, a.2 + b.2)
/-- Multiplication of Gaussian rational entries. -/
def prod (a b : C) : C := (a.1*b.1 - a.2*b.2, a.1*b.2 + a.2*b.1)
/-- Scalar multiplication by a rational number. -/
def scale (s : Rat) (a : C) : C := (s*a.1, s*a.2)
/-- Conjugating one entry. -/
def conj (a : C) : C := (a.1,-a.2)
/-- A complex qubit matrix in the computational basis. -/
abbrev M := Bool → Bool → C
/-- Matrix multiplication on that basis. -/
def mul (A B : M) : M := fun i j => add (prod (A i false) (B false j)) (prod (A i true) (B true j))
/-- The two-dimensional trace. -/
def tr (A : M) : C := add (A false false) (A true true)
/-- The computational identity operator. -/
def ident : M := fun i j => if i = j then (1,0) else (0,0)
/-- The computational zero-state density. -/
def rho : M := fun i j => if !i && !j then (1,0) else (0,0)
/-- Measurements of the three Pauli axes. -/
inductive Axis | x | y | z deriving DecidableEq
/-- Matrix of the X, Y or Z observable. -/
def pauli : Axis → M
  | .x => fun i j => if i = j then (0,0) else (1,0)
  | .y => fun i j => if i = j then (0,0) else if i then (0,1) else (0,-1)
  | .z => fun i j => if i = j then (if i then -1 else 1,0) else (0,0)
/-- The spectral effect of the labeled output, allowing a swap of the two labels. -/
def effect (axis : Axis) (swap outcome : Bool) : M := fun i j =>
  scale (1/2) (add (ident i j) (scale (if swap == outcome then 1 else -1) (pauli axis i j)))
/-- The conditional probability from its Born trace. -/
def born (a : Axis) (s b : Bool) : Rat := (tr (mul rho (effect a s b))).1
/-- Mean over three axes and two label orders. -/
def mean (f : Axis → Bool → Rat) : Rat :=
  (f .x false + f .x true + f .y false + f .y true + f .z false + f .z true) / 6

/-- The matrices used for every setting are Hermitian projections summing to I. -/
theorem projective_readout (a : Axis) (s b i j : Bool) :
    conj (effect a s b j i) = effect a s b i j ∧
    mul (effect a s b) (effect a s b) i j = effect a s b i j ∧
    add (effect a s false i j) (effect a s true i j) = ident i j := by
  cases a <;> cases s <;> cases b <;> cases i <;> cases j <;> decide +kernel

/-- In the zero state, conditional independence under the same setting gives
collision probability 2/3. Independent resampling of the setting gives 1/2.
The qubit collision expression recovers the true purity only for the first law. -/
theorem shared_setting_collision :
    let same := mean (fun a s => born a s false ^ 2 + born a s true ^ 2)
    let fresh := mean (fun a s => born a s false) ^ 2 + mean (fun a s => born a s true) ^ 2
    same = 2/3 ∧ fresh = 1/2 ∧
      3*same - 1 = (tr (mul rho rho)).1 ∧ 3*fresh - 1 = 1/2 := by decide +kernel

end ElbenRepeatedSetting

namespace QatlibTests.SharedSettingBorn

open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open ElbenRepeatedSetting
open scoped Classical BigOperators

/-- Index the three Pauli observables. -/
private def axis (a : Fin 3) : Axis := ![Axis.x, Axis.y, Axis.z] a

/-- Choose each of the six signed Pauli axes with probability one sixth. -/
private noncomputable def settings : FinDist (Fin 3 × Bool) where
  prob _ := 1/6
  nonneg _ := by norm_num
  sum_one := by norm_num

/-- Use the verified rational projectors to obtain a normalized binary outcome law. -/
private noncomputable def signedBorn (u : Fin 3 × Bool) : FinDist Bool where
  prob b := (born (axis u.1) u.2 b : ℝ)
  nonneg b := by
    have hn (a : Axis) (s b : Bool) : (0:Rat) ≤ born a s b := by
      cases a <;> cases s <;> cases b <;> decide +kernel
    exact_mod_cast hn (axis u.1) u.2 b
  sum_one := by
    have h (a : Axis) (s : Bool) : born a s true + born a s false = (1:Rat) := by
      cases a <;> cases s <;> decide +kernel
    rw [Fintype.sum_bool]
    exact_mod_cast h (axis u.1) u.2

/-- The real finite-law expectation agrees with the rational six-setting calculation. -/
private theorem expect_axes (g : Axis → Bool → Rat) :
    settings.expect (fun u => (g (axis u.1) u.2 : ℝ)) = (mean g : ℝ) := by
  simp [FinDist.expect, settings, Fintype.sum_prod_type, Fin.sum_univ_three, axis, mean]
  ring

/-- The shared-setting law, specialized to the six physical signed Pauli
measurements on |0⟩, gives the measured collision 2/3. Resampling the setting
for each shot instead gives collision 1/2. The finite projection identities
and collision values come from the independent rational matrix witness. -/
theorem shared_and_redrawn_collision :
    (sharedSettingPair settings signedBorn signedBorn).expect
      (fun z => if z.2.1=z.2.2 then (1:ℝ) else 0) = 2/3 ∧
    (settings.expect (fun u => (signedBorn u).prob false))^2 +
      (settings.expect (fun u => (signedBorn u).prob true))^2 = 1/2 := by
  have witnessed := shared_setting_collision
  dsimp only at witnessed
  constructor
  · rw [shared_setting_pair_expect settings signedBorn signedBorn (fun _ b c => if b=c then (1:ℝ) else 0)]
    have hr u :
        (signedBorn u).expect (fun b => (signedBorn u).expect (fun c => if b=c then (1:ℝ) else 0)) =
          ((born (axis u.1) u.2 false ^ 2 + born (axis u.1) u.2 true ^ 2 : Rat):ℝ) := by
      simp [FinDist.expect, signedBorn, pow_two, add_comm]
    simp_rw [hr]
    rw [expect_axes (fun a s => born a s false^2+born a s true^2)]
    rw [witnessed.1]
    norm_num
  · change (settings.expect (fun u => (born (axis u.1) u.2 false : ℝ)))^2 +
        (settings.expect (fun u => (born (axis u.1) u.2 true : ℝ)))^2 = _
    rw [expect_axes (fun a s => born a s false), expect_axes (fun a s => born a s true)]
    have h := congrArg (fun v : Rat => (v:ℝ)) witnessed.2.1
    push_cast at h
    exact h

/-- Density matrix of the other computational-basis state. -/
private def oneState : M := fun i j => if i && j then (1,0) else (0,0)

/-- The orthogonal qubit state exchanges the two probabilities in each Pauli basis. -/
private theorem complement_born (a : Axis) (s b : Bool) :
    (tr (mul oneState (effect a s b))).1 = born a s (!b) := by
  cases a <;> cases s <;> cases b <;> decide +kernel

/-- The conditional Born law of the complementary input state. -/
private noncomputable def oppositeBorn (u : Fin 3 × Bool) : FinDist Bool where
  prob b := (signedBorn u).prob (!b)
  nonneg b := (signedBorn u).nonneg _
  sum_one := by
    have h := (signedBorn u).sum_one
    simpa only [Fintype.sum_bool, Bool.not_true, Bool.not_false, add_comm] using h

/-- Two different input states use the same physical projectors. In this qubit
example their shared-setting global score is zero, the actual orthogonal-state overlap. -/
theorem two_state_collision :
    (∀ u b, (oppositeBorn u).prob b = ((tr (mul oneState (effect (axis u.1) u.2 b))).1 : ℝ)) ∧
    (sharedSettingPair settings signedBorn oppositeBorn).expect
      (fun z => if z.2.1=z.2.2 then (2:ℝ) else -1) = ((tr (mul rho oneState)).1 : ℝ) := by
  constructor
  · intro u b
    rw [complement_born]
    rfl
  · rw [shared_setting_pair_expect settings signedBorn oppositeBorn
          (fun _ b c => if b=c then (2:ℝ) else -1)]
    have hrow u : (signedBorn u).expect (fun b => (oppositeBorn u).expect (fun c =>
        if b=c then (2:ℝ) else -1)) =
        ((2*(born (axis u.1) u.2 false*born (axis u.1) u.2 true +
          born (axis u.1) u.2 true*born (axis u.1) u.2 false) -
          (born (axis u.1) u.2 false^2+born (axis u.1) u.2 true^2) : Rat):ℝ) := by
      simp [FinDist.expect, oppositeBorn, signedBorn]
      ring
    simp_rw [hrow]
    rw [expect_axes (fun a s => 2*(born a s false*born a s true + born a s true*born a s false) -
          (born a s false^2+born a s true^2))]
    exact_mod_cast (show mean (fun a s => 2*(born a s false*born a s true+born a s true*born a s false)-
      (born a s false^2+born a s true^2)) = (tr (mul rho oneState)).1 from by decide +kernel)

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.MbqcFlow.FlowDecision
open Qatlib.Concepts.MbqcFlow.FlowDecision.MeasurementStatisticsExt
open Qatlib.Concepts.PauliClifford.ExactRank
open Qatlib.Concepts.ShadowModels.ShadowChannel
open Matrix
open scoped ComplexOrder

/-- The actual three-axis Pauli inverse supplies the measurement-map
hypothesis for two independent rounds with three shots in each round. -/
theorem three_shot_pauli_variance (ρ O : Operator 2) (hρ : IsDensityOperator ρ) :
    ∃ hinv : Function.Bijective (ensembleMeasurementMap uniformPauliAxes pauliBasisMatrix),
    let μ := uniformPauliAxes
    let U := pauliBasisMatrix
    let p := rotatedBornLaw U pauliBasisMatrix_unitary ρ hρ
    let f := fun u b => ensembleStatistic μ U hinv O (u,b)
    let weight := fun u b => ((U u*ρ*(U u)ᴴ) b b).re
    let v := fun u b => ((U u*((ensembleMeasurementEquiv μ U hinv).symm O)*(U u)ᴴ) b b).re
    (independentSampleLaw (fun _ : Fin 2 => settingShots μ p 3)).variance (FinDist.avg (groupAverage f)) =
      (μ.expect (fun u => ∑ b, weight u b*(v u b)^2)/3 +
        (1-1/3:ℝ)*μ.expect (fun u => ∑ b, ∑ c, weight u b*v u b*(weight u c*v u c)) -
        (Matrix.trace (O*ρ)).re^2)/2 := by
  have inverse := pauliInverseMap_inverse uniformPauliAxes uniformPauliAxes_pos
  let h : Function.Bijective (ensembleMeasurementMap uniformPauliAxes pauliBasisMatrix) :=
    ⟨inverse.1.injective, inverse.2.surjective⟩
  exact ⟨h, multi_shot_shadow_variance uniformPauliAxes pauliBasisMatrix pauliBasisMatrix_unitary
    h ρ O hρ (by decide : 0<2) (by decide : 0<3)⟩

end QatlibTests.SharedSettingBorn
