/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Execution.Programs.QPrograms.PortCompilation
public import Qatlib.Concepts.Search.Amplitude.AmplitudeCore.PreparedReadout.AverageSuccess
public import Qatlib.Concepts.Search.Amplitude.AmplitudeCore.PreparedReadout.CountedEvent

@[expose] public section

/-!
# Amplifying the successful branch of a priced word

The seed reflection and the Boolean marking reflection are fixed gates.
Each use of the preparation or its adjoint expands to the same port word.
A uniform draw of the iteration count has a constant success guarantee,
and every marked amplitude has the same multiplier at a fixed count.
The latter transfers a conditional output state up to a global phase.

## References

* [Boyer et al., 1998][BoyerEtAl1998]
* [Brassard et al., 2002][BrassardEtAl2002]
-/

set_option autoImplicit false
noncomputable section

open Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.BornMetrics.EventProbability
open Matrix Qatlib.Foundations.PureStateMath Qatlib.Foundations.InstrumentCore.Measurement
open Qatlib.Concepts.ProgramKit Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Foundations.QueryWordCore.Circuit

namespace Qatlib.Concepts.AmplitudeCore.CountedPower

variable {I P : Type} [Fintype I] [DecidableEq I]

/-- On the marked coordinates the amplified state is one scalar multiple of
the original output, including when the marked mass is zero or one. -/
theorem event_ray {A : Matrix I I ℂ} (hA : A ∈ unitaryGroup I ℂ)
    (z : I) (flag : I → Bool) (k : ℕ) :
    ∃ c : ℂ, ∀ i, flag i = true →
      ((event z flag k).bind A hA).run 1 (Ket z) i = c * ApplyGate A (Ket z) i := by
  let S := Finset.univ.filter (fun i => flag i = true)
  let v := preparedAAState A z
  let a := MeasureProb v S
  have hr : ((event z flag k).bind A hA).run 1 (Ket z) =
      Run (preparedMark S) (preparedAACircuit A z k) (Ket z) := by
    rw [event, run_shot, (prepared_aa_actual_circuit A z S k hA).2.2.2]
    rfl
  obtain ⟨_, _, _, _, h0, h1⟩ := prepared_aa_component_masses A z S hA
  rcases h0.eq_or_lt with h | h
  · refine ⟨1, fun i _ => ?_⟩
    rw [hr, (prepared_aa_endpoint_states A z S k hA).1 h.symm, one_mul]
    rfl
  rcases h1.eq_or_lt with e | e
  · refine ⟨(-1)^k, fun i _ => ?_⟩
    rw [hr, (prepared_aa_endpoint_states A z S k hA).2 e]
    rfl
  have hs : Real.sqrt a < 1 := by
    rw [Real.sqrt_lt' (by norm_num)]
    simpa [a, v] using e
  let θ := Real.arcsin (Real.sqrt a)
  have hd := prepared_aa_actual_rotation A z S θ k hA
    (Real.arcsin_pos.mpr (Real.sqrt_pos.mpr h)) (Real.arcsin_lt_pi_div_two.mpr hs)
    (by rw [show θ = Real.arcsin (Real.sqrt a) from rfl,
      Real.sin_arcsin (by linarith [Real.sqrt_nonneg a]) hs.le, Real.sq_sqrt h0])
  refine ⟨(Real.sin ((2*k+1)*θ)/Real.sin θ : ℝ), ?_⟩
  intro i hi
  have hS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
  rw [hr, hd]
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, collapse_apply, ite_eq_left hS,
    sub_self, mul_zero, zero_add, smul_eq_mul]
  rfl

/-- Expand each preparation and inverse in the counted event into named instructions. -/
def amplify (w : PortWord P I) (z : I) (flag : I → Bool) (k : ℕ) : PortWord P I :=
  PortWord.compile (event z flag k) w

/-- Price a concrete amplification run, including the two reflections per iterate. -/
theorem bill_amplify (w : PortWord P I) (z : I) (flag : I → Bool) (k : ℕ)
    (price : Option P → ℕ) :
    PortWord.bill price (amplify w z flag k) =
      (2*k+1) * PortWord.bill price w + 2*k * price none := by
  have h := (event_spec (A := 1) (Submonoid.one_mem _) z flag k).2
  rw [amplify, PortWord.bill_compile, h.1, h.2]

variable {U : P → Matrix I I ℂ} (hU : ∀ p, U p ∈ unitaryGroup I ℂ)

/-- The marked coordinates of the bound word retain their relative amplitudes. -/
theorem amplify_ray (w : PortWord P I) (z : I) (flag : I → Bool) (k : ℕ) :
    ∃ c : ℂ, ∀ i, flag i = true →
      (PortWord.bind (amplify w z flag k) flag U hU).run 1 (Ket z) i =
        c * ApplyGate (PortWord.matrix U w) (Ket z) i := by
  obtain ⟨c, hc⟩ := event_ray (PortWord.unitary hU w) z flag k
  refine ⟨c, fun i hi => ?_⟩
  exact (congrFun (PortWord.run_compile w U hU (event z flag k) (Ket z)) i).trans (hc i hi)

/-- Rescaling all selected amplitudes by a common nonzero complex number
leaves the density matrix of the normalized output unchanged. -/
theorem postMeasure_ray {J : Type} [Fintype J] [DecidableEq J]
    (v : QState J) {c : ℂ} (hc : c ≠ 0) :
    outerProduct (PostMeasure (c • v) Finset.univ) = outerProduct (PostMeasure v Finset.univ) := by
  have hm : c * (starRingEnd ℂ) c = (‖c‖:ℂ)^2 := by
    rw [Complex.mul_conj, ← Complex.sq_norm, Complex.ofReal_pow]
  have hn : (‖c‖:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hc)
  ext i j
  simp only [outerProduct_apply, PostMeasure, collapse_apply, Finset.mem_univ, ite_true,
    measureProb_smul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _), Pi.smul_apply,
    smul_eq_mul, Complex.ofReal_mul, map_mul, map_inv₀, Complex.conj_ofReal, _root_.mul_inv_rev]
  field_simp
  rw [← hm]
  ring

/-- Read marked amplitudes in any fixed coordinate order. A positive
postselection after amplification gives the same pure state as the
corresponding postselection of the initial preparation. -/
theorem amplify_postMeasure {J : Type} [Fintype J] [DecidableEq J]
    (w : PortWord P I) (z : I) (flag : I → Bool) (k : ℕ) (read : J → I)
    (hr : ∀ j, flag (read j) = true) :
    let base := fun j => ApplyGate (PortWord.matrix U w) (Ket z) (read j)
    let out := fun j => (PortWord.bind (amplify w z flag k) flag U hU).run 1 (Ket z) (read j)
    0 < MeasureProb out Finset.univ →
      outerProduct (PostMeasure out Finset.univ) = outerProduct (PostMeasure base Finset.univ) := by
  intro base out hp
  obtain ⟨c, hc⟩ := amplify_ray hU w z flag k
  have he : out = c • base := funext (fun j => hc _ (hr j))
  rw [he, measureProb_smul] at hp
  rw [he]
  apply postMeasure_ray
  intro h
  simp [h] at hp

/-- The exact success law for all powers of the same compiled preparation. -/
theorem prob_amplify (w : PortWord P I) (z : I) (flag : I → Bool) (k : ℕ) :
    let a := (PortWord.bind w flag U hU).prob 1 (Ket z) true
    (PortWord.bind (amplify w z flag k) flag U hU).prob 1 (Ket z) true =
      Real.sin ((2*(k:ℝ)+1)*Real.arcsin (Real.sqrt a))^2 := by
  dsimp only
  conv_rhs => rw [Program.prob, PortWord.run_bind]
  exact (PortWord.prob_compile w U hU (event z flag k) (Ket z) true).trans
    (event_spec (PortWord.unitary hU w) z flag k).1

/-- A uniform count strictly below m has success at least one quarter
when m times the initial success amplitude is at least one. -/
theorem quarter_amplify (w : PortWord P I) (z : I) (flag : I → Bool) (m : ℕ)
    (hm : 1 ≤ (m:ℝ) * Real.sqrt ((PortWord.bind w flag U hU).prob 1 (Ket z) true)) :
    1/4 ≤ (∑ k ∈ Finset.range m,
      (PortWord.bind (amplify w z flag k) flag U hU).prob 1 (Ket z) true)/m := by
  have he : (PortWord.bind w flag U hU).prob 1 (Ket z) true =
      MeasureProb (preparedAAState (PortWord.matrix U w) z)
        (Finset.univ.filter fun i => flag i = true) := by
    rw [Program.prob, PortWord.run_bind]
    rfl
  have h := (prepared_aa_component_masses _ z
    (Finset.univ.filter fun i => flag i = true) (PortWord.unitary hU w)).2.2.2.2
  rw [← he] at h
  rcases h.1.eq_or_lt with ha | ha
  · rw [← ha, Real.sqrt_zero, mul_zero] at hm
    exact False.elim (not_le.mpr zero_lt_one hm)
  simp_rw [prob_amplify hU]
  exact meanSuccess_ge_quarter ha h.2 hm

end Qatlib.Concepts.AmplitudeCore.CountedPower
