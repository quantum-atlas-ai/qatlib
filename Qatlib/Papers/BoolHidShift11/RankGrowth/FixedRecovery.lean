/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.BoolHidShift11.ShiftSample.SampleCircuit
public import Qatlib.Papers.BettiNumber25.MainResults.Estimators.EventMass

@[expose] public section

/-!
# Fixed-budget recovery from Boolean hidden-shift samples

[GavinskyRoettelerRoland2011], Theorem 1, uses equations obtained by a
two-query Fourier sampling circuit. We use independent unamplified samples
and solve the resulting system by a finite uniqueness check. A direction's
influence is exactly the probability of excluding the corresponding wrong
shift on one sample, giving a finite failure bound and exact query count.
-/

set_option autoImplicit false
set_option maxHeartbeats 450000

noncomputable section

namespace Qatlib.Papers.BoolHidShift11.RankGrowth

open scoped BigOperators
open Qatlib.Foundations.PureStateMath
open Qatlib.Papers.BoolHidShift11.InputModel.BHSPModel
open Qatlib.Papers.BoolHidShift11.ShiftSample
open Qatlib.Papers.BoolHidShift11.ShiftSample.InfluenceFourier
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.ProbabilityCore.Concentration
open Qatlib.Papers.BettiNumber25.MainResults.Estimators

variable {n : ℕ}

/-- The frequency marginal of the source's two-query sampling circuit. -/
def frequencyLaw (inst : BHSPInstance n) : FinDist (Reg n) where
  prob u := (fourierCoef (signedFun inst.f) u) ^ 2
  nonneg _ := sq_nonneg _
  sum_one := sum_sq_fourier _ (SampleMath.signedSquare inst.f)

/-- A frequency from the marginal carries its measured answer bit, the
parity against the hidden shift. -/
def observedEquations {shots : ℕ} (shift : Reg n) (ω : Fin shots → Reg n) :
    Fin shots → Bool × Reg n :=
  fun i => (parityDot shift (ω i), ω i)

/-- The marginal with its answer-bit label is exactly the joint Born law. -/
theorem equation_label_born (inst : BHSPInstance n) (b : Bool) (u : Reg n) :
    BornProb (GateModel.output inst.f inst.g) (b, u) =
      if b = parityDot inst.shift u then (frequencyLaw inst).prob u else 0 :=
  SampleCircuit.bornLaw inst b u

/-- Enumerate the Boolean registers without any choice-based conversions. -/
def allRegisters : (width : ℕ) → List (Reg width)
  | 0 => [ZeroStr 0]
  | width + 1 => ((allRegisters width).map (Fin.cons false)) ++
      ((allRegisters width).map (Fin.cons true))

/-- The recursive enumeration contains every candidate. -/
theorem mem_allRegisters : ∀ (width : ℕ) (a : Reg width), a ∈ allRegisters width
  | 0, a => List.mem_singleton.mpr (Subsingleton.elim _ _)
  | width + 1, a => by
    rw [allRegisters, List.mem_append]
    cases h : a 0
    · exact Or.inl (List.mem_map.mpr ⟨Fin.tail a, mem_allRegisters _ _, by
        rw [← h, Fin.cons_self_tail]⟩)
    · exact Or.inr (List.mem_map.mpr ⟨Fin.tail a, mem_allRegisters _ _, by
        rw [← h, Fin.cons_self_tail]⟩)

/-- Return the sole value of a nonempty candidate list. -/
def uniqueCandidate : List (Reg n) → Option (Reg n)
  | [] => none
  | a :: as => if as.all (fun b => decide (b = a)) then some a else none

/-- Candidate enumeration consumes only measured equations. The decoder
returns a result precisely when there is a unique consistent shift. -/
def recoverShift {shots : ℕ} (record : Fin shots → Bool × Reg n) : Option (Reg n) :=
  uniqueCandidate ((allRegisters n).filter
    (fun a => decide (∀ i, parityDot a (record i).2 = (record i).1)))

/-- A wrong shift survives a sample if and only if its difference from the
true shift is orthogonal to the measured frequency. -/
theorem agrees_iff_orthogonal (a s u : Reg n) :
    parityDot a u = parityDot s u ↔ parityDot (regXor a s) u = false := by
  have h := chi_xor u a s
  rw [chi_comm u (regXor a s), chi_comm u a, chi_comm u s] at h
  simp only [chi_eq_ite] at h
  rcases ha : parityDot a u <;> rcases hs : parityDot s u <;>
    rcases hr : parityDot (regXor a s) u
  all_goals norm_num [ha, hs, hr] at h
  all_goals norm_num [ha, hs, hr]

/-- Exclusion of all wrong shifts yields a certified unique result. -/
theorem recover_of_no_wrong {shots : ℕ} (s : Reg n) (ω : Fin shots → Reg n)
    (h : ∀ a : Reg n, a ≠ s → ¬ ∀ i, parityDot (regXor a s) (ω i) = false) :
    recoverShift (observedEquations s ω) = some s := by
  let xs := (allRegisters n).filter
    (fun a => decide (∀ i, parityDot a (observedEquations s ω i).2 = (observedEquations s ω i).1))
  have hs : s ∈ xs := by
    exact List.mem_filter.mpr ⟨mem_allRegisters _ _, by simp [observedEquations]⟩
  have huniq (a : Reg n) (ha : a ∈ xs) : a = s := by
    by_contra hne
    have hh := of_decide_eq_true (List.mem_filter.mp ha).2
    exact h a hne (fun i => (agrees_iff_orthogonal a s (ω i)).mp (hh i))
  change uniqueCandidate xs = some s
  cases hl : xs with
  | nil => simp [hl] at hs
  | cons a as =>
    have ha : a = s := huniq a (by simp [hl])
    subst a
    have hall : as.all (fun b => decide (b = s)) = true := by
      apply List.all_eq_true.mpr
      intro y hy
      exact decide_eq_true (huniq y (by simp [hl, hy]))
    simp [uniqueCandidate, hall]

/-- A single sample preserves a specified orthogonal direction with mass
one minus that direction's influence. -/
theorem single_miss (inst : BHSPInstance n) (v : Reg n) :
    eventMass (frequencyLaw inst) (fun u => parityDot v u = false) =
      1 - influence (signedFun inst.f) v := by
  have hcomp (u : Reg n) : (¬ parityDot v u = false) = (parityDot v u = true) := by
    cases parityDot v u <;> simp
  have hset := Finset.sum_filter_add_sum_filter_not
    (s := (Finset.univ : Finset (Reg n))) (p := fun u => parityDot v u = false)
    (f := (frequencyLaw inst).prob)
  simp_rw [hcomp] at hset
  rw [(frequencyLaw inst).sum_one] at hset
  change (∑ u ∈ Finset.univ.filter (fun u => parityDot v u = false),
    (frequencyLaw inst).prob u) = _
  have hinf := SampleMath.crossInfluence _ (SampleMath.signedSquare inst.f) v
  change (∑ u ∈ Finset.univ.filter (fun u => parityDot v u = true),
    (frequencyLaw inst).prob u) = _ at hinf
  linarith

/-- The event that no fresh sample excludes a fixed wrong shift has exact
geometric mass. -/
theorem repeated_miss (inst : BHSPInstance n) (v : Reg n) (shots : ℕ) :
    eventMass (independent (fun _ : Fin shots => frequencyLaw inst))
        (fun ω => ∀ i, parityDot v (ω i) = false) =
      (1 - influence (signedFun inst.f) v) ^ shots := by
  let s := Finset.univ.filter (fun u : Reg n => parityDot v u = false)
  have hset : Finset.univ.filter (fun ω : Fin shots → Reg n =>
        ∀ i, parityDot v (ω i) = false) = Fintype.piFinset (fun _ : Fin shots => s) := by
    ext ω
    simp [s, Fintype.mem_piFinset]
  unfold eventMass
  rw [hset]
  change (∑ ω ∈ Fintype.piFinset (fun _ : Fin shots => s),
    ∏ i, (frequencyLaw inst).prob (ω i)) = _
  rw [← Finset.sum_pow']
  change eventMass (frequencyLaw inst) (fun u => parityDot v u = false) ^ shots = _
  rw [single_miss]

/-- The query cost of independently preparing `shots` copies of the sampling
state and measuring each copy. Each preparation uses its actual gate word. -/
def recoveryQueries (inst : BHSPInstance n) (shots : ℕ) : ℕ :=
  ∑ _ : Fin shots, GateModel.queryCount (GateModel.word inst.f inst.g)

/-- Bounded-error recovery and exact query count. The lower bound `gamma` may
be any uniform bound on the influence of a nonzero direction. -/
theorem recovery_failure_bound (inst : BHSPInstance n) (shots : ℕ) (gamma : ℝ)
    (hγ : ∀ v : Reg n, v ≠ ZeroStr n → gamma ≤ influence (signedFun inst.f) v) :
    let p := independent (fun _ : Fin shots => frequencyLaw inst)
    eventMass p (fun ω => recoverShift (observedEquations inst.shift ω) ≠ some inst.shift) ≤
        ((2 ^ n - 1 : ℕ) : ℝ) * (1 - gamma) ^ shots ∧
      recoveryQueries inst shots = 2 * shots := by
  classical
  let p := independent (fun _ : Fin shots => frequencyLaw inst)
  let wrong := (Finset.univ : Finset (Reg n)).erase inst.shift
  let F := fun (a : Reg n) (ω : Fin shots → Reg n) =>
    ∀ i, parityDot (regXor a inst.shift) (ω i) = false
  have hfail (ω : Fin shots → Reg n) :
      recoverShift (observedEquations inst.shift ω) ≠ some inst.shift →
        ∃ a ∈ wrong, F a ω := by
    intro hbad
    by_contra hnone
    apply hbad
    exact recover_of_no_wrong inst.shift ω
      (fun a ha haf => hnone ⟨a, Finset.mem_erase.mpr ⟨ha, Finset.mem_univ _⟩, haf⟩)
  have hmiss (a : Reg n) (ha : a ∈ wrong) : eventMass p (F a) ≤ (1 - gamma) ^ shots := by
    let v := regXor a inst.shift
    have hv : v ≠ ZeroStr n := fun he =>
      (Finset.mem_erase.mp ha).1 ((regXor_eq_zero_iff a inst.shift).mp he)
    change eventMass p (fun ω => ∀ i, parityDot v (ω i) = false) ≤ _
    rw [show eventMass p (fun ω => ∀ i, parityDot v (ω i) = false) =
        (1 - influence (signedFun inst.f) v) ^ shots from repeated_miss inst v shots]
    have h0 : 0 ≤ 1 - influence (signedFun inst.f) v := by
      rw [← single_miss inst v]
      exact ProbabilityInterfaces.eventMass_nonneg _ _
    exact pow_le_pow_left₀ h0 (sub_le_sub_left (hγ v hv) 1) _
  constructor
  · calc
      _ ≤ eventMass p (fun ω => ∃ a ∈ wrong, F a ω) :=
        ProbabilityInterfaces.eventMass_mono _ _ _ hfail
      _ ≤ ∑ a ∈ wrong, eventMass p (F a) := eventMass_bUnion_le p F wrong
      _ ≤ ∑ _a ∈ wrong, (1 - gamma) ^ shots := Finset.sum_le_sum hmiss
      _ = _ := by
        simp [wrong, Finset.card_erase_of_mem (Finset.mem_univ _), nsmul_eq_mul]
  · simp [recoveryQueries, GateModel.twoQueries, Nat.mul_comm]

/-- A logarithmic shot budget reaches a specified failure probability. -/
theorem recovery_confidence (inst : BHSPInstance n) (shots : ℕ) (gamma delta : ℝ)
    (hγ1 : gamma ≤ 1) (hδ : 0 < delta)
    (hγ : ∀ v : Reg n, v ≠ ZeroStr n → gamma ≤ influence (signedFun inst.f) v)
    (hshots : (n : ℝ) * Real.log 2 - Real.log delta ≤ (shots : ℝ) * gamma) :
    eventMass (independent (fun _ : Fin shots => frequencyLaw inst))
      (fun ω => recoverShift (observedEquations inst.shift ω) ≠ some inst.shift) ≤ delta := by
  have hp : (1 - gamma) ^ shots ≤ Real.exp (-(shots : ℝ) * gamma) := by
    have h := Real.add_one_le_exp (-gamma)
    have hbase : 1 - gamma ≤ Real.exp (-gamma) := by linarith
    have hpow := pow_le_pow_left₀ (sub_nonneg.mpr hγ1) hbase shots
    rw [← Real.exp_nat_mul] at hpow
    simpa only [mul_neg, neg_mul] using hpow
  have hc : (((2 ^ n - 1 : ℕ) : ℝ)) ≤ (2 : ℝ) ^ n := by
    exact_mod_cast (Nat.sub_le (2 ^ n) 1)
  calc
    _ ≤ ((2 ^ n - 1 : ℕ) : ℝ) * (1 - gamma) ^ shots :=
      (recovery_failure_bound inst shots gamma hγ).1
    _ ≤ (2 : ℝ) ^ n * Real.exp (-(shots : ℝ) * gamma) :=
      mul_le_mul hc hp (pow_nonneg (sub_nonneg.mpr hγ1) _) (by positivity)
    _ = Real.exp ((n : ℝ) * Real.log 2 + -(shots : ℝ) * gamma) := by
      rw [Real.exp_add, Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    _ ≤ delta := by
      rw [← Real.exp_log hδ]
      apply Real.exp_le_exp.mpr
      linarith

end Qatlib.Papers.BoolHidShift11.RankGrowth
