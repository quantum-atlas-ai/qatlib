/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabEquiv04.MainResults.ClockPropagation

@[expose] public section

/-!
# Legal-clock compression of the three-local source path

In [AharonovEtAl2007Adiabatic], Claim 3.16, the three-local forward
transition flips one clock bit and leaves the other clock bits alone.
A forward transition between two legal unary configurations can only
connect adjacent clock times. Thus the two physical paths have the same
compression to the legal-clock coordinates.
-/

set_option autoImplicit false
noncomputable section

open Matrix
open Qatlib.Papers.AdiabEquiv04.MainResults.Model

namespace Qatlib.Papers.AdiabEquiv04.MainResults

/-- The clock-bit forward term in §3.2.1 preserves every spectator clock bit. -/
def sourceForwardThree {n L : ℕ} (U : Matrix (CompBasis n) (CompBasis n) ℂ)
    (l : Fin L) : Matrix (TotalBasis n L) (TotalBasis n L) ℂ :=
  localClockPairOp l (fun c => c l = 1) (fun c => c l = 0) U

/-- The three-local source block keeps the clock diagonal and relaxes both transitions. -/
def sourcePropThree {n L : ℕ} (hL : 2 ≤ L) (U : Matrix (CompBasis n) (CompBasis n) ℂ) (l : Fin L) :
    Hamiltonian (TotalBasis n L) :=
  let P := prevPattern n L hL l
  let Q := nextPattern n L hL l
  let F := sourceForwardThree U l
  ⟨basisProj (liftClock n L P) + basisProj (liftClock n L Q) - F - Fᴴ, by
    rw [sub_sub]
    exact ((basisProj_isHermitian _).add (basisProj_isHermitian _)).sub
      (Matrix.isHermitian_add_transpose_self F)⟩

/-- The final three-local source Hamiltonian includes the enlarged illegal-clock penalty. -/
def sourceFinalThree (n L : ℕ) (hL : 2 ≤ L) (gates : GateSeq n) (J : ℝ) :
    Hamiltonian (TotalBasis n L) :=
  let terms := fun l : Fin L => (sourcePropThree hL (gateMatrix (gates l)) l).mat
  ⟨(1 / 2 : ℂ) • (∑ l, terms l) + Hinput n L hL + J • Hclock n L hL,
    (((matSum_isHermitian terms (fun l => (sourcePropThree hL (gateMatrix (gates l)) l).herm)).smul
      half_isSelfAdjoint).add (Hinput_isHermitian n L hL)).add
        ((Hclock_isHermitian n L hL).smul (star_trivial J))⟩

/-- The three-local path interpolates between the two penalized physical endpoints. -/
def sourcePathThree (n L : ℕ) (hL : 2 ≤ L) (gates : GateSeq n) (J s : ℝ) :
    Hamiltonian (TotalBasis n L) :=
  Hamiltonian.path (Hinit3 n L hL J) (sourceFinalThree n L hL gates J) s

/-- Two legal clocks joined by a forward local flip are the two adjacent clock times. -/
private theorem adjacent_times {L : ℕ} (l : Fin L) (a b : Fin (L + 1))
    (hs : ClockSpectatorsAgree l (legalClock L a) (legalClock L b))
    (ha : l.val < a.val) (hb : b.val ≤ l.val) : a = l.succ ∧ b = l.castSucc := by
  have hb' : b.val = l.val := by
    by_contra hn
    have hk : b.val < l.val := lt_of_le_of_ne hb hn
    let k : Fin L := ⟨b.val, hk.trans l.isLt⟩
    have hkl : k ≠ l := fun h => hn (congrArg Fin.val h)
    have h := hs k hkl
    simp [legalClock, k, hk.trans ha] at h
  have ha' : a.val = l.val + 1 := by
    by_contra hn
    have hk : l.val + 1 < a.val := by omega
    let k : Fin L := ⟨l.val + 1, by have := a.isLt; omega⟩
    have hkl : k ≠ l := by
      intro h
      have := congrArg Fin.val h
      simp [k] at this
    have h := hs k hkl
    have hnot : ¬ l.val + 1 < b.val := by omega
    simp [legalClock, k, hk, hnot] at h
  exact ⟨Fin.ext ha', Fin.ext hb'⟩

/-- The five-local diagonal selectors hold at their corresponding adjacent clock times. -/
private theorem adjacent_patterns {n L : ℕ} (hL : 2 ≤ L) (l : Fin L) :
    nextPattern n L hL l (legalClock L l.succ) ∧
      prevPattern n L hL l (legalClock L l.castSucc) := by
  by_cases h0 : l.val = 0
  · simp [prevPattern, nextPattern, h0, legalClock]
  · by_cases hl : l.val = L - 1
    · have ha : L - 2 < l.val := by omega
      have hb : L - 1 < l.val + 1 := by omega
      simp only [prevPattern, nextPattern, dite_eq_right h0, dite_eq_left hl]
      simp [legalClock, ha, hb]
      omega
    · have ha : l.val - 1 < l.val := by omega
      have hb : l.val - 1 < l.val + 1 := by omega
      simp [prevPattern, nextPattern, h0, hl, legalClock, ha, hb]

/-- The previous clock selector requires the changing bit to be zero. -/
private theorem prev_bit {n L : ℕ} (hL : 2 ≤ L) (l : Fin L) (c : ClockBasis L)
    (h : prevPattern n L hL l c) : c l = 0 := by
  unfold prevPattern at h
  split at h
  next h0 =>
    have he : (⟨0, by omega⟩ : Fin L) = l := Fin.ext h0.symm
    exact he ▸ h.1
  next =>
    split at h
    next hl =>
      have he : (⟨L - 1, by omega⟩ : Fin L) = l := Fin.ext hl.symm
      exact he ▸ h.2
    next => exact h.2.1

/-- The next clock selector requires the changing bit to be one. -/
private theorem next_bit {n L : ℕ} (hL : 2 ≤ L) (l : Fin L) (c : ClockBasis L)
    (h : nextPattern n L hL l c) : c l = 1 := by
  unfold nextPattern at h
  split at h
  next h0 =>
    have he : (⟨0, by omega⟩ : Fin L) = l := Fin.ext h0.symm
    exact he ▸ h.1
  next =>
    split at h
    next hl =>
      have he : (⟨L - 1, by omega⟩ : Fin L) = l := Fin.ext hl.symm
      exact he ▸ h.2
    next => exact h.2.1

/-- The relaxed and original forward transitions agree in every legal clock entry. -/
theorem source_forward_three_legal {n L : ℕ} (hL : 2 ≤ L)
    (U : Matrix (CompBasis n) (CompBasis n) ℂ) (l : Fin L) (x y : TotalBasis n L)
    (hx : legalClockProp n L x) (hy : legalClockProp n L y) :
    sourceForwardThree U l x y =
      localClockPairOp l (nextPattern n L hL l) (prevPattern n L hL l) U x y := by
  classical
  by_cases hs : ClockSpectatorsAgree l x.2 y.2
  · have he : (x.2 l = 1 ∧ y.2 l = 0) ↔ (nextPattern n L hL l x.2 ∧ prevPattern n L hL l y.2) := by
      constructor
      · rintro ⟨hxa, hyb⟩
        obtain ⟨a, ha⟩ := hx
        obtain ⟨b, hb⟩ := hy
        rw [ha, hb] at hs ⊢
        rw [ha] at hxa
        rw [hb] at hyb
        have hla : l.val < a.val := by
          by_contra h
          simp [legalClock, h] at hxa
        have hlb : b.val ≤ l.val := by
          by_contra! h
          simp [legalClock, h] at hyb
        obtain ⟨rfl, rfl⟩ := adjacent_times l a b hs hla hlb
        exact adjacent_patterns hL l
      · exact fun h => ⟨next_bit hL l x.2 h.1, prev_bit hL l y.2 h.2⟩
    simp [sourceForwardThree, localClockPairOp, clockPairOp, hs, he]
  · simp [sourceForwardThree, localClockPairOp, hs]

/-- The completed forward and backward three-local propagation agrees on legal clock entries. -/
theorem source_prop_three_legal {n L : ℕ} (hL : 2 ≤ L)
    (U : Matrix (CompBasis n) (CompBasis n) ℂ) (l : Fin L) (x y : TotalBasis n L)
    (hx : legalClockProp n L x) (hy : legalClockProp n L y) :
    (sourcePropThree hL U l).mat x y = (sourceProp hL U l).mat x y := by
  simp only [sourcePropThree, sourceProp, Matrix.sub_apply, Matrix.conjTranspose_apply,
    source_forward_three_legal hL U l x y hx hy, source_forward_three_legal hL U l y x hy hx]

/-- Enlarging the illegal-clock penalty does not change any legal entry. -/
private theorem clock_penalty_legal_zero {n L : ℕ} (hL : 2 ≤ L) (x y : TotalBasis n L)
    (hx : legalClockProp n L x) : Hclock n L hL x y = 0 := by
  obtain ⟨a, ha⟩ := hx
  unfold Hclock
  rw [Matrix.sum_apply]
  apply Finset.sum_eq_zero
  intro i _
  have hp : ¬ (x.2 ⟨i.val, by omega⟩ = 0 ∧ x.2 ⟨i.val + 1, by omega⟩ = 1) := by
    rw [ha]
    intro h
    by_cases h₀ : i.val < a.val
    · simp [legalClock, h₀] at h
    · have h₁ : ¬ i.val + 1 < a.val := by omega
      simp [legalClock, h₁] at h
  simp [basisProj, hp]

/-- Coordinate compression retains exactly the entries between legal coordinates. -/
private theorem compression_entry {ι : Type} [Fintype ι] [DecidableEq ι]
    (P : ι → Prop) [DecidablePred P] (H : Hamiltonian ι) (x y : ι) :
    compress P H x y = if P x ∧ P y then H.mat x y else 0 := by
  have left : (basisProj P * H.mat) x y = if P x then H.mat x y else 0 := by
    rw [Matrix.mul_apply, Finset.sum_eq_single x]
    · by_cases hx : P x <;> simp [basisProj, hx]
    · intro z _ hz
      simp [basisProj, Ne.symm hz]
    · simp
  rw [compress, Matrix.mul_apply, Finset.sum_eq_single y]
  · by_cases hx : P x <;> by_cases hy : P y <;> simp [basisProj, left, hx, hy]
  · intro z _ hz
    simp [basisProj, hz]
  · simp

/-- Claim 3.16 for the original physical three-local and five-local Hamiltonians. -/
theorem source_three_compression {n L : ℕ} (hL : 2 ≤ L) (gates : GateSeq n) (J s : ℝ) :
    compress (legalClockProp n L) (sourcePathThree n L hL gates J s) =
      compress (legalClockProp n L) (sourcePath n L hL gates s) := by
  ext x y
  rw [compression_entry, compression_entry]
  by_cases h : legalClockProp n L x ∧ legalClockProp n L y
  · simp only [ite_eq_left h]
    have hc := clock_penalty_legal_zero hL x y h.1
    have hs :
        (∑ l : Fin L, (sourcePropThree hL (gateMatrix (gates l)) l).mat) x y =
          (∑ l : Fin L, (sourceProp hL (gateMatrix (gates l)) l).mat) x y := by
      simp only [Matrix.sum_apply]
      apply Finset.sum_congr rfl
      intro l _
      exact source_prop_three_legal hL _ l x y h.1 h.2
    simp only [sourcePathThree, sourcePath, Hamiltonian.path, Hamiltonian.add, Hamiltonian.realSmul,
      Hinit3, Hinit, Jclock, sourceFinalThree, sourceFinal, Matrix.add_apply, Matrix.smul_apply,
      hc, smul_zero, add_zero, hs]
  · simp [h]

end Qatlib.Papers.AdiabEquiv04.MainResults
