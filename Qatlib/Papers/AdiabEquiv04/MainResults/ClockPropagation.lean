/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabEquiv04.MainResults.Model.HistoryProperties

@[expose] public section

/-!
# Clock propagation with identity on spectator wires

In [AharonovEtAl2007Adiabatic], Eqs. (5) and (6) act on the indicated clock
sites and by identity on the remaining clock sites. The matrix entries therefore
require unchanged spectator bits. This condition makes the forward term take
the legal unary clock at time `l` to the legal unary clock at time `l+1`.
The final declaration gives a finite witness for the omission of this condition
in the locked model.
-/

set_option autoImplicit false
noncomputable section

open Matrix
open scoped BigOperators
open Qatlib.Papers.AdiabEquiv04.MainResults.Model

namespace Qatlib.Papers.AdiabEquiv04.MainResults

/-- Whether two clock configurations agree outside the indicated bit. -/
def ClockSpectatorsAgree {L : ℕ} (l : Fin L) (c d : ClockBasis L) : Prop :=
  ∀ k : Fin L, k ≠ l → c k = d k

/-- The clock transition whose off-support clock bits carry an identity factor. -/
def localClockPairOp {n L : ℕ} (l : Fin L) (pBr pKet : ClockBasis L → Prop)
    [DecidablePred pBr] [DecidablePred pKet] (U : Matrix (CompBasis n) (CompBasis n) ℂ) :
    Matrix (TotalBasis n L) (TotalBasis n L) ℂ := by
  classical
  exact fun x y => if ClockSpectatorsAgree l x.2 y.2 then clockPairOp pBr pKet U x y else 0

/-- The adjoint reverses the clock transition and adjoints the computational action. -/
theorem local_clock_pair_adjoint {n L : ℕ} (l : Fin L) (pBr pKet : ClockBasis L → Prop)
    [DecidablePred pBr] [DecidablePred pKet] (U : Matrix (CompBasis n) (CompBasis n) ℂ) :
    (localClockPairOp l pBr pKet U)ᴴ = localClockPairOp l pKet pBr Uᴴ := by
  classical
  ext x y
  have hcomm : ClockSpectatorsAgree l y.2 x.2 ↔ ClockSpectatorsAgree l x.2 y.2 :=
    ⟨fun h k hk => (h k hk).symm, fun h k hk => (h k hk).symm⟩
  rw [Matrix.conjTranspose_apply]
  by_cases h : ClockSpectatorsAgree l x.2 y.2
  · simpa only [localClockPairOp, ite_eq_left h, ite_eq_left (hcomm.mpr h),
      Matrix.conjTranspose_apply] using
      congrFun (congrFun (clockPairOp_conjTranspose pBr pKet U) x) y
  · simp [localClockPairOp, h, hcomm]

/-- The computational vector with a single fixed configuration of the clock register. -/
def clockTagged {n L : ℕ} (c : ClockBasis L) (ψ : Vector (CompBasis n)) :
    Vector (TotalBasis n L) :=
  fun p => if p.2 = c then ψ p.1 else 0

open scoped Classical in
/-- A transition on a fixed clock configuration reduces to the given computational action
at exactly the compatible clock rows. -/
private theorem local_clock_pair_mulVec {n L : ℕ} (l : Fin L)
    (pBr pKet : ClockBasis L → Prop) [DecidablePred pBr] [DecidablePred pKet]
    (U : Matrix (CompBasis n) (CompBasis n) ℂ) (c : ClockBasis L)
    (ψ : Vector (CompBasis n)) (x : TotalBasis n L) :
    (localClockPairOp l pBr pKet U *ᵥ clockTagged c ψ) x =
      if ClockSpectatorsAgree l x.2 c ∧ (pBr x.2 ∧ pKet c) then (U *ᵥ ψ) x.1 else 0 := by
  classical
  unfold Matrix.mulVec dotProduct
  rw [Fintype.sum_prod_type]
  by_cases h : ClockSpectatorsAgree l x.2 c ∧ (pBr x.2 ∧ pKet c)
  · rw [ite_eq_left h]
    apply Finset.sum_congr rfl
    intro y _
    rw [Finset.sum_eq_single c]
    · simp [localClockPairOp, clockPairOp, clockTagged, h.1, h.2]
    · intro z _ hz
      simp [clockTagged, hz]
    · simp
  · rw [ite_eq_right h]
    apply Finset.sum_eq_zero
    intro y _
    apply Finset.sum_eq_zero
    intro z _
    by_cases hz : z = c
    · subst z
      by_cases ha : ClockSpectatorsAgree l x.2 c
      · have hp : ¬ (pBr x.2 ∧ pKet c) := fun hc => h ⟨ha, hc⟩
        simp [localClockPairOp, clockPairOp, ha, hp]
      · simp [localClockPairOp, ha]
    · simp [clockTagged, hz]

/-- Every previous-pattern test forces the changing clock bit to zero. -/
private theorem prev_pattern_bit {n L : ℕ} (hL : 2 ≤ L) (l : Fin L) (c : ClockBasis L)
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

/-- Every next-pattern test forces the changing clock bit to one. -/
private theorem next_pattern_bit {n L : ℕ} (hL : 2 ≤ L) (l : Fin L) (c : ClockBasis L)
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

/-- The local patterns in Eqs. (5) and (6) hold on the two adjacent legal clock times. -/
private theorem legal_clock_patterns {n L : ℕ} (hL : 2 ≤ L) (l : Fin L) :
    prevPattern n L hL l (legalClock L l) ∧
      nextPattern n L hL l (legalClock L (l.val + 1)) := by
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

/-- Advancing a legal unary clock preserves all bits except the currently flipped clock bit. -/
private theorem legal_clock_spectators {L : ℕ} (l : Fin L) :
    ClockSpectatorsAgree l (legalClock L (l.val + 1)) (legalClock L l) := by
  intro k hk
  have hne : k.val ≠ l.val := fun he => hk (Fin.ext he)
  have he : k.val < l.val + 1 ↔ k.val < l.val := by omega
  simp [legalClock, he]

/-- A legal source before a step is carried to the unique next legal clock, with computational
action `U`, by the source forward term of Eqs. (5) and (6). -/
theorem local_clock_forward {n L : ℕ} (hL : 2 ≤ L) (l : Fin L)
    (U : Matrix (CompBasis n) (CompBasis n) ℂ) (ψ : Vector (CompBasis n)) :
    localClockPairOp l (nextPattern n L hL l) (prevPattern n L hL l) U *ᵥ
      clockTagged (legalClock L l) ψ = clockTagged (legalClock L (l.val + 1)) (U *ᵥ ψ) := by
  classical
  funext x
  rw [local_clock_pair_mulVec]
  have hpatterns := legal_clock_patterns (n := n) hL l
  have he : (ClockSpectatorsAgree l x.2 (legalClock L l) ∧
      (nextPattern n L hL l x.2 ∧ prevPattern n L hL l (legalClock L l))) ↔
      x.2 = legalClock L (l.val + 1) := by
    constructor
    · rintro ⟨ha, hb, _⟩
      funext k
      by_cases hk : k = l
      · subst k
        simpa [legalClock] using next_pattern_bit hL l x.2 hb
      · exact (ha k hk).trans (legal_clock_spectators l k hk).symm
    · intro hx
      rw [hx]
      exact ⟨legal_clock_spectators l, hpatterns.2, hpatterns.1⟩
  simp [clockTagged, he]

/-- A legal source after a step is carried to the unique preceding legal clock, with the
specified computational action, by the source reverse term of Eqs. (5) and (6). -/
theorem local_clock_reverse {n L : ℕ} (hL : 2 ≤ L) (l : Fin L)
    (U : Matrix (CompBasis n) (CompBasis n) ℂ) (ψ : Vector (CompBasis n)) :
    localClockPairOp l (prevPattern n L hL l) (nextPattern n L hL l) U *ᵥ
      clockTagged (legalClock L (l.val + 1)) ψ = clockTagged (legalClock L l) (U *ᵥ ψ) := by
  classical
  funext x
  rw [local_clock_pair_mulVec]
  have hpatterns := legal_clock_patterns (n := n) hL l
  have he : (ClockSpectatorsAgree l x.2 (legalClock L (l.val + 1)) ∧
      (prevPattern n L hL l x.2 ∧ nextPattern n L hL l (legalClock L (l.val + 1)))) ↔
      x.2 = legalClock L l := by
    constructor
    · rintro ⟨ha, hb, _⟩
      funext k
      by_cases hk : k = l
      · subst k
        simpa [legalClock] using prev_pattern_bit hL l x.2 hb
      · exact (ha k hk).trans (legal_clock_spectators l k hk)
    · intro hx
      rw [hx]
      exact ⟨fun k hk => (legal_clock_spectators l k hk).symm, hpatterns.1, hpatterns.2⟩
  simp [clockTagged, he]

/-- Once the global clock is legal, the previous-pattern test selects precisely time `l`. -/
private theorem legal_previous_time {n L : ℕ} (hL : 2 ≤ L) (l : Fin L) (t : Fin (L + 1)) :
    prevPattern n L hL l (legalClock L t) ↔ t = l.castSucc := by
  unfold prevPattern
  split
  next h0 =>
    have he : l.castSucc = ⟨0, by omega⟩ := Fin.ext h0
    rw [he]
    constructor
    · intro h
      have ha := h.1
      change (if 0 < t.val then (1 : Fin 2) else 0) = 0 at ha
      apply Fin.ext
      change t.val = 0
      by_contra hn
      simp [Nat.pos_of_ne_zero hn] at ha
    · rintro rfl
      simp [legalClock]
  · split <;> (simp [legalClock, Fin.ext_iff]; omega)

/-- Once the global clock is legal, the next-pattern test selects precisely time `l + 1`. -/
private theorem legal_next_time {n L : ℕ} (hL : 2 ≤ L) (l : Fin L) (t : Fin (L + 1)) :
    nextPattern n L hL l (legalClock L t) ↔ t = l.succ := by
  unfold nextPattern
  split
  next h0 =>
    have he : l.succ = ⟨1, by omega⟩ := Fin.ext (by simp [Fin.val_succ, h0])
    rw [he]
    constructor
    · intro h
      have ha := h.1
      have hb := h.2
      change (if 0 < t.val then (1 : Fin 2) else 0) = 1 at ha
      change (if 1 < t.val then (1 : Fin 2) else 0) = 0 at hb
      have hpos : 0 < t.val := by
        by_contra hn
        simp [hn] at ha
      have hle : ¬ 1 < t.val := by
        intro hp
        simp [hp] at hb
      apply Fin.ext
      change t.val = 1
      omega
    · rintro rfl
      simp [legalClock]
  · split <;> (simp [legalClock, Fin.ext_iff]; omega)

/-- A clock projection acts on a fixed clock vector by the scalar test at its clock label. -/
private theorem clock_tagged_projection {n L : ℕ} (P : ClockBasis L → Prop) [DecidablePred P]
    (c : ClockBasis L) (ψ : Vector (CompBasis n)) :
    basisProj (liftClock n L P) *ᵥ clockTagged c ψ = if P c then clockTagged c ψ else 0 := by
  funext x
  rw [basisProj_mulVec]
  by_cases h : x.2 = c
  · by_cases hc : P c <;> simp [clockTagged, liftClock, h, hc]
  · by_cases hc : P c <;> simp [clockTagged, liftClock, h, hc]

/-- A transition annihilates a fixed-clock vector when its column predicate fails. -/
private theorem clock_pair_inactive {n L : ℕ} (l : Fin L)
    (p q : ClockBasis L → Prop) [DecidablePred p] [DecidablePred q]
    (U : Matrix (CompBasis n) (CompBasis n) ℂ) (c : ClockBasis L)
    (ψ : Vector (CompBasis n)) (hc : ¬ q c) :
    localClockPairOp l p q U *ᵥ clockTagged c ψ = 0 := by
  funext x
  rw [local_clock_pair_mulVec]
  simp [hc]

/-- The Hermitian propagation block of Eqs. (5) and (6), with the identity on spectator
clock wires included in both moving terms. -/
def sourceProp {n L : ℕ} (hL : 2 ≤ L) (U : Matrix (CompBasis n) (CompBasis n) ℂ) (l : Fin L) :
    Hamiltonian (TotalBasis n L) :=
  let P := prevPattern n L hL l
  let Q := nextPattern n L hL l
  let F := localClockPairOp l Q P U
  ⟨basisProj (liftClock n L P) + basisProj (liftClock n L Q) - F - Fᴴ, by
    rw [sub_sub]
    exact ((basisProj_isHermitian _).add (basisProj_isHermitian _)).sub
      (Matrix.isHermitian_add_transpose_self F)⟩

/-- The source propagation block acts as a two-time edge on a legal clock basis vector.
It preserves the computational amplitudes on the diagonal and applies `U` or `Uᴴ`
on the forward or reverse edge. -/
theorem source_prop_on_legal_clock {n L : ℕ} (hL : 2 ≤ L)
    (U : Matrix (CompBasis n) (CompBasis n) ℂ) (l : Fin L) (t : Fin (L + 1))
    (ψ : Vector (CompBasis n)) :
    (sourceProp hL U l).mat *ᵥ clockTagged (legalClock L t) ψ =
      if t = l.castSucc then clockTagged (legalClock L t) ψ -
        clockTagged (legalClock L l.succ) (U *ᵥ ψ)
      else if t = l.succ then clockTagged (legalClock L t) ψ -
        clockTagged (legalClock L l.castSucc) (Uᴴ *ᵥ ψ)
      else 0 := by
  let P := prevPattern n L hL l
  let Q := nextPattern n L hL l
  let c := legalClock L t
  have hp : P c ↔ t = l.castSucc := legal_previous_time hL l t
  have hq : Q c ↔ t = l.succ := legal_next_time hL l t
  change (basisProj (liftClock n L P) + basisProj (liftClock n L Q) -
    localClockPairOp l Q P U - (localClockPairOp l Q P U)ᴴ) *ᵥ clockTagged c ψ = _
  rw [local_clock_pair_adjoint, Matrix.sub_mulVec, Matrix.sub_mulVec, Matrix.add_mulVec,
    clock_tagged_projection, clock_tagged_projection]
  by_cases ht : t = l.castSucc
  · have hn : t ≠ l.succ := by
      intro he
      have h := congrArg Fin.val (ht.symm.trans he)
      simp at h
    have hpc := hp.mpr ht
    have hqc : ¬ Q c := fun h => hn (hq.mp h)
    have hf : localClockPairOp l Q P U *ᵥ clockTagged c ψ =
        clockTagged (legalClock L l.succ) (U *ᵥ ψ) := by
      subst t
      exact local_clock_forward hL l U ψ
    rw [ite_eq_left ht]
    simp only [ite_eq_left hpc, ite_eq_right hqc, hf,
      clock_pair_inactive l P Q Uᴴ c ψ hqc, add_zero, sub_zero]
    rfl
  · by_cases hn : t = l.succ
    · have hpc : ¬ P c := fun h => ht (hp.mp h)
      have hqc := hq.mpr hn
      have hr : localClockPairOp l P Q Uᴴ *ᵥ clockTagged c ψ =
          clockTagged (legalClock L l.castSucc) (Uᴴ *ᵥ ψ) := by
        subst t
        exact local_clock_reverse hL l Uᴴ ψ
      rw [ite_eq_right ht, ite_eq_left hn]
      simp only [ite_eq_right hpc, ite_eq_left hqc, hr,
        clock_pair_inactive l Q P U c ψ hpc, zero_add, sub_zero]
      rfl
    · have hpc : ¬ P c := fun h => ht (hp.mp h)
      have hqc : ¬ Q c := fun h => hn (hq.mp h)
      simp only [ite_eq_right ht, ite_eq_right hn, ite_eq_right hpc, ite_eq_right hqc,
        clock_pair_inactive l Q P U c ψ hpc, clock_pair_inactive l P Q Uᴴ c ψ hqc,
        zero_add, sub_zero]

/-- The final Hamiltonian of the five-local construction, using the propagation terms with
their original spectator identities. The clock and input penalties are the original projections. -/
def sourceFinal (n L : ℕ) (hL : 2 ≤ L) (gates : GateSeq n) : Hamiltonian (TotalBasis n L) :=
  let terms := fun l : Fin L => (sourceProp hL (gateMatrix (gates l)) l).mat
  ⟨(1 / 2 : ℂ) • (∑ l, terms l) + Hinput n L hL + Hclock n L hL,
    (((matSum_isHermitian terms (fun l => (sourceProp hL (gateMatrix (gates l)) l).herm)).smul
      half_isSelfAdjoint).add (Hinput_isHermitian n L hL)).add (Hclock_isHermitian n L hL)⟩

/-- The source affine path of Eq. (4) with all spectator identities in Eq. (5) and Eq. (6). -/
def sourcePath (n L : ℕ) (hL : 2 ≤ L) (gates : GateSeq n) (s : ℝ) :
    Hamiltonian (TotalBasis n L) :=
  Hamiltonian.path (Hinit n L hL) (sourceFinal n L hL gates) s

/-- The clock penalty is zero on every unary clock configuration. -/
theorem clock_penalty_on_history {n L : ℕ} (hL : 2 ≤ L) (gates : GateSeq n)
    (t : Fin (L + 1)) : Hclock n L hL *ᵥ gamma gates t = 0 := by
  classical
  unfold Hclock
  rw [finset_sum_mulVec]
  apply Finset.sum_eq_zero
  intro i _
  let P : ClockBasis L → Prop := fun c =>
    c ⟨i.val, by omega⟩ = 0 ∧ c ⟨i.val + 1, by omega⟩ = 1
  have hP : ¬ P (legalClock L t) := by
    rintro ⟨ha, hb⟩
    simp [legalClock] at ha hb
    omega
  change basisProj (liftClock n L P) *ᵥ clockTagged (legalClock L t) (alpha gates t) = 0
  rw [clock_tagged_projection, ite_eq_right hP]

/-- The input penalty is zero on every history vector of the original circuit.
At time zero it checks the all-zero input, and at positive times it is disabled. -/
theorem input_penalty_on_history {n L : ℕ} (hL : 2 ≤ L) (gates : GateSeq n)
    (t : Fin (L + 1)) : Hinput n L hL *ᵥ gamma gates t = 0 := by
  classical
  by_cases ht : t.val = 0
  · have he : t = ⟨0, by omega⟩ := Fin.ext ht
    rw [he]
    exact Hinput_mulVec_gamma0 n L hL gates
  · have hb : legalClock L t ⟨0, by omega⟩ = 1 := by
      simp [legalClock, Nat.pos_of_ne_zero ht]
    unfold Hinput
    rw [finset_sum_mulVec]
    apply Finset.sum_eq_zero
    intro q _
    funext x
    rw [basisProj_mulVec]
    by_cases hx : x.2 = legalClock L t
    · simp [hx, hb]
    · simp [gamma, hx]

/-- The two penalties and the initial-clock term give the exact diagonal action of Eq. (7)
on every physical history basis vector. -/
theorem initial_on_history {n L : ℕ} (hL : 2 ≤ L) (gates : GateSeq n)
    (t : Fin (L + 1)) : (Hinit n L hL).mat *ᵥ gamma gates t =
      if t.val = 0 then 0 else gamma gates t := by
  change (Hclockinit n L hL + Hinput n L hL + Hclock n L hL) *ᵥ gamma gates t = _
  rw [Matrix.add_mulVec, Matrix.add_mulVec, input_penalty_on_history hL,
    clock_penalty_on_history hL, add_zero, add_zero]
  let P : ClockBasis L → Prop := fun c => c ⟨0, by omega⟩ = 1
  change basisProj (liftClock n L P) *ᵥ clockTagged (legalClock L t) (alpha gates t) = _
  rw [clock_tagged_projection]
  have hP : P (legalClock L t) ↔ 0 < t.val := by
    dsimp [P]
    simp [legalClock]
  by_cases ht : t.val = 0
  · have hn : ¬ P (legalClock L t) := fun h => by simpa [ht] using hP.mp h
    rw [ite_eq_right hn, ite_eq_left ht]
  · rw [ite_eq_left (hP.mpr (Nat.pos_of_ne_zero ht)), ite_eq_right ht]
    rfl

/-- The matrix whose columns are the actual unary-clock history basis vectors. -/
def historyEmbedding {n L : ℕ} (gates : GateSeq n) :
    Matrix (TotalBasis n L) (Fin (L + 1)) ℂ :=
  fun x t => gamma gates t x

/-- The initial physical Hamiltonian intertwines the history basis with Eq. (7). -/
theorem initial_history_intertwines {n L : ℕ} (hL : 2 ≤ L) (gates : GateSeq n) :
    (Hinit n L hL).mat * historyEmbedding gates = historyEmbedding gates * S0Init L := by
  ext x t
  have h := congrFun (initial_on_history hL gates t) x
  change (∑ y, (Hinit n L hL).mat x y * gamma gates t y) =
    (∑ j, gamma gates j x * S0Init L j t)
  change (∑ y, (Hinit n L hL).mat x y * gamma gates t y) =
    (if t.val = 0 then 0 else gamma gates t) x at h
  rw [h, Finset.sum_eq_single t]
  · by_cases ht : t.val = 0 <;> simp [S0Init, ht]
  · intro j _ hj
    simp [S0Init, hj]
  · simp

/-- The two-wire identity gate used in the diagnostic circuit. -/
private def identityGates : GateSeq 2 := fun _ =>
  { i := 0, j := 1, hij := by decide, W := 1, unitary := one_mem _ }

/-- The configuration with computational zero and clock `101`. -/
private def illegalTarget : TotalBasis 2 3 :=
  (fun _ => 0, fun k => if k = (1 : Fin 3) then 0 else 1)

/-- The all-zero configuration is the time-zero history coordinate of the diagnostic circuit. -/
private def initialPoint : TotalBasis 2 3 := (fun _ => 0, fun _ => 0)

/-- The clock `101` cannot coincide with any legal unary clock configuration. -/
private theorem illegal_target_clock (t : ℕ) : illegalTarget.2 ≠ legalClock 3 t := by
  intro he
  have h1 := congrFun he (1 : Fin 3)
  have h2 := congrFun he (2 : Fin 3)
  have ht1 : ¬ 1 < t := by
    intro ht
    norm_num [illegalTarget, legalClock, ht] at h1
  have ht2 : 2 < t := by
    by_contra ht
    norm_num [illegalTarget, legalClock, ht] at h2
  omega

/-- The locked propagation entry from `000` to `101` comes from its first step alone. -/
private theorem locked_prop_entry (l : Fin 3) :
    Hprop 2 3 (by decide) (gateMatrix (identityGates l)) l illegalTarget initialPoint =
      if l = 0 then -1 else 0 := by
  have hne : illegalTarget ≠ initialPoint := by
    intro he
    have h := congrFun (congrArg Prod.snd he) (0 : Fin 3)
    norm_num [illegalTarget, initialPoint] at h
  unfold Hprop
  simp only [Matrix.sub_apply, Matrix.add_apply, basisProj, hne, false_and, ite_false, zero_add]
  fin_cases l <;>
    norm_num [clockPairOp, prevPattern, nextPattern, illegalTarget,
      initialPoint, gateMatrix, identityGates, Matrix.one_apply, Matrix.conjTranspose_apply]

/-- In the locked model the final Hamiltonian acting on the initial history vector has a
nonzero coefficient at clock `101`, where every history vector and every linear combination
of them vanishes. The exact entry is `-1/2`, exhibiting failure of history-span invariance. -/
private theorem locked_final_leaks_history :
    ((Hfinal 2 3 (by decide) identityGates).mat *ᵥ gamma identityGates (0 : Fin 4)) illegalTarget =
      -(1 / 2 : ℂ) ∧
    ∀ v : Fin 4 → ℂ, (∑ t : Fin 4, v t • gamma identityGates t) illegalTarget = 0 := by
  classical
  constructor
  · have hzero : gamma identityGates (0 : Fin 4) = zeroTotal 2 3 := gamma_zero 2 3 identityGates
    rw [hzero]
    have he : zeroTotal 2 3 = Pi.single initialPoint (1 : ℂ) := by
      change (fun x => if x = initialPoint then 1 else 0) = Pi.single initialPoint 1
      funext x
      by_cases h : x = initialPoint <;> simp [h]
    rw [he, Matrix.mulVec_single_one]
    have hne : illegalTarget ≠ initialPoint := by
      intro he
      have h := congrFun (congrArg Prod.snd he) (0 : Fin 3)
      norm_num [illegalTarget, initialPoint] at h
    simp [Hfinal, Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, locked_prop_entry,
      Hinput, Hclock, basisProj, hne]
  · intro v
    simp [Finset.sum_apply, gamma, illegal_target_clock]

/-- At `s = 1` the locked path can take the first history vector out of the history span.
The witness uses two computational qubits and three clock qubits. -/
theorem locked_path_breaks_history_span :
    ∃ gates : GateSeq 2, ∀ v : Fin 4 → ℂ,
      (Hpath 2 3 (by decide) gates 1).mat *ᵥ gamma gates (0 : Fin 4) ≠
        ∑ t : Fin 4, v t • gamma gates t := by
  refine ⟨identityGates, fun v he => ?_⟩
  rw [Hpath_one] at he
  have h := congrFun he illegalTarget
  rw [locked_final_leaks_history.1, locked_final_leaks_history.2 v] at h
  norm_num at h

end Qatlib.Papers.AdiabEquiv04.MainResults
