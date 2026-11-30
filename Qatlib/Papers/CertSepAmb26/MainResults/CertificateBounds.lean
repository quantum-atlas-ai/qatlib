/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.CertSepAmb26.MainResults.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Finset.Sum
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Choose

/-!
# Certificate bounds for the unambiguous DNF and its totalization

For [AmbainisIraidsKokainis2026], Lemmas 3.2, 3.4 and 3.5, we prove uniqueness
of the satisfied term, construct both completions of the partial function below
the certificate threshold, and compute the all-zero certificate size of the
cheat-sheet totalization. This gives the certificate bounds in Theorems 2.1
and 2.2. The totalization uses the existence of an accepting description for
each defined partial-function value. The verifier construction and query
algorithms are outside the scope of this module.

[arXiv v2](https://arxiv.org/html/2609.11664v2)
-/

public section

open Qatlib.Papers.CertSepAmb26.MainResults
open scoped BigOperators Classical

namespace Qatlib.Papers.CertSepAmb26.MainResults

variable {n : ℕ} {P : PosTable n}

/-- A term's block has enough ones for every row of a good table to hit its support. -/
private theorem term_support_large (hn : 2 ≤ n) {x : Input n} {i : Fin n}
    {S : Finset (Fin n)} (h : TermSat P x i S) : n ≤ 3 * S.card := by
  rw [h.1, half]
  omega

/-- Two terms at distinct blocks conflict if the first hit of the first support
in the second block's list is no later than the reverse hit. -/
private theorem terms_conflict (hG : GoodTable P) {x : Input n} {i j : Fin n}
    {S T : Finset (Fin n)} (hS : n ≤ 3 * S.card) (hi : TermSat P x i S)
    (hj : TermSat P x j T) (hij : i ≠ j) (hle : mOf P j S ≤ mOf P i T) : False := by
  have hpos : 0 < mOf P j S := by simp [mOf, goodTable_hit hG hS j]
  have hbound := mOf_le_posLen hG hS j
  let a : Fin (posLen n) := ⟨mOf P j S - 1, by omega⟩
  have hp : P j a ∈ S := mOf_pred_mem hG hS j
  have hzero := hj.2.2 i hij (P j a) (by
    refine Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
    change mOf P j S - 1 < mOf P i T
    omega)
  have hone : x i (P j a) = true := by
    rw [← hi.2.1] at hp
    simpa [blockSupport] using hp
  simp [hone] at hzero

/-- For a good position table and at least two blocks, the DNF has at most one
satisfied term, including both its block and its support (Lemma 3.2). -/
theorem term_sat_unique (hn : 2 ≤ n) (hG : GoodTable P) {x : Input n} {i j : Fin n}
    {S T : Finset (Fin n)} (hi : TermSat P x i S) (hj : TermSat P x j T) :
    i = j ∧ S = T := by
  by_cases h : i = j
  · subst j
    exact ⟨rfl, hi.2.1.symm.trans hj.2.1⟩
  · exact False.elim <| (le_total (mOf P j S) (mOf P i T)).elim
      (terms_conflict hG (term_support_large hn hi) hi hj h)
      (terms_conflict hG (term_support_large hn hj) hj hi (Ne.symm h))

/-- The partial function evaluates the OR on the support of any satisfied term. -/
private theorem partial_value_of_term (hn : 2 ≤ n) (hG : GoodTable P) {x y : Input n}
    {i : Fin n} {S : Finset (Fin n)} (hi : TermSat P x i S) :
    H P x y = some (blockOr y i S) := by
  have he : ∃ j T, TermSat P x j T := ⟨i, S, hi⟩
  rw [H, dite_eq_left he]
  obtain ⟨hb, hs⟩ := term_sat_unique hn hG (Exists.choose_spec he.choose_spec) hi
  exact congrArg some (congrArg₂ (blockOr y) hb hs)

/-- An input supported on one block satisfies the term indexed by that block
and support when the support has the prescribed size. -/
private theorem isolated_term (i : Fin n) (S : Finset (Fin n)) (hS : S.card = half n) :
    TermSat P (fun j p => decide (j = i ∧ p ∈ S)) i S := by
  refine ⟨hS, ?_, ?_⟩
  · ext p
    simp [blockSupport]
  · intro j hj p _
    simp [hj]

/-- Below the total certificate threshold, some block has at least `half n`
free positions. The injection charges each blocked position to one fixed bit. -/
private theorem exists_large_free_row {Q : Type*} [DecidableEq Q]
    (fixed : Finset Q) (free : Fin n → Finset (Fin n))
    (charge : (Σ _ : Fin n, Fin n) → Q)
    (hmaps : ∀ q ∈ Finset.univ.sigma (fun i => (free i)ᶜ), charge q ∈ fixed)
    (hinj : Set.InjOn charge (↑(Finset.univ.sigma (fun i => (free i)ᶜ)) : Set _))
    (hsize : fixed.card < tauN n) : ∃ i, half n ≤ (free i).card := by
  by_contra! h
  have hcard := Finset.card_le_card_of_injOn charge hmaps hinj
  have hsum : tauN n ≤ ∑ i : Fin n, ((free i)ᶜ).card := by
    calc
      tauN n = ∑ _i : Fin n, (ceilHalf n + 1) := by simp [tauN]
      _ ≤ _ := Finset.sum_le_sum fun i _ => by
        have hc := h i
        simp [Finset.card_compl, ceilHalf] at ⊢
        unfold half at hc
        omega
  rw [Finset.card_sigma] at hcard
  omega

/-- Below the threshold `n * (ceil(n/2) + 1)`, every zero-consistent partial
assignment admits completions to both values of the partial function (Lemma 3.4). -/
theorem exists_completions_of_size_lt (hn : 2 ≤ n) (hG : GoodTable P)
    (η : PartialAssign n) (hη : η.ConsistentZero) (hsize : η.size < tauN n) :
    ∃ x y₀ y₁ : Input n, η.Agrees x y₀ ∧ η.Agrees x y₁ ∧
      H P x y₀ = some false ∧ H P x y₁ = some true := by
  let free (i : Fin n) := Finset.univ.filter fun p => η.xa i p = none ∧ η.ya i p = none
  let xs := Finset.univ.filter fun q : Fin n × Fin n => (η.xa q.1 q.2).isSome
  let ys := Finset.univ.filter fun q : Fin n × Fin n => (η.ya q.1 q.2).isSome
  let charge (q : Σ _ : Fin n, Fin n) :
      (Fin n × Fin n) ⊕ (Fin n × Fin n) :=
    if (η.xa q.1 q.2).isSome then .inl (q.1, q.2) else .inr (q.1, q.2)
  have hmaps : ∀ q ∈ Finset.univ.sigma (fun i => (free i)ᶜ),
      charge q ∈ xs.disjSum ys := by
    intro ⟨i, p⟩ hq
    simp [free] at hq
    simp only [charge]
    cases hx : η.xa i p <;> cases hy : η.ya i p <;> simp_all [xs, ys]
  have hcharge (q : Σ _ : Fin n, Fin n) :
      (charge q).elim id id = (q.1, q.2) := by
    simp only [charge]
    split <;> rfl
  obtain ⟨i, hi⟩ := exists_large_free_row (xs.disjSum ys) free charge hmaps
    (fun a _ b _ hab => by
      obtain ⟨a₁, a₂⟩ := a
      obtain ⟨b₁, b₂⟩ := b
      have hp := congrArg (fun s => Sum.elim id id s) hab
      rw [hcharge, hcharge] at hp
      cases hp
      rfl) (by simpa [xs, ys, PartialAssign.size] using hsize)
  obtain ⟨S, hsub, hS⟩ := Finset.exists_subset_card_eq hi
  have hfree (p : Fin n) (hp : p ∈ S) : η.xa i p = none ∧ η.ya i p = none := by
    simpa [free] using hsub hp
  let x : Input n := fun j p => decide (j = i ∧ p ∈ S)
  have hx (j p : Fin n) (b : Bool) (hb : η.xa j p = some b) : x j p = b := by
    cases b
    · simp only [x, decide_eq_false_iff_not]
      rintro ⟨rfl, hp⟩
      simp [(hfree p hp).1] at hb
    · exact (hη.1 j p hb).elim
  refine ⟨x, fun _ _ => false, x, ⟨hx, ?_⟩, ⟨hx, ?_⟩, ?_, ?_⟩
  · intro j p b hb
    cases b
    · rfl
    · exact (hη.2 j p hb).elim
  · intro j p b hb
    cases b
    · simp only [x, decide_eq_false_iff_not]
      rintro ⟨rfl, hp⟩
      simp [(hfree p hp).2] at hb
    · exact (hη.2 j p hb).elim
  · rw [partial_value_of_term hn hG (isolated_term i S hS)]
    simp [blockOr]
  · rw [partial_value_of_term hn hG (isolated_term i S hS)]
    obtain ⟨p, hp⟩ := Finset.card_pos.mp (show 0 < S.card by rw [hS, half]; omega)
    simp only [Option.some.injEq, blockOr, decide_eq_true_eq]
    exact ⟨p, hp, by simp [x, hp]⟩

/-- The prescribed zero prefix in every block leaves too few positions for any term. -/
private theorem no_term_of_zero_prefix {x : Input n} (hn : 2 ≤ n)
    (hx : ∀ i p : Fin n, p.val < ceilHalf n + 1 → x i p = false) :
    ¬ ∃ i S, TermSat P x i S := by
  rintro ⟨i, S, h⟩
  have hsub : S ⊆ (Finset.univ.filter fun p : Fin n => p.val < ceilHalf n + 1)ᶜ := by
    intro p hp
    have hone : x i p = true := by
      rw [← h.2.1] at hp
      simpa [blockSupport] using hp
    simp only [Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and]
    intro hlt
    have hz := hx i p hlt
    simp [hone] at hz
  have hcard : (Finset.univ.filter fun p : Fin n => p.val < ceilHalf n + 1).card =
      ceilHalf n + 1 := by
    have hle : ceilHalf n + 1 ≤ n := by unfold ceilHalf; omega
    calc
      _ = (Finset.univ : Finset (Fin (ceilHalf n + 1))).card := by
        refine Finset.card_bij (fun p hp => ⟨p.val, (Finset.mem_filter.mp hp).2⟩)
          (fun _ _ => Finset.mem_univ _) ?_ ?_
        · intro p _ q _ hpq
          exact Fin.ext (congrArg (fun a : Fin (ceilHalf n + 1) => a.val) hpq)
        · intro a _
          exact ⟨⟨a.val, a.isLt.trans_le hle⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.isLt⟩, rfl⟩
      _ = _ := by simp
  have hc := Finset.card_le_card hsub
  rw [Finset.card_compl, Fintype.card_fin, hcard, h.1] at hc
  unfold half ceilHalf at hc
  omega

/-- The prefix threshold is quadratic with constants independent of the number of blocks. -/
private theorem tau_bounds (hn : 2 ≤ n) : n * n ≤ 2 * tauN n ∧ tauN n ≤ n * n := by
  unfold tauN
  constructor
  · rw [← Nat.mul_assoc, Nat.mul_comm 2 n, Nat.mul_assoc]
    exact Nat.mul_le_mul_left n (by unfold ceilHalf; omega)
  · exact Nat.mul_le_mul_left n (by unfold ceilHalf; omega)

/-- Querying every coordinate is a certificate because the model separates inputs. -/
private theorem certificate_univ {X Q : Type*} [Fintype X] [Fintype Q] [DecidableEq Q]
    (M : CoordModel X Q) (f : X → Bool) (x : X) :
    isCertificateAt M f x Finset.univ := by
  intro y h
  rw [M.separates y x fun q => h q (Finset.mem_univ q)]

/-- The size of the full coordinate set is one of the candidate certificate sizes. -/
private theorem card_mem_certificate_sizes {X Q : Type*} [Fintype X] [Fintype Q] [DecidableEq Q]
    (M : CoordModel X Q) (f : X → Bool) (x : X) :
    Fintype.card Q ∈ ((Finset.univ.filter fun S : Finset Q => isCertificateAt M f x S).image
      Finset.card : Set ℕ) := by
  refine Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨Finset.univ, ?_, by simp⟩)
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, certificate_univ M f x⟩

/-- The DNF certificate complexity is between `n²/2` and `n²`, uniformly
in the table and size. The all-zero input already gives the lower bound.
This proves the certificate-complexity part of Theorem 2.2. -/
theorem dnf_certificate_bounds (hn : 2 ≤ n) (P : PosTable n) :
    tauN n ≤ certificateComplexity (inputModel n) (fDNF P) ∧
      n * n ≤ 2 * certificateComplexity (inputModel n) (fDNF P) ∧
      certificateComplexity (inputModel n) (fDNF P) ≤ n * n := by
  classical
  let zero : Input n := fun _ _ => false
  have hzero : fDNF P zero = false := by
    simp only [fDNF, decide_eq_false_iff_not]
    exact no_term_of_zero_prefix hn (by intros; rfl)
  have hsize : tauN n ≤ certificateSizeAt (inputModel n) (fDNF P) zero := by
    unfold certificateSizeAt
    apply le_csInf ⟨_, card_mem_certificate_sizes (inputModel n) (fDNF P) zero⟩
    intro m hm
    obtain ⟨fixed, hfixed, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hm)
    have hcert := (Finset.mem_filter.mp hfixed).2
    by_contra! hsmall
    let free (i : Fin n) := Finset.univ.filter fun p => (i, p) ∉ fixed
    obtain ⟨i, hi⟩ := exists_large_free_row fixed free (fun q => (q.1, q.2))
      (by intro ⟨i, p⟩ h; simpa [free] using h)
      (by intro ⟨i, p⟩ _ ⟨j, q⟩ _ h; cases h; rfl)
      hsmall
    obtain ⟨S, hsub, hS⟩ := Finset.exists_subset_card_eq hi
    let x : Input n := fun j p => decide (j = i ∧ p ∈ S)
    have hpos : fDNF P x = true := by
      simp only [fDNF, decide_eq_true_eq]
      exact ⟨i, S, isolated_term i S hS⟩
    have hsame : fDNF P x = fDNF P zero := hcert x (by
      intro ⟨j, p⟩ hmem
      change decide (j = i ∧ p ∈ S) = false
      simp only [decide_eq_false_iff_not]
      rintro ⟨rfl, hp⟩
      exact (Finset.mem_filter.mp (hsub hp)).2 hmem)
    simp [hpos, hzero] at hsame
  have hlower : tauN n ≤ certificateComplexity (inputModel n) (fDNF P) :=
    hsize.trans (Finset.le_sup (f := id) (Finset.mem_image_of_mem _ (Finset.mem_univ zero)))
  refine ⟨hlower, (tau_bounds hn).1.trans (Nat.mul_le_mul_left 2 hlower), ?_⟩
  unfold certificateComplexity
  apply Finset.sup_le
  intro m hm
  obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hm
  unfold certificateSizeAt
  simpa using Nat.sInf_le (card_mem_certificate_sizes (inputModel n) (fDNF P) x)

/-- Every pair of inputs has an accepting description whenever the partial
function is defined with the specified answer. This is the completeness
condition of the paper's verifier used by the certificate argument. -/
@[expose] def VerifierComplete (P : PosTable n) (V : Verifier n) : Prop :=
  ∀ x y b, H P x y = some b → ∃ z, V.accepts x y b z = true

/-- The coordinate list of forced zeros in any one copy, using the same
initial segment of positions in every block. -/
private def zeroPrefix (h : ceilHalf n + 1 ≤ n) (l : Fin (rParam n)) : Finset (QFn n) :=
  (Finset.univ : Finset (Fin n)).product
    (Finset.univ : Finset (Fin (ceilHalf n + 1))) |>.map
      ⟨fun (i, p) => .inl (l, (i, ⟨p.val, p.isLt.trans_le h⟩), false),
        fun a b hab => by
          obtain ⟨i, p⟩ := a
          obtain ⟨j, q⟩ := b
          simp only [Sum.inl.injEq, Prod.mk.injEq, Fin.mk.injEq, true_and, and_true] at hab
          exact Prod.ext hab.1 (Fin.ext hab.2)⟩

/-- Restrict a zero-consistent coordinate set of the totalization to one copy. -/
private def restrictCopy (fixed : Finset (QFn n)) (l : Fin (rParam n)) :
    PartialAssign n where
  xa i p := if Sum.inl (l, (i, p), false) ∈ fixed then some false else none
  ya i p := if Sum.inl (l, (i, p), true) ∈ fixed then some false else none

/-- Restricting to one copy can only decrease the number of fixed variables. -/
private theorem restrict_copy_size_le (fixed : Finset (QFn n)) (l : Fin (rParam n)) :
    (restrictCopy fixed l).size ≤ fixed.card := by
  let xs := Finset.univ.filter fun q : Fin n × Fin n =>
    ((restrictCopy fixed l).xa q.1 q.2).isSome
  let ys := Finset.univ.filter fun q : Fin n × Fin n =>
    ((restrictCopy fixed l).ya q.1 q.2).isSome
  have hc := Finset.card_le_card_of_injOn
    (fun q : (Fin n × Fin n) ⊕ (Fin n × Fin n) =>
      (Sum.inl (l, q.elim id id, q.isRight) : QFn n))
    (s := xs.disjSum ys) (t := fixed)
    (by
      intro q hq
      cases q with
      | inl q =>
        simpa [xs, restrictCopy, apply_ite Option.isSome] using hq
      | inr q =>
        simpa [ys, restrictCopy, apply_ite Option.isSome] using hq)
    (by intro a _ b _ h; cases a <;> cases b <;> simp_all)
  simpa [xs, ys, PartialAssign.size] using hc

/-- A coordinate constraint set smaller than the threshold admits an accepting
completion by choosing a cell that contains no fixed coordinate. -/
private theorem exists_accepting_completion (hn : 2 ≤ n) (hG : GoodTable P)
    {V : Verifier n} (hV : VerifierComplete P V) (fixed : Finset (QFn n))
    (hsmall : fixed.card < tauN n) :
    ∃ u : FnInput n, (∀ q ∈ fixed, fnCoord u q = false) ∧ Fn P V u = true := by
  have haddr : tauN n < Fintype.card (Address n) := by
    unfold Address
    rw [Fintype.card_fin, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    exact Nat.lt_log2_self
  classical
  let touched := (fixed.filter fun q => q.isRight).image
    (fun q => q.elim (fun _ => addressOf (fun _ => false)) Prod.fst)
  have hcard : touched.card ≤ fixed.card :=
    Finset.card_image_le.trans (Finset.card_filter_le _ _)
  obtain ⟨a, _, ha⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := touched) (t := Finset.univ) (by simpa using hcard.trans_lt (hsmall.trans haddr))
  let β := (Fintype.equivFin (Fin (rParam n) → Bool)).symm a
  have hβ : addressOf β = a := Equiv.apply_symm_apply _ _
  have hc (l : Fin (rParam n)) :
      ∃ x y, (restrictCopy fixed l).Agrees x y ∧ H P x y = some (β l) := by
    obtain ⟨x, y₀, y₁, ha₀, ha₁, hb₀, hb₁⟩ := exists_completions_of_size_lt hn hG
      (restrictCopy fixed l)
      (by constructor <;> intro i p <;> simp [restrictCopy, apply_ite (· = some true)])
      ((restrict_copy_size_le fixed l).trans_lt hsmall)
    cases h : β l with
    | false => exact ⟨x, y₀, ha₀, hb₀⟩
    | true => exact ⟨x, y₁, ha₁, hb₁⟩
  choose x y hagree hvalue using hc
  choose z hz using fun l => hV (x l) (y l) (β l) (hvalue l)
  let u : FnInput n := ⟨fun l => (x l, y l), fun b l t => if b = a then z l t else false⟩
  refine ⟨u, ?_, ?_⟩
  · intro q hq
    rcases q with ⟨l, ⟨i, p⟩, b⟩ | ⟨b, l, t⟩
    · cases b
      · exact (hagree l).1 i p false (ite_eq_left hq)
      · exact (hagree l).2 i p false (ite_eq_left hq)
    · have hne : b ≠ a := by
        intro hab
        apply ha
        exact Finset.mem_image.mpr ⟨.inr (b, l, t), by simp [hq], hab⟩
      simp [fnCoord, u, hne]
  · simp only [Fn, decide_eq_true_eq]
    exact ⟨β, hvalue, fun l => by simpa [u, hβ] using hz l⟩

/-- The smallest zero-certificate consistent with the all-zero input
has exactly `n * (ceil(n/2) + 1)` coordinates (Lemma 3.5), provided the
verifier has an accepting description for every defined value. -/
theorem zero_certificate_size_totalization (hn : 2 ≤ n) (hG : GoodTable P)
    {V : Verifier n} (hV : VerifierComplete P V) :
    zeroCertificateSize (fnModel n) (Fn P V) = tauN n := by
  classical
  unfold zeroCertificateSize
  have hle : ceilHalf n + 1 ≤ n := by unfold ceilHalf; omega
  let l : Fin (rParam n) := ⟨0, by simp [rParam]⟩
  have hprefix : tauN n ∈
      ({S : Finset (QFn n) | ∀ y : FnInput n,
        (∀ q ∈ S, (fnModel n).coord y q = false) → Fn P V y = false}.image Finset.card) := by
    refine ⟨zeroPrefix hle l, ?_, by simp [zeroPrefix, tauN]⟩
    intro u hu
    have hnone : H P (u.copies l).1 (u.copies l).2 = none := by
      apply dite_eq_right
      apply no_term_of_zero_prefix hn
      intro i p hp
      exact hu (.inl (l, (i, p), false))
        (Finset.mem_map.mpr ⟨(i, ⟨p.val, hp⟩), by simp, rfl⟩)
    simp only [Fn, decide_eq_false_iff_not]
    rintro ⟨β, hv, _⟩
    have hl := hv l
    simp [hnone] at hl
  refine le_antisymm (Nat.sInf_le hprefix) ?_
  · apply le_csInf ⟨_, hprefix⟩
    rintro m ⟨fixed, hfixed, rfl⟩
    by_contra! hsmall
    obtain ⟨u, hzero, hpos⟩ := exists_accepting_completion hn hG hV fixed hsmall
    have hf := hfixed u hzero
    simp [hpos] at hf

/-- An explicit quadratic lower bound for the worst-case certificate size of
the cheat-sheet totalization, with constants independent of size and table.
This is the certificate lower-bound part of Theorem 2.1. -/
theorem totalization_certificate_lower_bound (hn : 2 ≤ n) (hG : GoodTable P)
    {V : Verifier n} (hV : VerifierComplete P V) :
    tauN n ≤ certificateComplexity (fnModel n) (Fn P V) ∧
      n * n ≤ 2 * certificateComplexity (fnModel n) (Fn P V) := by
  classical
  have hzero : Fn P V (zeroFnInput n) = false := by
    have hnone : H P (zeroPair n).1 (zeroPair n).2 = none :=
      dite_eq_right (no_term_of_zero_prefix hn (by intros; rfl))
    simp only [Fn, decide_eq_false_iff_not]
    rintro ⟨β, hv, _⟩
    have hb := hv ⟨0, by simp [rParam]⟩
    change H P (zeroPair n).1 (zeroPair n).2 = some _ at hb
    simp [hnone] at hb
  have hsize : tauN n ≤ certificateSizeAt (fnModel n) (Fn P V) (zeroFnInput n) := by
    unfold certificateSizeAt
    apply le_csInf ⟨_, card_mem_certificate_sizes (fnModel n) (Fn P V) (zeroFnInput n)⟩
    intro m hm
    obtain ⟨fixed, hf, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hm)
    rw [← zero_certificate_size_totalization hn hG hV]
    apply Nat.sInf_le
    refine ⟨fixed, ?_, rfl⟩
    intro y hy
    rw [← hzero]
    apply (Finset.mem_filter.mp hf).2 y
    intro q hq
    rw [hy q hq]
    rcases q with ⟨l, ⟨i, p⟩, b⟩ | ⟨b, l, t⟩
    · cases b <;> rfl
    · rfl
  have hlower : tauN n ≤ certificateComplexity (fnModel n) (Fn P V) :=
    hsize.trans (Finset.le_sup (f := id) (Finset.mem_image_of_mem _
      (Finset.mem_univ (zeroFnInput n))))
  exact ⟨hlower, (tau_bounds hn).1.trans (Nat.mul_le_mul_left 2 hlower)⟩

end Qatlib.Papers.CertSepAmb26.MainResults

end
