/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Query.Classes.CountingClasses.ClassTransport.CountingComplexityDefs

/-!
# Counting classes over clocked bit verifiers

All witness blocks have a prescribed polynomial width. A unary input-length prefix separates
the input from the witness blocks on the bit tape. The same clocked verifier determines an
existential support language, an exact count, a strict-majority language, and the leaf predicate
of the finite alternating hierarchy. Oracle queries use the charged instructions of
`Qatlib.Concepts.CountingClasses.ClassTransport.CcProgram`.

The class predicates below specify this encoding and clock directly. In particular, the
oracle function class allows a success relation so that a single output may be an approximation
without being a unique canonical answer.
-/

@[expose] public section

namespace Qatlib.Concepts.CountingClasses

open Qatlib.Concepts.CountingClasses.ClassTransport
open scoped Classical

/-- A uniform polynomial bound, with constants fixed independently of the input. -/
structure Clock where
  scale : ℕ
  degree : ℕ

/-- Evaluate a clock at a bit length, retaining the constant term at length zero. -/
def Clock.atLength (c : Clock) (n : ℕ) : ℕ := c.scale * (n + 1) ^ c.degree

/-- Polynomially clocked execution with a fixed finite program and a fixed witness width law. -/
structure Verifier where
  states : ℕ
  program : CcProgram states
  time : Clock
  width : Clock
  halts : ∀ (oracle : List Bool → Bool) (coins : ℕ → Bool) (tape : List Bool),
    ccResult program oracle coins tape (time.atLength tape.length) ≠ none ∧
    ccTime program oracle coins tape (time.atLength tape.length) ≤ time.atLength tape.length

/-- A fixed-length bit word, with all bit positions included in the finite counting space. -/
abbrev Word (n : ℕ) := Fin n → Bool

/-- Build a tape with an input length prefix followed by the input and witness blocks. -/
def verifierTape (x suffix : List Bool) : List Bool := ccUnary x.length ++ x ++ suffix

/-- The delimiter and unary header add exactly `x.length + 1` cells to the raw tape. -/
theorem verifier_tape_length (x suffix : List Bool) :
    (verifierTape x suffix).length = 2 * x.length + 1 + suffix.length := by
  simp [verifierTape, ccUnary]
  omega

/-- Evaluate the verifier with zero coins, using the supplied Boolean oracle. -/
def Verifier.accepts (v : Verifier) (oracle : List Bool → Bool) (x suffix : List Bool) : Bool :=
  let tape := verifierTape x suffix
  decide (ccResult v.program oracle ccDefaultCoin tape (v.time.atLength tape.length) = some true)

/-- The finite carrier of witnesses accepted by a fixed verifier on one input. -/
def Verifier.witnesses (v : Verifier) (oracle : List Bool → Bool) (x : List Bool) :
    Finset (Word (v.width.atLength x.length)) :=
  Finset.univ.filter (fun w => v.accepts oracle x (List.ofFn w) = true)

/-- Count accepted witnesses without rounding or padding their accepted multiplicities. -/
def Verifier.count (v : Verifier) (oracle : List Bool → Bool) (x : List Bool) : ℕ :=
  (v.witnesses oracle x).card

/-- Alternate bounded existential and universal blocks, appending each block on the tape. -/
def alternating (width : ℕ) (accepts : List Bool → Prop) : Bool → ℕ → List Bool → Prop
  | _, 0, tape => accepts tape
  | true, level + 1, tape =>
      ∃ w : Word width, alternating width accepts false level (tape ++ List.ofFn w)
  | false, level + 1, tape =>
      ∀ w : Word width, alternating width accepts true level (tape ++ List.ofFn w)

/-- The relativized existential level of the polynomial hierarchy, with a fixed level. -/
def InSigma (oracle : List Bool → Bool) (level : ℕ) (language : List Bool → Prop) : Prop :=
  ∃ v : Verifier, ∀ x, language x ↔
    alternating (v.width.atLength x.length) (fun suffix => v.accepts oracle x suffix = true)
      true level []

/-- The relativized universal level of the polynomial hierarchy. -/
def InPi (oracle : List Bool → Bool) (level : ℕ) (language : List Bool → Prop) : Prop :=
  ∃ v : Verifier, ∀ x, language x ↔
    alternating (v.width.atLength x.length) (fun suffix => v.accepts oracle x suffix = true)
      false level []

/-- Relativized PH is the union over fixed finite existential levels. -/
def InPH (oracle : List Bool → Bool) (language : List Bool → Prop) : Prop :=
  ∃ level : ℕ, InSigma oracle level language

/-- Relativized NP asks for an accepting witness from the common verifier encoding. -/
def InNP (oracle : List Bool → Bool) (language : List Bool → Prop) : Prop :=
  ∃ v : Verifier, ∀ x, language x ↔
    ∃ w : Word (v.width.atLength x.length), v.accepts oracle x (List.ofFn w) = true

/-- Relativized #P consists of the exact counting functions of the common verifier encoding. -/
def InSharpP (oracle : List Bool → Bool) (f : List Bool → ℕ) : Prop :=
  ∃ v : Verifier, ∀ x, f x = v.count oracle x

/-- Relativized PP tests strict majority among the equal-length verifier witnesses. -/
def InPP (oracle : List Bool → Bool) (language : List Bool → Prop) : Prop :=
  ∃ v : Verifier, ∀ x, language x ↔ 2 * v.count oracle x > 2 ^ v.width.atLength x.length

/-- A finite randomized oracle program with a uniform bound on both halting and charged time. -/
structure RandomizedProgram where
  states : ℕ
  program : CcProgram states
  time : Clock
  halts : ∀ (oracle : List Bool → Bool) (coins : ℕ → Bool) (x : List Bool),
    ccResult program oracle coins x (time.atLength x.length) ≠ none ∧
    ccTime program oracle coins x (time.atLength x.length) ≤ time.atLength x.length

/-- The number of available fair bits is the time bound on the length-prefixed input. -/
def RandomizedProgram.randomWidth (m : RandomizedProgram) (x : List Bool) : ℕ :=
  m.time.atLength (verifierTape x []).length

/-- Run on the same length-prefixed input as the verifier, with a finite fair-coin tape. -/
def RandomizedProgram.output (m : RandomizedProgram) (oracle : List Bool → Bool)
    (x : List Bool) (coins : Word (m.randomWidth x)) : List Bool :=
  ccOutput m.program oracle (ccCoinString coins) (verifierTape x []) (m.randomWidth x)

/-- Bounded-error function computation with an NP oracle, expressed for a success relation.
The numerator and denominator specify the allowed failure fraction. Choosing an equality
relation and failure `1/3` gives the single-valued function convention. -/
def InFBPPNP (success : List Bool → List Bool → Prop) (numer denom : ℕ) : Prop :=
  0 < denom ∧ 2 * numer < denom ∧
    ∃ (m : RandomizedProgram) (oracle : List Bool → Bool),
      InNP ccZeroOracle (fun x => oracle x = true) ∧ ∀ x,
        denom * (Finset.univ.filter (fun coins =>
          ¬ success x (m.output oracle x coins))).card ≤ numer * 2 ^ m.randomWidth x

/-- Positivity of the exact count is equivalent to existence of an accepted witness. -/
theorem count_pos_iff (v : Verifier) (oracle : List Bool → Bool) (x : List Bool) :
    0 < v.count oracle x ↔
      ∃ w : Word (v.width.atLength x.length), v.accepts oracle x (List.ofFn w) = true := by
  rw [Verifier.count, Finset.card_pos]
  simp [Verifier.witnesses, Finset.Nonempty]

/-- The exact count never exceeds the total number of equal-length bit witnesses. -/
theorem count_le_total (v : Verifier) (oracle : List Bool → Bool) (x : List Bool) :
    v.count oracle x ≤ 2 ^ v.width.atLength x.length := by
  simpa [Verifier.count, Fintype.card_fun] using
    (Finset.card_le_univ (v.witnesses oracle x))

/-- The first existential level and NP agree for every Boolean oracle. -/
theorem np_iff_sigma_one (oracle : List Bool → Bool) (language : List Bool → Prop) :
    InNP oracle language ↔ InSigma oracle 1 language := by
  simp [InNP, InSigma, alternating]

/-- Every NP language is in the finite relativized hierarchy. -/
theorem np_in_ph (oracle : List Bool → Bool) {language : List Bool → Prop}
    (h : InNP oracle language) : InPH oracle language :=
  ⟨1, (np_iff_sigma_one oracle language).mp h⟩

/-- NP languages are exactly the supports of relativized #P functions. -/
theorem np_iff_sharp_p_support (oracle : List Bool → Bool) (language : List Bool → Prop) :
    InNP oracle language ↔
      ∃ f : List Bool → ℕ, InSharpP oracle f ∧ ∀ x, language x ↔ 0 < f x := by
  constructor
  · rintro ⟨v, hv⟩
    exact ⟨v.count oracle, ⟨v, fun _ => rfl⟩,
      fun x => (hv x).trans (count_pos_iff v oracle x).symm⟩
  · rintro ⟨f, ⟨v, hf⟩, hl⟩
    exact ⟨v, fun x => (hl x).trans (by rw [hf x, count_pos_iff])⟩

/-- A PP decision factors through a relativized #P count and its known witness width. -/
theorem pp_reduces_to_exact_count (oracle : List Bool → Bool) {language : List Bool → Prop}
    (h : InPP oracle language) :
    ∃ (f : List Bool → ℕ) (width : Clock), InSharpP oracle f ∧
      ∀ x, language x ↔ 2 * f x > 2 ^ width.atLength x.length := by
  obtain ⟨v, hv⟩ := h
  exact ⟨v.count oracle, v.width, ⟨v, fun _ => rfl⟩, hv⟩

/-- Exchange the two halting outcomes and leave every transition instruction in place. -/
def complementProgram {q : ℕ} (p : CcProgram q) : CcProgram q where
  states i := match p.states i with
    | .accept => .reject
    | .reject => .accept
    | action => action

/-- Exchanging halting outcomes leaves every configuration and resource counter unchanged. -/
theorem complement_program_run {q : ℕ} (p : CcProgram q) (oracle : List Bool → Bool)
    (coins : ℕ → Bool) (tape : List Bool) (t : ℕ) :
    ccRun (complementProgram p) oracle coins tape t = ccRun p oracle coins tape t := by
  have step (c : CcConfig q) : ccStep (complementProgram p) oracle coins c =
      ccStep p oracle coins c := by
    cases h : p.states c.state <;> simp [ccStep, complementProgram, h]
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [ccRun, ih, step]

/-- The terminal result of the complemented program is obtained by negating the result bit. -/
theorem complement_program_result {q : ℕ} (p : CcProgram q) (oracle : List Bool → Bool)
    (coins : ℕ → Bool) (tape : List Bool) (t : ℕ) :
    ccResult (complementProgram p) oracle coins tape t =
      (ccResult p oracle coins tape t).map Bool.not := by
  unfold ccResult
  rw [complement_program_run]
  cases h : p.states (ccRun p oracle coins tape t).state <;> simp [complementProgram, h]

/-- Complement the verifier using its original clock, witness width and tape encoding. -/
def Verifier.complement (v : Verifier) : Verifier where
  states := v.states
  program := complementProgram v.program
  time := v.time
  width := v.width
  halts := by
    intro oracle coins tape
    obtain ⟨hr, ht⟩ := v.halts oracle coins tape
    constructor
    · rw [complement_program_result]
      exact fun h => hr (Option.map_eq_none_iff.mp h)
    · simpa only [ccTime, complement_program_run] using ht

/-- The complemented verifier accepts precisely when the original rejects its tape. -/
theorem complement_accepts (v : Verifier) (oracle : List Bool → Bool) (x suffix : List Bool) :
    v.complement.accepts oracle x suffix = !(v.accepts oracle x suffix) := by
  unfold Verifier.accepts Verifier.complement
  dsimp only
  rw [complement_program_result]
  have h := (v.halts oracle ccDefaultCoin (verifierTape x suffix)).1
  cases hr : ccResult v.program oracle ccDefaultCoin (verifierTape x suffix)
      (v.time.atLength (verifierTape x suffix).length) with
  | none => exact (h hr).elim
  | some b => cases b <;> rfl

/-- Negating the leaf predicate and swapping every bounded quantifier negates the decision. -/
theorem alternating_complement (width : ℕ) (accepts : List Bool → Prop)
    (existential : Bool) (level : ℕ) (tape : List Bool) :
    alternating width (fun w => ¬ accepts w) (!existential) level tape ↔
      ¬ alternating width accepts existential level tape := by
  induction level generalizing existential tape with
  | zero => rfl
  | succ level ih =>
    cases existential <;> simp [alternating, ← ih]

/-- The complement of a relativized existential-level language is at the dual universal level. -/
theorem sigma_complement_in_pi (oracle : List Bool → Bool) {level : ℕ} {L : List Bool → Prop}
    (h : InSigma oracle level L) : InPi oracle level (fun x => ¬ L x) := by
  obtain ⟨v, hv⟩ := h
  refine ⟨v.complement, fun x => ?_⟩
  have leaf : (fun suffix => v.complement.accepts oracle x suffix = true) =
      (fun suffix => ¬ v.accepts oracle x suffix = true) := by
    funext suffix
    rw [complement_accepts]
    cases v.accepts oracle x suffix <;> simp
  change ¬ L x ↔ _
  rw [hv x, leaf]
  exact (alternating_complement _ _ true level []).symm

end Qatlib.Concepts.CountingClasses
