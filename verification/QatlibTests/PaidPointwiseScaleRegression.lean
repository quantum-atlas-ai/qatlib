module

import Qatlib.Concepts.BitWordCompiler.StackCost.PaidPointwiseScale
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.FinCases

/-! # Exact source and shared-head clocks for dyadic scaling -/

set_option autoImplicit false
set_option warningAsError true

namespace QatlibTests.PaidPointwiseScaleRegression

open Turing Turing.TM2to1
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks
open Qatlib.Concepts.BitWordCompiler.StackCost.PaidPointwiseScale

/-- The precision, positive magnitude, and two retained words before scaling. -/
def fixtureStart : Config (Fin 2) :=
  ⟨some (.count .borrow), (false, none),
    store (2 : ℕ).bits [] (30 : ℕ).bits (stackPair (600 : ℕ).bits (240 : ℕ).bits)⟩

/-- The ten tape columns needed to encode every bank of the fixture, read from the bottom. -/
def fixtureColumns : ListBlank (Bank (Fin 2) → Option Bool) :=
  ListBlank.mk ((List.range 10).map fun i k => (fixtureStart.stk k).reverse[i]?)

/-- The concrete emulator configuration starts at the bottom of the occupied stacks. -/
def fixturePhysical : PhysicalConfig (Fin 2) :=
  ⟨some (.normal (.count .borrow)), (false, none), Tape.mk' ∅ (addBottom fixtureColumns)⟩

/-- Projecting the concrete tape onto a bank recovers its initial binary word. -/
private theorem fixture_linked : TrCfg fixtureStart fixturePhysical := by
  refine TrCfg.mk fixtureColumns ?_
  intro k
  apply ListBlank.ext
  intro i
  rw [proj_map_nth, fixtureColumns, ← List.map_reverse]
  simp only [ListBlank.nth_mk, List.getI_eq_getElem?_getD, List.getElem?_map]
  by_cases hi : i < 10
  · rw [List.getElem?_range hi]
    change (fixtureStart.stk k).reverse[i]? =
      ((fixtureStart.stk k).reverse[i]?.map some).getD none
    cases (fixtureStart.stk k).reverse[i]? <;> rfl
  · have hwidth : (fixtureStart.stk k).length ≤ 10 := by
      rcases k with k | (k | k)
      · fin_cases k <;> decide
      · cases k
        decide
      · fin_cases k <;> decide
    have hcols : (List.range 10)[i]? = none :=
      List.getElem?_eq_none (by simpa only [List.length_range] using Nat.le_of_not_gt hi)
    have hword : (fixtureStart.stk k).reverse[i]? = none :=
      List.getElem?_eq_none (by simpa only [List.length_reverse] using hwidth.trans (Nat.le_of_not_gt hi))
    rw [hcols]
    change (none : Option Bool) = ((fixtureStart.stk k).reverse[i]?.map some).getD none
    rw [hword]
    rfl

/-- The concrete shared-head run writes signed 120 from magnitude thirty and precision two,
clears both private banks, and preserves the two caller words in exactly 164 steps. -/
theorem physical_fixture :
    ∃ last, SourceTrace (tr program) fixturePhysical last 164 0 ∧
      TrCfg (⟨none, (false, none),
        store [] [] (false :: (120 : ℕ).bits) (stackPair (600 : ℕ).bits (240 : ℕ).bits)⟩ :
          Config (Fin 2)) last := by
  obtain ⟨last, clock, htrace, hlinked, _, hcost⟩ := shift_physical 30 2 (by omega)
    (stackPair (600 : ℕ).bits (240 : ℕ).bits) (false, none) fixturePhysical fixture_linked
  change clock + 18 = 182 at hcost
  have hclock : clock = 164 := by omega
  exact ⟨last, hclock ▸ htrace, hlinked⟩

/-- Shifting the positive magnitude 32800 by eleven bits pays its exact clock
while retaining every caller bank. -/
theorem large_shift_fixture {K : Type} [DecidableEq K] (keep : K → Bits) (first : PhysicalConfig K)
    (linked : TrCfg (⟨some (.count .borrow), (false, none),
      store (11 : ℕ).bits [] (32800 : ℕ).bits keep⟩ : Config K) first) :
    ∃ last, SourceTrace (tr program) first last 1233 0 ∧
      TrCfg (⟨none, (false, none),
        store [] [] (false :: (67174400 : ℕ).bits) keep⟩ : Config K) last := by
  obtain ⟨last, clock, htrace, hlinked, _, hcost⟩ :=
    shift_physical 32800 11 (by omega) keep (false, none) first linked
  change clock + 78 = 1311 at hcost
  have hclock : clock = 1233 := by omega
  exact ⟨last, hclock ▸ htrace, hlinked⟩

/-- Evaluate the public cost functions in an ordinary computable declaration. -/
def fixtureClock : ℕ := clockTotal 2 2 5 - clockCredit (2 : ℕ).bits

example : fixtureClock = 164 := rfl

/-- The explicit countdown reads two precision bits, emits the positive signed
scale 120, clears its two private banks, and keeps both occupied caller banks. -/
theorem source_fixture :
    stackRun program 21 fixtureStart =
      some ⟨none, (false, none),
        store [] [] (false :: (120 : ℕ).bits) (stackPair (600 : ℕ).bits (240 : ℕ).bits)⟩ ∧
    stackRunClock program 21 fixtureStart = 164 := by
  obtain ⟨ticks, run, _, tickCount, clockCount⟩ := shift_source 2 (2 : ℕ).bits (30 : ℕ).bits
    (stackPair (600 : ℕ).bits (240 : ℕ).bits) (false, none) (binaryValue_bits 2)
  change ticks + 2 = 23 at tickCount
  have exactTicks : ticks = 21 := by omega
  subst ticks
  change stackRunClock program 21 fixtureStart + 18 = 182 at clockCount
  exact ⟨run, by omega⟩

end QatlibTests.PaidPointwiseScaleRegression
