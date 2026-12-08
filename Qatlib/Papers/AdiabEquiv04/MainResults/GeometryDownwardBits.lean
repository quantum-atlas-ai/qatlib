/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache License 2.0 as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabEquiv04.MainResults.GeometryDownwardStep
public import Qatlib.Papers.AdiabEquiv04.MainResults.GeometryClockBits

@[expose] public section

/-!
# Data coordinates of a downward propagation step

The active data remain in one column throughout a downward step.
The row that changes clock phase remains active. Agreement on the
other physical sites reduces to agreement on the unaffected
logical rows, with no constraint from inert columns.
-/

set_option autoImplicit false

open Qatlib.Papers.AdiabEquiv04.MainResults.Model

namespace Qatlib.Papers.AdiabEquiv04.MainResults.GeometryClock.DownwardStep

/-- Every active-column data bit reads back in the logical coordinate of its row. -/
theorem bit_at_column {n R : ℕ} (s : DownwardStep n R) (k : ℕ) (x : CompBasis n) (i : Fin n) :
    (placeBits (downShape s.round.val k) x (i, s.round.castSucc)).bit = x i := by
  apply particle_bit_with_bit
  by_cases hk : i.val < k <;> simp [downShape, Phase.Active, hk]

/-- Physical spectator equality is precisely logical equality on the unaffected rows. -/
theorem spectators_iff {n R : ℕ} (s : DownwardStep n R) (rows : Finset (Fin n))
    (hrow : s.row ∈ rows) (x y : CompBasis n) :
    (∀ p : Site n R, (p.2 ≠ s.round.castSucc ∨ p.1 ∉ rows) →
      placeBits s.afterShape x p = placeBits s.beforeShape y p) ↔
      ∀ i : Fin n, i ∉ rows → x i = y i := by
  constructor
  · intro h i hi
    have hbit := congrArg Particle.bit (h (i, s.round.castSucc) (Or.inr hi))
    exact (s.bit_at_column _ x i).symm.trans (hbit.trans (s.bit_at_column _ y i))
  · intro h p hp
    by_cases hc : p.2 = s.round.castSucc
    · have hrest : p.1 ∉ rows := hp.resolve_left (fun hne => hne hc)
      have hne : p ≠ s.site := by
        intro he
        have hr : p.1 = s.row := congrArg Prod.fst he
        rw [hr] at hrest
        exact hrest hrow
      change Particle.withBit (s.afterShape p) (x p.1) = Particle.withBit (s.beforeShape p) (y p.1)
      rw [s.phase_off_site p hne, h p.1 hrest]
    · have hcol : p.2.val ≠ s.round.val := fun he => hc (Fin.ext he)
      by_cases hl : p.2.val < s.round.val <;>
        simp [placeBits, beforeShape, afterShape, downShape, hcol, hl, Particle.withBit]

/-- The correct two-gate sites are the preceding logical row and the current row. -/
theorem pair_spectators_iff {n R : ℕ} (s : DownwardStep n R) (x y : CompBasis n) :
    (∀ p : Site n R, p ≠ s.prevSite → p ≠ s.site →
      placeBits s.afterShape x p = placeBits s.beforeShape y p) ↔
      ∀ i : Fin n, i ≠ previousRow s.row → i ≠ s.row → x i = y i := by
  have h := s.spectators_iff {previousRow s.row, s.row} (by simp) x y
  constructor
  · intro he i hi hj
    apply h.mp _ i (by simp [hi, hj])
    intro p hp
    apply he p
    · intro heq
      subst p
      exact hp.elim (fun hn => hn rfl) (fun hn => hn (by simp [prevSite]))
    · intro heq
      subst p
      exact hp.elim (fun hn => hn rfl) (fun hn => hn (by simp [site]))
  · intro he p hp hq
    apply h.mpr
    · intro i hi
      have hne₁ : i ≠ previousRow s.row := fun heq => hi (by simp [heq])
      have hne₂ : i ≠ s.row := fun heq => hi (by simp [heq])
      exact he i hne₁ hne₂
    · by_cases hc : p.2 = s.round.castSucc
      · right
        have hp₁ : p.1 ≠ previousRow s.row := fun h' => hp (Prod.ext h' hc)
        have hp₂ : p.1 ≠ s.row := fun h' => hq (Prod.ext h' hc)
        simp [hp₁, hp₂]
      · exact Or.inl hc

/-- At the first gate the only affected site and logical row are the top ones. -/
theorem top_spectators_iff {n R : ℕ} (s : DownwardStep n R) (x y : CompBasis n) :
    (∀ p : Site n R, p ≠ s.site →
      placeBits s.afterShape x p = placeBits s.beforeShape y p) ↔
      ∀ i : Fin n, i ≠ s.row → x i = y i := by
  have h := s.spectators_iff {s.row} (by simp) x y
  constructor
  · intro he i hi
    apply h.mp _ i (by simpa only [Finset.mem_singleton] using hi)
    intro p hp
    apply he p
    intro heq
    subst p
    exact hp.elim (fun hn => hn rfl) (fun hn => hn (by simp [site]))
  · intro he p hp
    apply h.mpr
    · simpa only [Finset.mem_singleton] using he
    · by_cases hc : p.2 = s.round.castSucc
      · right
        have hp' : p.1 ≠ s.row := fun hr => hp (Prod.ext hr hc)
        simpa only [Finset.mem_singleton] using hp'
      · exact Or.inl hc

end Qatlib.Papers.AdiabEquiv04.MainResults.GeometryClock.DownwardStep
