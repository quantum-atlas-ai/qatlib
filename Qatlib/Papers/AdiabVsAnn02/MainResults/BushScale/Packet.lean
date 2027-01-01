/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale.Transport
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A moving pin and the three low rows controlling a gap estimate
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale

open Real Coherent Tunneling Matrix Finset BushGap Critical
variable {n i j k : ℕ} {s t u v : ℝ}

open Filter
open scoped Topology
variable {l : Filter ℕ} {U : Ultrafilter ℕ} {a b r h d z ε δ : ℝ}
  {S : ℕ → ℝ} {I J : ℕ → ℕ}
variable {w y : ℝ}
variable {m p q : ℕ} {M E L g : ℝ} {b₀ c₀ : Fin 2}
open ActionRate (select compact_limit)
variable {D A B X₀ Y₀ F G H Z : ℕ → ℝ}
  {K P Q : ℕ → ℕ} {C R T : ℕ → Fin 2} {X Y : ℕ → Shape} {x : ℝ}
open Bifurcation

/-- A fixed positive lower comparison on a varying energy scale. -/
def Sharp (U : Ultrafilter ℕ) (S D : ℕ → ℝ) :=
  ∃ M : ℝ, 0 < M ∧ ∀ᶠ n in U, D n ≤ M*bushGapAt n (S n)

/-- Moving sites beneath the ground level plus one thousandth of the scale. -/
def Soft (U : Ultrafilter ℕ) (S D : ℕ → ℝ) (X : ℕ → Shape) (I : ℕ → ℕ) :=
  ∀ᶠ n in U, Near n (S n) (energy n (S n) (X n)+D n/1000) (I n)

/-- A choice of pin and low row at each physical size. -/
structure Packet (U : Ultrafilter ℕ) (S D : ℕ → ℝ) (X Y : ℕ → Shape)
    (P I J : ℕ → ℕ) (C : ℕ → Fin 2) : Prop where
  /-- The actual varying physical path. -/
  setup : Setup U S X
  /-- Positivity of the energy scale. -/
  positive : ∀ᶠ n in U, 0 < D n
  /-- Trial mass estimate and its three low layers. -/
  data : ∀ᶠ n in U, Witness n (S n) (D n/1000) (X n) (Y n) (P n) (I n) (J n) (C n)

/-- Existence of this moving choice on every positive scale. -/
theorem packet (g : Setup U S X) (hd : ∀ᶠ n in U, 0 < D n) :
    ∃ Y P I J C, Packet U S D X Y P I J C := by
  have hh := (g.modes.and hd).mono fun _ e => witness e.1 (div_nonneg e.2.le (by norm_num : (0:ℝ) ≤ 1000))
  obtain ⟨Y,hh⟩ := select hh
  obtain ⟨P,hh⟩ := select hh
  obtain ⟨I,hh⟩ := select hh
  obtain ⟨J,hh⟩ := select hh
  obtain ⟨C,hh⟩ := select hh
  exact ⟨Y,P,I,J,C,g,hd,hh⟩

/-- All the selected layers satisfy the same low threshold. -/
theorem Packet.sites (e : Packet U S D X Y P I J C) :
    Soft U S D X P ∧ Soft U S D X I ∧ Soft U S D X J :=
  ⟨e.data.mono fun _ h => h.first,e.data.mono fun n h =>
    ⟨h.right.trans h.last.1,C n,h.low⟩,e.data.mono fun _ h => h.last⟩

/-- A moving low layer belongs to the physical grid. -/
theorem Soft.valid (h : Soft U S D X I) : ∀ᶠ n in U, I n ≤ n := h.mono fun _ e => e.1

/-- The geometrical order of the three rows. -/
theorem Packet.ordered (e : Packet U S D X Y P I J C) :
    ∀ᶠ n in U, P n ≤ I n ∧ I n ≤ J n ∧ J n ≤ n :=
  e.data.mono fun _ h => ⟨h.left,h.right,h.last.1⟩

/-- The local row estimate and bounded path allowances imply the desired sharp lower comparison. -/
theorem Packet.lower (e : Packet U S D X Y P I J C)
    (he : Limited U (fun n => (site n (I n) (S n) (C n)-energy n (S n) (X n))/D n))
    (hM : 0 ≤ M) (hc : ∀ᶠ n in U,
      Charges n (S n) (X n) (I n) (J n) (C n) (D n*length (P n) (J n)^2) M) :
    Sharp U S D := by
  obtain ⟨t,ht⟩ := he
  let a := |t|+1
  have ha : 0 < a := by unfold a;positivity
  refine ⟨1000*(2+16*a*M),by positivity,?_⟩
  filter_upwards [e.data,e.positive,hc,ht] with n hn hd hh hv
  have hp := (le_div_iff₀ hd).mp (abs_le.mp hv).1
  have hx : energy n (S n) (X n)+D n/1000-site n (I n) (S n) (C n) ≤ a*D n := by
    unfold a
    linarith only [hp,hd,mul_le_mul_of_nonneg_right (le_abs_self t) hd.le]
  linarith only [hn.lower hd hM ha.le hh hx]

end Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale
