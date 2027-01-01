/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.ShellChain
public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.InvariantLower
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# No localized approximate modes near the spectrum of the free graph

We study the Hamiltonian and search guarantees of [ChakrabortyEtAl2016].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.SpatialWalk15.MainResults.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
open MeasureTheory SimpleGraph
open scoped Classical
namespace Regular
open Forest Common

variable {V : Type} [Fintype V] [DecidableEq V] {i j u v w x y z : V}
variable {G A : SimpleGraph V} {k r n m R L : ℕ}
variable {a b c d ε δ η σ E B K C M T q : ℝ}
variable {D : ℝ} {f g : V → ℝ} {u₀ : ℕ → ℝ} {e : ℝ}


/-- A local contradiction under the two numerical budgets for the
radius and the error. -/
theorem Signal.excludes (h : Signal G i k R B b D E η f g)
    (hr : 0 < R) (hc : 0 < c) (hx : c ≤ f i)
    (hR : 8*(1+D)/R < c^2/4) (ha : (32*R+4*D)*η ≤ c^2/4) :
    D*(1+margin D) < |E| := by
  by_contra! he
  have hd := h.ball.units.large
  have hu : |E| ≤ 2*D := by nlinarith [(margin_range hd).2]
  have hp := (mass_nonneg _ _).trans h.error
  have hf := (mass_at (Finset.mem_univ i) _).trans h.unit
  have hg := (mass_at (Finset.mem_univ i) _).trans h.error
  have hl := lower hd h.ball.units.lower h.ball.units.upper hc hx hf hg he
    (h₀ := (h.start hr).1) (h₁ := (h.start hr).2)
  linarith [upper h.chain hp hd hu hr]

/-- Pass from a physical energy witness to a mode at the correct
regular branching scale. -/
theorem regular_signal (h : Neighborhood G i k R B b D)
    (hl : Localized (driver G (1/k)) i e σ c) :
    ∃ f g, Signal G i k R B b D (-e*D) (D*σ) f g ∧ c ≤ f i := by
  obtain ⟨Z,⟨hz,hr⟩,hx⟩ := hl
  let u := op (shifted (driver G (1/k)-mark i) e) Z
  refine ⟨(fun v => (Z v).re),(fun v => D*(u v).re),?_,hx⟩
  refine ⟨h,(real_norm Z).trans hz,?_,rescaled_equation h.units.rate G i e Z⟩
  have hp : 0 < D := by linarith [h.units.large]
  have he := mass_mul (S := Finset.univ) (f := fun _ => D) hp.le
    (fun _ _ => (abs_of_pos hp).le) (fun v => (u v).re)
  exact he.trans (mul_le_mul_of_nonneg_left ((real_norm u).trans hr) hp.le)

/-- For a given amplitude and regular degree the radius and tolerances
are fixed before the graph, energy or mark is chosen. -/
theorem escape (hk : 2 ≤ k) (hc : 0 < c) :
    ∃ (R : ℕ) (δ η : ℝ), 0 < δ ∧ 0 < η ∧
      ∀ {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {i : V} {e σ : ℝ},
        UniformDegree G k → LocalTree G i R → σ ≤ η →
        Localized (driver G (1/k)) i e σ c → 1+δ < |e| := by
  obtain ⟨B,b,D,hd⟩ := units hk
  have hp : 0 < D := by linarith [hd.large]
  obtain ⟨R,hR⟩ := exists_nat_gt (8*(1+D)/(c^2/4))
  have hr : (0:ℝ) < R := lt_trans (by positivity) hR
  have ht : 8*(1+D)/R < c^2/4 := by
    rw [div_lt_iff₀ hr,mul_comm (c^2/4)]
    exact (div_lt_iff₀ (by positivity)).mp hR
  refine ⟨R,margin D,(c^2/4)/((32*R+4*D)*D),(margin_range hd.large).1,by positivity,?_⟩
  intro V _ _ G i e σ hg hl hs hz
  obtain ⟨f,g,h,hx⟩ := regular_signal (show Neighborhood G i k R B b D from ⟨hg,hd,hl⟩) hz
  rw [le_div_iff₀ (by positivity)] at hs
  have he := h.excludes (by exact_mod_cast hr) hc hx ht (by linarith)
  rw [abs_mul,abs_neg,abs_of_pos hp,mul_comm |e|] at he
  exact lt_of_mul_lt_mul_left he hp.le

end Regular

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
