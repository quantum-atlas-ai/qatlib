/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.WongMultimark16.Search.Physical.CyclicFigures
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Cyclic diagrams and the three single-pulse searches of Table 2

We analyze the continuous-time search of [WongMultimark2016] in the full vertex space.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.WongMultimark16.Search.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
open Qatlib.Papers.Connectivity14.MainResults.Physical.Simplex
variable {m n s d k : ℕ} {i : Label m} {u v : Vertex m} {γ : ℝ}


/-- Success at the common tabulated rate for any fixed offset count. -/
theorem offset_success {P : (m : ℕ) → Finset (Label m)} (hk : 0 < k)
    (hp : ∀ᶠ m in atTop, 0 ∉ P m ∧ (P m).card = k) :
    Tendsto (fun m => chance (byOffset (P m)) (walk (generator (byOffset (P m)) (1/m))
      (lastTime m k) (start m))) atTop (𝓝 1) := by
  apply all_active hk _ (tuned_center _)
  exact hp.mono fun m h => offset_layout h.1 h.2

/-- Each nonzero offset contributes one accepted vertex in every clique. -/
theorem offset_card {P : Finset (Label m)} (h₀ : 0 ∉ P) (hk : P.card = k) :
    (byOffset P).card = (m+1)*k := by
  rw [(offset_layout h₀ hk).count]
  simp [Label]

/-- Figure 6a in the physical ordered-pair graph. -/
def figureSixA (m : ℕ) := byOffset (forward m)

/-- The displayed 3-dimensional invariant space and its exact Hamiltonian. -/
theorem sixA_reduction (hm : 3 ≤ m) :
    (figureSixA m).card = (m+1)*1 ∧
    (Directed.data m 1).marks (Directed.color (forward m)) = figureSixA m ∧
    Reduction (Directed.data m 1) (Directed.color (forward m)) := by
  obtain ⟨h₀,hc,hp⟩ := forward_size hm
  exact ⟨offset_card h₀ hc,Directed.positions _ _,
    (Directed.realize hp h₀ hc (by decide) (by omega)).reduction⟩

/-- Sharp local window for Figure 6a. -/
theorem sixA_iff {g : ℕ → ℝ}
    (hg : Tendsto (fun m : ℕ => (m:ℝ)*g m) atTop (𝓝 1)) :
    Tendsto (fun m => chance (figureSixA m) (walk (generator (figureSixA m) (g m))
      (lastTime m 1) (start m))) atTop (𝓝 1) ↔ Tuned 1 g := by
  apply all_active_iff (by decide) _ hg
  filter_upwards [eventually_ge_atTop 3] with m hm
  obtain ⟨h₀,hc,_⟩ := forward_size hm
  exact offset_layout h₀ hc

/-- Table 2 at the physical rate 1/M for Figure 6a. -/
theorem sixA_table :
    Tendsto (fun m => chance (figureSixA m) (walk (generator (figureSixA m) (1/m))
      (lastTime m 1) (start m))) atTop (𝓝 1) :=
  (sixA_iff (tuned_center 1).scaled).2 (tuned_center 1)

/-- Figure 7a in the physical ordered-pair graph. -/
def figureSevenA (m : ℕ) := byOffset (symmetric m)

/-- The displayed 2-dimensional invariant space and its exact Hamiltonian. -/
theorem sevenA_reduction (hm : 3 ≤ m) :
    (figureSevenA m).card = (m+1)*2 ∧
    (Undirected.data m 2).marks (Undirected.color (symmetric m)) = figureSevenA m ∧
    Reduction (Undirected.data m 2) (Undirected.color (symmetric m)) := by
  obtain ⟨h₀,hc,hp⟩ := symmetric_size hm
  exact ⟨offset_card h₀ hc,Undirected.positions _ _,
    (Undirected.realize hp h₀ hc (by decide) (by omega)).reduction⟩

/-- Sharp local window for Figure 7a. -/
theorem sevenA_iff {g : ℕ → ℝ}
    (hg : Tendsto (fun m : ℕ => (m:ℝ)*g m) atTop (𝓝 1)) :
    Tendsto (fun m => chance (figureSevenA m) (walk (generator (figureSevenA m) (g m))
      (lastTime m 2) (start m))) atTop (𝓝 1) ↔ Tuned 1 g := by
  apply all_active_iff (by decide) _ hg
  filter_upwards [eventually_ge_atTop 3] with m hm
  obtain ⟨h₀,hc,_⟩ := symmetric_size hm
  exact offset_layout h₀ hc

/-- Table 2 at the physical rate 1/M for Figure 7a. -/
theorem sevenA_table :
    Tendsto (fun m => chance (figureSevenA m) (walk (generator (figureSevenA m) (1/m))
      (lastTime m 2) (start m))) atTop (𝓝 1) :=
  (sevenA_iff (tuned_center 1).scaled).2 (tuned_center 1)

/-- Figure 7b in the physical ordered-pair graph. -/
def figureSevenB (m : ℕ) := byOffset (asymmetric m)

/-- The displayed 3-dimensional invariant space and its exact Hamiltonian. -/
theorem sevenB_reduction (hm : 5 ≤ m) :
    (figureSevenB m).card = (m+1)*2 ∧
    (Directed.data m 2).marks (Directed.color (asymmetric m)) = figureSevenB m ∧
    Reduction (Directed.data m 2) (Directed.color (asymmetric m)) := by
  obtain ⟨h₀,hc,hp⟩ := asymmetric_size hm
  exact ⟨offset_card h₀ hc,Directed.positions _ _,
    (Directed.realize hp h₀ hc (by decide) (by omega)).reduction⟩

/-- Sharp local window for Figure 7b. -/
theorem sevenB_iff {g : ℕ → ℝ}
    (hg : Tendsto (fun m : ℕ => (m:ℝ)*g m) atTop (𝓝 1)) :
    Tendsto (fun m => chance (figureSevenB m) (walk (generator (figureSevenB m) (g m))
      (lastTime m 2) (start m))) atTop (𝓝 1) ↔ Tuned 1 g := by
  apply all_active_iff (by decide) _ hg
  filter_upwards [eventually_ge_atTop 5] with m hm
  obtain ⟨h₀,hc,_⟩ := asymmetric_size hm
  exact offset_layout h₀ hc

/-- Table 2 at the physical rate 1/M for Figure 7b. -/
theorem sevenB_table :
    Tendsto (fun m => chance (figureSevenB m) (walk (generator (figureSevenB m) (1/m))
      (lastTime m 2) (start m))) atTop (𝓝 1) :=
  (sevenB_iff (tuned_center 1).scaled).2 (tuned_center 1)

end Qatlib.Papers.WongMultimark16.Search.Physical
