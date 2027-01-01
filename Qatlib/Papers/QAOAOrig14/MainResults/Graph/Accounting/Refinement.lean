/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Graph.Accounting.Census
public import Qatlib.Papers.QAOAOrig14.MainResults.Graph.Accounting.Search
import Mathlib.Topology.Sequences

@[expose] public section

/-!
# Classical optimization from a single table of local weights

At fixed precision and depth a finite polynomial grid suffices. The
objective values of the returned settings approach the continuous
maximum, and every limiting setting is truly optimal.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults

open Qatlib.Papers.QAOADepthCut22.MainResults.Circuit
open Matrix

namespace Graph.Accounting

open Filter Topology
open Qatlib.Papers.QAOADepthCut22.MainResults

open Definitions

variable {p n q : ℕ}

open Optimization

/-- An integer mesh size for additive precision 1/(k+1). -/
def resolution (m n p k : ℕ) := 1 + 8*m*p*(n+2*m)*(k+1)

/-- The integer resolution covers the analytic Lipschitz budget. -/
theorem resolution_ge (m n p k : ℕ) :
    scale m n p / (1 / ((k:ℝ)+1)) ≤ resolution m n p k := by
  rw [one_div,div_inv_eq_mul,scale,resolution]
  push_cast
  calc
    _ ≤ 2 * (m:ℝ) * p * (n * 4 + m * (2*4)) * (k+1) := by
      gcongr <;> exact Real.pi_le_four
    _ ≤ _ := by linarith

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [G.LocallyFinite] [Fintype G.edgeSet] {D : ℕ} (hd : ∀ i, G.degree i ≤ D+1)

/-- The classical angles at the precision given by k. -/
def refined (p k : ℕ) :=
  choice hd p (resolution G.edgeFinset.card (Fintype.card V) p k)

/-- Feasibility and accuracy hold simultaneously for the returned setting. -/
theorem refined_spec (p k : ℕ) :
    refined hd p k ∈ box p ∧
      |objective (instanceOf G) (refined hd p k) - maximum (instanceOf G) p| ≤
        1/((k:ℝ)+1) := by
  obtain ⟨h₁,h₂⟩ := choice_accuracy hd p (by positivity)
    (by unfold resolution; omega) (resolution_ge _ _ p k)
  refine ⟨h₁,abs_le.mpr ⟨?_,?_⟩⟩
  · unfold refined;linarith only [h₂]
  · exact (sub_nonpos.mpr (le_maximum _ h₁)).trans (by positivity)

/-- The objective values of the classical searches converge to the
actual continuous optimum. The graph and its spectrum are arbitrary. -/
theorem classical_limit (p : ℕ) :
    Tendsto (fun k => objective (instanceOf G) (refined hd p k))
      atTop (𝓝 (maximum (instanceOf G) p)) := by
  have hx : Tendsto (fun k : ℕ => (k:ℝ) + 1) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  exact squeeze_zero (fun _ => norm_nonneg _) (fun k => (refined_spec hd p k).2)
    (tendsto_const_nhds.div_atTop hx)

/-- A maximizing real pair of angle vectors occurs as a subsequential
limit of the finite classical selections. -/
theorem maximizing_subsequence (p : ℕ) :
    ∃ a ∈ box p, objective (instanceOf G) a = maximum (instanceOf G) p ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (refined hd p ∘ φ) atTop (𝓝 a) := by
  obtain ⟨a,ha,φ,hφ,h⟩ := (isCompact_Icc : IsCompact (box p)).tendsto_subseq
    (fun k => (refined_spec hd p k).1)
  exact ⟨a,ha,tendsto_nhds_unique (((continuous_objective _).tendsto a).comp h)
    ((classical_limit hd p).comp hφ.tendsto_atTop),φ,hφ,h⟩

end Graph.Accounting

end Qatlib.Papers.QAOAOrig14.MainResults
