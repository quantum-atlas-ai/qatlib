/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOACSP16.MainResults.RealWeights.Spectral

@[expose] public section

/-!
# A size-varying formulation of the typical ground-energy bound

The qubit sets, Pauli words, the measures, the number of terms
and their occurrence bound can all change along the sequence.
Only the fixed arity and amplitude bounds enter the gain constant.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults.RealWeights.Hamiltonian

open MeasureTheory Grid Pauli Filter Topology

variable {V : ℕ → Type} [∀ n, Fintype (V n)] [∀ n, DecidableEq (V n)]
variable {m d : ℕ → ℕ} {k : ℕ} {a B : ℝ}

/-- The actual input probability tends to one under the scale
condition inherited from Section 4.3. This includes the usual
bounded-degree regime with a diverging number of terms. -/
theorem high_probability (H : ∀ n, Hamiltonian (V n) (m n))
    (M : ∀ n, Fin (m n) → Measure (Input B)) [∀ n i, IsProbabilityMeasure (M n i)]
    (ha : 0 < a) (hB : 0 < B) (ha' : ∀ n i, ∀ᵐ w ∂M n i, a ≤ |w.val|)
    (hc : ∀ n i, ∫ w, w.val ∂M n i = 0)
    (hw : ∀ n i, (sites ((H n).symbol i)).card ≤ k)
    (hd : ∀ n j, (Finset.univ.filter fun i => j ∈ sites ((H n).symbol i)).card ≤ d n)
    (hm : ∀ n, 0 < m n) (hk : 0 < k) (hd' : ∀ n, 0 < d n)
    (hg : Tendsto (fun n => (d n:ℝ)^3 / m n) atTop (𝓝 0)) :
    let c := Pauli.factor k a B / 2
    0 < c ∧ Tendsto (fun n =>
      (Measure.pi (M n)).real {w | ground ((H n).operator (fun i => (w i).val)) ≤
        -(c * m n / Real.sqrt (d n))}) atTop (𝓝 1) := by
  intro c
  refine ⟨half_pos (factor_pos k ha hB),?_⟩
  let v := Pauli.floor k a
  have he : Tendsto (fun n => 1 - Budget.loss (2*k) (d n) (m n) B v) atTop (𝓝 1) := by
    have hh := (tendsto_const_nhds (x := (1:ℝ))).sub
      ((tendsto_const_nhds (x := (16:ℝ))).mul
        ((tendsto_const_nhds (x := Uniform.loss (2*k) (Budget.normalized B v))).mul hg))
    simpa only [Budget.loss,mul_zero,sub_zero] using hh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le he tendsto_const_nhds ?_
    (fun _ => measureReal_le_one)
  intro n
  have h := ((H n).minimum (M n) ha hB (ha' n) (hc n) (hw n) (hd n) (hm n) hk (hd' n)).2
  simp only [(margin_eq k (d n) (m n) ha hB).2] at h
  exact h

end Qatlib.Papers.QAOACSP16.MainResults.RealWeights.Hamiltonian
