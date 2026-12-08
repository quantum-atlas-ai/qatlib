module

public import Qatlib.Concepts.MonteCarloMean.FinDistBounds.ProjectiveMoment
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# A qubit state two-design from the six signed Pauli axes

The test computes all sixteen entries in the two-copy moment. The two trace
pairings below then hold for arbitrary test operators on the actual qubit.
-/

@[expose] public section

set_option autoImplicit false
namespace QatlibTests.ProjectiveMoment
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open scoped BigOperators Kronecker

/-- Draw each choice of a Pauli axis and each eigenvalue with equal probability. -/
noncomputable def axesLaw : FinDist (Fin 3 × Bool) where
  prob _ := 1/6
  nonneg _ := by norm_num
  sum_one := by norm_num

/-- The three Hermitian Pauli observables in the computational basis. -/
noncomputable def axis (a : Fin 3) : Operator 2 :=
  if a = 0 then !![0,1;1,0] else if a = 1 then !![0,-Complex.I;Complex.I,0] else !![1,0;0,-1]

/-- The two spectral effects of the selected Hermitian Pauli. -/
noncomputable def projector (s : Fin 3 × Bool) : Operator 2 :=
  (1/2 : ℂ) • (1 + (if s.2 then (-1:ℂ) else 1) • axis s.1)

/-- The six actual qubit projectors satisfy the two-copy design tensor, entry by entry. -/
theorem axes_moment : HasProjectiveMoment axesLaw projector := by
  have hI : (1/2 : ℂ)*Complex.I*((1/2)*Complex.I) = -(1/4) := by
    calc
      _ = (1/4 : ℂ) * Complex.I^2 := by ring
      _ = _ := by rw [Complex.I_sq]; norm_num
  unfold HasProjectiveMoment
  ext ⟨i,j⟩ ⟨k,l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    norm_num [axesLaw, projector, axis, permMatrix, Fintype.sum_prod_type,
      Fin.sum_univ_three, Matrix.kroneckerMap_apply, Matrix.one_apply] <;> norm_num [hI]

/-- In dimension two, the contraction of the Pauli design evaluates both arbitrary
quadratic forms with normalization six. -/
public theorem pauli_trace_contraction (A B : Operator 2) :
    (∑ s, (axesLaw.prob s : ℂ) * (A * projector s).trace * (B * projector s).trace) =
      (A.trace * B.trace + (A * B).trace) / 6 := by
  convert projective_moment_traces axesLaw projector axes_moment A B using 1
  norm_num

end QatlibTests.ProjectiveMoment
