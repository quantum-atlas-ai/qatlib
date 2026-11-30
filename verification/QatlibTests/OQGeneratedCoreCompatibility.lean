/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.MatrixAccess.MatrixBackend.GeneratedWords.Neumann.SharedOriginalOracle
public import Qatlib.Concepts.NonNormalSpec.ResolventWord.NeumannProgram.SharedOriginalOracle

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace QatlibTests.GeneratedCoreCompatibility

/-- The relocated finite defect polynomial retains the existing all-matrix
value, including the empty sum at b = 0. -/
theorem same_defect {I : Type} [Fintype I] [DecidableEq I]
    (S : Matrix I I ℂ) (b : ℕ) :
    Qatlib.Concepts.MatrixAccess.MatrixBackend.GeneratedWords.Neumann.leftDefectNeumann S b =
      Qatlib.Concepts.NonNormalSpec.ResolventWord.NeumannProgram.leftDefectNeumann S b := rfl

/-- The same spectator lift queries the original data matrix at every branch. -/
theorem same_data_oracle {H : Type}
    (m : ℕ) (U : Matrix H H ℂ) :
    Qatlib.Concepts.MatrixAccess.MatrixBackend.GeneratedWords.Neumann.neumannDataOracle m U =
      Qatlib.Concepts.NonNormalSpec.ResolventWord.NeumannProgram.neumannDataOracle m U := rfl

/-- The entire uniform instruction list agrees with the accepted word,
without assuming any property of the supplied reflection matrix. -/
theorem same_uniform_word {H : Type} [DecidableEq H]
    (b : ℕ) (hb : 0 < b) (P : Matrix H H ℂ) :
    Qatlib.Concepts.MatrixAccess.MatrixBackend.GeneratedWords.Neumann.uniformNeumannWord b hb P =
      Qatlib.Concepts.NonNormalSpec.ResolventWord.NeumannProgram.uniformNeumannWord b hb P := rfl

/-- All labels retain the accepted three-matrix common-oracle body word. -/
theorem same_family_body {J H : Type} [DecidableEq J]
    (G1 G2 G3 : J → Matrix H H ℂ) :
    Qatlib.Concepts.MatrixAccess.MatrixBackend.GeneratedWords.Neumann.familyBodyWord G1 G2 G3 =
      Qatlib.Concepts.NonNormalSpec.ResolventWord.NeumannProgram.familyBodyWord G1 G2 G3 := rfl

end QatlibTests.GeneratedCoreCompatibility
