import OMAStatements.S_arxiv_2608_25330

-- Problem: arxiv-2608.25330
-- Credit: @akeybl (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_arxiv_2608_25330.main := by
  intro d hd β x₁ x hg
  generalize OMA.S_arxiv_2608_25330.parabolicHeight x₁ x = g at hg
  unfold OMA.S_arxiv_2608_25330.hessianEntries
  have key : Matrix.fromBlocks (Matrix.of fun (_ : Unit) (_ : Unit) => β - 1)
      (Matrix.of fun (_ : Unit) (j : Fin d) => -(β - 1) * x j)
      (Matrix.of fun (i : Fin d) (_ : Unit) => -(β - 1) * x i)
      (Matrix.of fun (i : Fin d) (j : Fin d) => (β - 1) * x i * x j - g * (1 : Matrix (Fin d) (Fin d) ℝ) i j)
      = Matrix.fromBlocks (1 : Matrix Unit Unit ℝ) 0 (Matrix.of fun (i : Fin d) (_ : Unit) => -x i)
          (1 : Matrix (Fin d) (Fin d) ℝ) *
        Matrix.fromBlocks (Matrix.of fun (_ : Unit) (_ : Unit) => β - 1)
          (Matrix.of fun (_ : Unit) (j : Fin d) => -(β - 1) * x j) 0
          ((-g) • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
    rw [Matrix.fromBlocks_multiply]
    congr 1
    · simp
    · simp
    · ext i j
      simp [Matrix.mul_apply]
      ring
    · ext i j
      simp [Matrix.mul_apply]
      ring
  have e1 : (g ^ (β - 2)) ^ (d + 1) * g ^ d = g ^ (((d : ℝ) + 1) * β - ((d : ℝ) + 1) - 1) := by
    rw [← Real.rpow_natCast (g ^ (β - 2)) (d + 1), ← Real.rpow_mul hg.le, ← Real.rpow_natCast g d,
      ← Real.rpow_add hg]
    congr 1
    push_cast
    ring
  rw [Matrix.det_smul, key, Matrix.det_mul, Matrix.det_fromBlocks_zero₁₂, Matrix.det_fromBlocks_zero₂₁,
    Matrix.det_one, Matrix.det_one, Matrix.det_smul, Matrix.det_one, Matrix.det_unique, ← e1]
  simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_fin, Matrix.of_apply]
  rw [neg_pow g d, mul_pow, add_comm 1 d]
  ring
