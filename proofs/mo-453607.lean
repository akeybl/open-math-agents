import OMAStatements.S_mo_453607

-- Problem: mo-453607
-- Credit: @akeybl (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_453607.main := by
  intro i
  have h : (OMA.S_mo_453607.rays i).det = -1 := by simp [OMA.S_mo_453607.rays, Matrix.det_fin_two] <;> ring
  exact ⟨h, (Matrix.isUnit_iff_isUnit_det _).2 (by rw [h]; exact isUnit_one.neg)⟩
