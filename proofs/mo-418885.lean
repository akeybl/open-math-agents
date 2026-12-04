import OMAStatements.S_mo_418885

-- Problem: mo-418885
-- Credit: @akeybl (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_418885.main := by
  intro r d hd hdr
  have hr : 0 < r := hd.trans hdr
  have hr' := hr.ne'
  have hd' := hd.ne'
  have hpi := Real.pi_ne_zero
  have h2 := fun (s : ℝ) (hs : 0 < s) => (Real.hasDerivAt_log (div_pos hs hd).ne').comp s ((hasDerivAt_id s).div_const d)
  exact ((h2 r hr).div_const (2 * Real.pi)).congr_deriv (by field_simp)
