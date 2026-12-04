import OMAStatements.S_mo_382398

-- Problem: mo-382398
-- Credit: @akeybl (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_382398.main := by
  intro K F x x₀ t ht hK hF hx
  rw [hx]
  have h0 := intervalIntegral.integral_nonneg (μ := MeasureTheory.volume) ht (fun s hs => mul_nonneg (hK s hs) (hF s hs))
  linarith
