import OMAStatements.S_mo_342501

-- Problem: mo-342501
-- Credit: @akeybl (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_342501.main := by
  intro E _ _ f hf
  obtain ⟨v, hv⟩ := hf 1
  refine ⟨ContinuousLinearMap.toSpanSingleton ℝ v, fun t => ?_, (ContinuousLinearMap.toSpanSingleton ℝ v).uniformContinuous⟩
  rw [ContinuousLinearMap.toSpanSingleton_apply, map_smul, hv, smul_eq_mul, mul_one]
