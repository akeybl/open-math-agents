import OMAStatements.S_mo_385743

-- Problem: mo-385743
-- Credit: @akeybl (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_385743.main := by
  intro m hm
  have key : ∀ a b m : ℤ, m ≠ 0 → m * a = m * b → a = b := fun a b m hm h => mul_left_cancel₀ hm h
  refine ⟨{ toFun := fun g => match g with
              | DihedralGroup.r z => DihedralGroup.r (m * z)
              | DihedralGroup.sr z => DihedralGroup.sr (m * z)
            map_one' := ?_
            map_mul' := ?_ }, ?_, fun z => rfl, fun z => rfl⟩
  · show DihedralGroup.r (m * 0) = 1
    rw [mul_zero]; rfl
  · rintro (a | a) (b | b) <;> simp [mul_add, mul_sub]
  · rintro (a | a) (b | b) h
    · have h' : DihedralGroup.r (m * a) = DihedralGroup.r (m * b) := h
      rw [DihedralGroup.r.injEq] at h'
      rw [key a b m hm h']
    · exact absurd (show DihedralGroup.r (m * a) = DihedralGroup.sr (m * b) from h) (by simp)
    · exact absurd (show DihedralGroup.sr (m * a) = DihedralGroup.r (m * b) from h) (by simp)
    · have h' : DihedralGroup.sr (m * a) = DihedralGroup.sr (m * b) := h
      rw [DihedralGroup.sr.injEq] at h'
      rw [key a b m hm h']
