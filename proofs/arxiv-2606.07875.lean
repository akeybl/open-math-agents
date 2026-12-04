import OMAStatements.S_arxiv_2606_07875

-- Problem: arxiv-2606.07875
-- Credit: @akeybl (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_arxiv_2606_07875.main := by
  intro H _ _ _ S S₀ ρ η hρ h0 hη
  have key : ∀ v, (Real.sqrt ρ - η) * ‖v‖ ≤ ‖S v‖ := by
    intro v
    have h1 := Real.sqrt_le_sqrt (h0 v)
    rw [Real.sqrt_mul hρ.le, Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at h1
    have h2 : ‖(S - S₀) v‖ ≤ η * ‖v‖ :=
      ((S - S₀).le_opNorm v).trans (mul_le_mul_of_nonneg_right hη (norm_nonneg _))
    have h3 : ‖S₀ v‖ ≤ ‖S v‖ + ‖(S - S₀) v‖ := by
      have h4 : S₀ v = S v - (S - S₀) v := by simp
      rw [h4]; exact norm_sub_le _ _
    nlinarith [h1, h2, h3]
  refine ⟨fun v => ?_, fun hlt => ?_⟩
  · have h4 : max (Real.sqrt ρ - η) 0 * ‖v‖ ≤ ‖S v‖ := by
      rcases max_cases (Real.sqrt ρ - η) 0 with ⟨h, _⟩ | ⟨h, _⟩
      · rw [h]; exact key v
      · rw [h]; simp
    have h5 := pow_le_pow_left₀ (mul_nonneg (le_max_right _ _) (norm_nonneg v)) h4 2
    rwa [mul_pow] at h5
  · refine (injective_iff_map_eq_zero S).2 fun v hv => ?_
    have h6 := key v
    rw [hv, norm_zero] at h6
    have h7 : ‖v‖ ≤ 0 := le_of_not_gt fun hc => by
      have h8 := mul_pos (sub_pos.2 hlt) hc
      linarith
    exact norm_le_zero_iff.1 h7
