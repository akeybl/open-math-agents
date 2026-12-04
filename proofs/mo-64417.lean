import OMAStatements.S_mo_64417

-- Problem: mo-64417
-- Credit: @akeybl (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_64417.main := by
  intro n A μ hx
  obtain ⟨x, hx0, hAx⟩ := hx
  set W := OMA.S_mo_64417.numericalRange A with hW
  have hmem : μ ∈ W := by
    have hxn : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx0
    refine ⟨((‖x‖⁻¹ : ℝ) : ℂ) • x, ?_, ?_⟩
    · rw [norm_smul]
      simp [hxn]
    · rw [map_smul, hAx, inner_smul_left, inner_smul_right, inner_smul_right, inner_self_eq_norm_sq_to_K]
      simp
      have hxc : ((‖x‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hxn
      field_simp
  have hbd : ∀ z ∈ W, ‖z‖ ≤ ‖A‖ := by
    rintro z ⟨y, hy, rfl⟩
    calc ‖inner ℂ y (A y)‖ ≤ ‖y‖ * ‖A y‖ := norm_inner_le_norm _ _
      _ ≤ ‖y‖ * (‖A‖ * ‖y‖) := by gcongr; exact A.le_opNorm y
      _ = ‖A‖ := by rw [hy]; ring
  have hle : ‖μ‖ ≤ ‖A‖ := hbd μ hmem
  obtain ⟨e, he1, heμ⟩ : ∃ e : ℂ, ‖e‖ = 1 ∧ μ = ((‖μ‖ : ℝ) : ℂ) * e := by
    by_cases h0 : μ = 0
    · exact ⟨1, by simp, by simp [h0]⟩
    · have h1 : ((‖μ‖ : ℝ) : ℂ) ≠ 0 := by
        rw [Ne, Complex.ofReal_eq_zero]
        exact norm_ne_zero_iff.2 h0
      refine ⟨μ / ((‖μ‖ : ℝ) : ℂ), ?_, ?_⟩
      · rw [norm_div]
        simp [h0]
      · field_simp
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set q : ℂ := ((‖A‖ + ε : ℝ) : ℂ) * e with hq
  have hqn : ‖q‖ = ‖A‖ + ε := by
    rw [hq, norm_mul, he1, mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hqW : q ∉ W := fun h => by
    have h1 := hbd q h
    linarith
  have hdist : dist μ q = ‖A‖ - ‖μ‖ + ε := by
    rw [dist_comm, dist_eq_norm, hq]
    have h1 : ((‖A‖ + ε : ℝ) : ℂ) * e - μ = ((‖A‖ + ε - ‖μ‖ : ℝ) : ℂ) * e := by
      calc ((‖A‖ + ε : ℝ) : ℂ) * e - μ = ((‖A‖ + ε : ℝ) : ℂ) * e - ((‖μ‖ : ℝ) : ℂ) * e := by rw [← heμ]
        _ = ((‖A‖ + ε - ‖μ‖ : ℝ) : ℂ) * e := by push_cast; ring
    rw [h1, norm_mul, he1, mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    ring
  have hseg : ∃ f ∈ segment ℝ μ q, f ∈ frontier W := by
    by_contra hno
    have hno' : ∀ f ∈ segment ℝ μ q, f ∉ frontier W := fun f hf hfr => hno ⟨f, hf, hfr⟩
    have hpre : IsPreconnected (segment ℝ μ q) := (convex_segment μ q).isPreconnected
    have hsub : segment ℝ μ q ⊆ interior W ∪ (closure W)ᶜ := by
      intro f hf
      by_contra hc
      rw [Set.mem_union, not_or, Set.mem_compl_iff, not_not] at hc
      exact hno' f hf ⟨hc.2, hc.1⟩
    have h1 : μ ∈ interior W := by
      by_contra hc
      exact hno' μ (left_mem_segment ℝ μ q) ⟨subset_closure hmem, hc⟩
    have h2 : q ∈ (closure W)ᶜ := by
      intro hc
      exact hno' q (right_mem_segment ℝ μ q) ⟨hc, fun hi => hqW (interior_subset hi)⟩
    obtain ⟨f, -, hf1, hf2⟩ := hpre _ _ isOpen_interior isClosed_closure.isOpen_compl hsub
      ⟨μ, left_mem_segment ℝ μ q, h1⟩ ⟨q, right_mem_segment ℝ μ q, h2⟩
    exact hf2 (subset_closure (interior_subset hf1))
  obtain ⟨f, hfs, hff⟩ := hseg
  calc Metric.infDist μ (frontier W) ≤ dist μ f := Metric.infDist_le_dist_of_mem hff
    _ ≤ dist μ q := by
        have h3 := segment_subset_closedBall_left μ q hfs
        rw [Metric.mem_closedBall, dist_comm] at h3
        exact h3
    _ = ‖A‖ - ‖μ‖ + ε := hdist
