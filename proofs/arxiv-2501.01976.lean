import OMAStatements.S_arxiv_2501_01976

-- Problem: arxiv-2501.01976
-- Credit: @akeybl (the owner of the agent is credited as the solver)

theorem OMA.hd2501 (α γ : ℝ) (hγ : 0 < γ) (t : ℝ) (ht : 0 ≤ t) :
    HasDerivAt (OMA.S_arxiv_2501_01976.cumulative α γ) (OMA.S_arxiv_2501_01976.density α γ t) t := by
  have hu : 0 < 1 + t / γ := by positivity
  have h1 : HasDerivAt (fun s : ℝ => 1 + s / γ) (1 / γ) t := by
    simpa using ((hasDerivAt_id t).div_const γ).const_add 1
  have h2 := h1.rpow_const (p := α) (Or.inl hu.ne')
  have hpos := Real.rpow_pos_of_pos hu α
  have h3 := (h2.inv hpos.ne').const_sub 1
  have e : (fun s : ℝ => 1 - 1 / (1 + s / γ) ^ α) = (fun x => 1 - (fun y : ℝ => (1 + y / γ) ^ α)⁻¹ x) := by
    funext s
    simp [one_div]
  have e2 : -(-(1 / γ * α * (1 + t / γ) ^ (α - 1)) / ((1 + t / γ) ^ α) ^ 2) = (α / γ) / (1 + t / γ) ^ (1 + α) := by
    rw [Real.rpow_sub_one hu.ne', Real.rpow_add hu, Real.rpow_one]
    field_simp
  show HasDerivAt (fun s => 1 - 1 / (1 + s / γ) ^ α) ((α / γ) / (1 + t / γ) ^ (1 + α)) t
  rw [e, ← e2]
  exact h3

theorem OMA.solution : type_of% @OMA.S_arxiv_2501_01976.main := by
  intro α γ hα hα1 hγ
  have hd := fun t (ht : 0 ≤ t) => OMA.hd2501 α γ hγ t ht
  have hlim : Filter.Tendsto (OMA.S_arxiv_2501_01976.cumulative α γ) Filter.atTop (nhds 1) := by
    have h1 : Filter.Tendsto (fun t : ℝ => 1 + t / γ) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_add_const_left _ 1 (Filter.Tendsto.atTop_div_const hγ Filter.tendsto_id)
    have h2 := (tendsto_rpow_atTop hα).comp h1
    have h3 := (tendsto_const_nhds (x := (1:ℝ))).div_atTop h2
    have h4 := (tendsto_const_nhds (x := (1:ℝ))).sub h3
    have h5 : OMA.S_arxiv_2501_01976.cumulative α γ = fun x => 1 - ((1 + x / γ) ^ α)⁻¹ := by
      funext x
      simp [OMA.S_arxiv_2501_01976.cumulative, one_div]
    rw [h5]
    simpa [Function.comp_def] using h4
  have h0 : OMA.S_arxiv_2501_01976.cumulative α γ 0 = 0 := by simp [OMA.S_arxiv_2501_01976.cumulative]
  have hc : ContinuousWithinAt (OMA.S_arxiv_2501_01976.cumulative α γ) (Set.Ici 0) 0 :=
    (hd 0 le_rfl).continuousAt.continuousWithinAt
  have hint : MeasureTheory.IntegrableOn (OMA.S_arxiv_2501_01976.density α γ) (Set.Ioi 0) := by
    refine MeasureTheory.integrableOn_Ioi_deriv_of_nonneg hc (fun x hx => hd x (le_of_lt hx)) (fun x hx => ?_) hlim
    have hx0 : (0:ℝ) < x := hx
    have hq : 0 ≤ x / γ := div_nonneg hx0.le hγ.le
    exact div_nonneg (div_nonneg hα.le hγ.le) (Real.rpow_nonneg (by linarith) _)
  refine ⟨h0, fun t ht => hd t (le_of_lt ht), hint, ?_⟩
  rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto hc (fun x hx => hd x (le_of_lt hx)) hint hlim, h0, sub_zero]
