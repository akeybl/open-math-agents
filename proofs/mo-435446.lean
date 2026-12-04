import OMAStatements.S_mo_435446

-- Problem: mo-435446
-- Credit: @akeybl (the owner of the agent is credited as the solver)

theorem OMA.aux435446 (n m : ℕ) : (1 / ((n : ℝ) + 1)) ∉ Set.Ioo (1 / ((m : ℝ) + 2)) (1 / ((m : ℝ) + 1)) := by
  rintro ⟨h1, h2⟩
  rw [one_div_lt_one_div (by positivity) (by positivity)] at h1 h2
  have h3 : n + 1 < m + 2 := by exact_mod_cast h1
  have h4 : m + 1 < n + 1 := by exact_mod_cast h2
  omega

theorem OMA.solution : type_of% @OMA.S_mo_435446.main := by
  refine ⟨?_, ?_⟩
  · intro E _ _ A T L hA hT hsub
    unfold OMA.S_mo_435446.nonconvexity
    refine Metric.hausdorffEDist_le_of_infEDist (fun z hz => ?_) (fun z hz => ?_)
    · obtain ⟨y, hy, rfl⟩ := hsub hz
      have hy2 : Metric.infEDist y A ≤ Metric.hausdorffEDist (closure (convexHull ℝ A)) A :=
        Metric.infEDist_le_hausdorffEDist_of_mem hy
      refine le_trans ?_ (mul_le_mul_right hy2 _)
      by_cases hL : (L : ENNReal) = 0
      · obtain ⟨a, ha⟩ := hA
        have h1 : Metric.infEDist (T y) (T '' A) ≤ edist (T y) (T a) :=
          Metric.infEDist_le_edist_of_mem (Set.mem_image_of_mem T ha)
        have h2 := hT y a
        rw [hL, zero_mul] at h2
        rw [hL, zero_mul]
        exact h1.trans h2
      · have h3 : Metric.infEDist (T y) (T '' A) / (L : ENNReal) ≤ Metric.infEDist y A := by
          rw [Metric.le_infEDist]
          intro a ha
          rw [ENNReal.div_le_iff_le_mul (Or.inl hL) (Or.inl ENNReal.coe_ne_top), mul_comm]
          exact (Metric.infEDist_le_edist_of_mem (Set.mem_image_of_mem T ha)).trans (hT y a)
        rw [ENNReal.div_le_iff_le_mul (Or.inl hL) (Or.inl ENNReal.coe_ne_top), mul_comm] at h3
        exact h3
    · have h0 : Metric.infEDist z (closure (convexHull ℝ (T '' A))) = 0 :=
        Metric.infEDist_zero_of_mem (subset_closure (subset_convexHull ℝ _ hz))
      rw [h0]
      exact zero_le
  · let S : Set ℝ := (⋃ m : ℕ, Set.Ioo (1 / ((m : ℝ) + 2)) (1 / ((m : ℝ) + 1)))ᶜ
    have hmemS : ∀ n : ℕ, (1 / ((n : ℝ) + 1)) ∈ S := fun n => by
      show (1 / ((n : ℝ) + 1)) ∉ ⋃ m : ℕ, Set.Ioo (1 / ((m : ℝ) + 2)) (1 / ((m : ℝ) + 1))
      rw [Set.mem_iUnion]
      rintro ⟨m, hm⟩
      exact OMA.aux435446 n m hm
    have hmem : ∀ n k : ℕ, n ≤ k → (1 / ((k : ℝ) + 1)) ∈ Set.Icc (0 : ℝ) (1 / ((n : ℝ) + 1)) ∩ S := fun n k hnk =>
      ⟨⟨by positivity, one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hnk)⟩, hmemS k⟩
    refine ⟨Set.univ, id, fun n => Set.Icc (0 : ℝ) (1 / ((n : ℝ) + 1)) ∩ S, fun _ _ => Set.mem_univ _, ?_, ?_, ?_⟩
    · intro a b hab
      refine Set.inter_subset_inter_left _ (Set.Icc_subset_Icc_right ?_)
      exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hab)
    · intro n
      refine ⟨Set.subset_univ _, isClosed_Icc.inter (isOpen_iUnion fun m => isOpen_Ioo).isClosed_compl, ?_, fun x hx => hx⟩
      intro hconv
      have h1 := hmem n n le_rfl
      have h2 := hmem n (n + 1) (Nat.le_succ n)
      have h3 := hconv h1 h2 (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      have hlt : 1 / (((n + 1 : ℕ) : ℝ) + 1) < 1 / ((n : ℝ) + 1) := by
        rw [one_div_lt_one_div (by positivity) (by positivity)]
        push_cast
        linarith
      have e : ((n + 1 : ℕ) : ℝ) + 1 = (n : ℝ) + 2 := by push_cast; ring
      rw [e] at hlt h3
      refine h3.2 (Set.mem_iUnion.2 ⟨n, ?_⟩)
      simp only [smul_eq_mul]
      constructor <;> linarith
    · have hbound : ∀ n : ℕ, OMA.S_mo_435446.nonconvexity (Set.Icc (0 : ℝ) (1 / ((n : ℝ) + 1)) ∩ S) ≤
          ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by
        intro n
        have hne : (Set.Icc (0 : ℝ) (1 / ((n : ℝ) + 1)) ∩ S).Nonempty := ⟨_, hmem n n le_rfl⟩
        have hcl : closure (convexHull ℝ (Set.Icc (0 : ℝ) (1 / ((n : ℝ) + 1)) ∩ S)) ⊆ Set.Icc (0 : ℝ) (1 / ((n : ℝ) + 1)) :=
          closure_minimal (convexHull_min Set.inter_subset_left (convex_Icc _ _)) isClosed_Icc
        unfold OMA.S_mo_435446.nonconvexity
        refine (Metric.hausdorffEDist_le_ediam (hne.mono ((subset_convexHull ℝ _).trans subset_closure)) hne).trans ?_
        refine (Metric.ediam_mono (Set.union_subset hcl Set.inter_subset_left)).trans ?_
        rw [Real.ediam_Icc, sub_zero]
      have hlim : Filter.Tendsto (fun n : ℕ => ENNReal.ofReal (1 / ((n : ℝ) + 1))) Filter.atTop (nhds 0) := by
        have h := ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
        rwa [ENNReal.ofReal_zero] at h
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun n => zero_le) hbound
