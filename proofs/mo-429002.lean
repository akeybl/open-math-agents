import OMAStatements.S_mo_429002

-- Problem: mo-429002
-- Credit: @akeybl (the owner of the agent is credited as the solver)

theorem OMA.choose2_429002 (n : ℕ) : 2 * (n + 1).choose 2 = (n + 1) * n := by
  induction n with
  | zero => simp
  | succ m ih =>
    have h : (m + 1 + 1).choose 2 = (m + 1).choose 1 + (m + 1).choose 2 := Nat.choose_succ_succ' (m + 1) 1
    rw [h, Nat.choose_one_right]
    nlinarith [ih]

theorem OMA.solution : type_of% @OMA.S_mo_429002.main := by
  intro n k E hE hk hkE
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro ⟨X, hXc, hXE⟩
    refine ⟨X, Finset.subset_univ _, E \ X.powersetCard 2, Finset.sdiff_subset, ?_, ?_, ?_⟩
    · intro x _ e he hxe
      by_cases hep : e ∈ X.powersetCard 2
      · exact Or.inl ((Finset.mem_powersetCard.1 hep).1 hxe)
      · exact Or.inr (Finset.mem_sdiff.2 ⟨he, hep⟩)
    · simp [hXc]
    · rw [Finset.card_sdiff_of_subset hXE, Finset.card_powersetCard, hXc]
      omega
  · rintro ⟨X, -, Y, hY, hcov, hcost, hS⟩
    have hXk : X.card ≤ k := by simpa using hcost
    have hsub : E \ Y ⊆ X.powersetCard 2 := by
      intro e he
      rw [Finset.mem_sdiff] at he
      refine Finset.mem_powersetCard.2 ⟨fun x hx => ?_, hE e he.1⟩
      rcases hcov x (Finset.mem_univ _) e he.1 hx with h | h
      · exact h
      · exact absurd h he.2
    have hc1 : (E \ Y).card ≤ (X.card).choose 2 := by
      have h := Finset.card_le_card hsub
      rwa [Finset.card_powersetCard] at h
    have hc2 : (E \ Y).card = E.card - Y.card := Finset.card_sdiff_of_subset hY
    have hYE : Y.card ≤ E.card := Finset.card_le_card hY
    rw [hc2] at hc1
    have hkey : k.choose 2 + X.card ≤ k + (X.card).choose 2 := by omega
    have hXeq : X.card = k := by
      by_contra hne
      have hlt : X.card < k := lt_of_le_of_ne hXk hne
      rcases Nat.eq_zero_or_pos X.card with h0 | hpos
      · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
        have h1 := OMA.choose2_429002 k'
        rw [h0] at hkey
        have h3 : (0 : ℕ).choose 2 = 0 := by simp
        rw [h3] at hkey
        have h4 : (k' + 1) * 3 ≤ (k' + 1) * k' := Nat.mul_le_mul_left _ (by omega)
        nlinarith
      · obtain ⟨j', hj⟩ : ∃ j', X.card = j' + 1 := ⟨X.card - 1, by omega⟩
        rw [hj] at hkey hlt
        obtain ⟨d, rfl⟩ : ∃ d, k = j' + 1 + d + 1 := ⟨k - (j' + 2), by omega⟩
        have h1 := OMA.choose2_429002 (j' + 1 + d)
        have h2 := OMA.choose2_429002 j'
        have h5 : 2 ≤ j' + d := by omega
        nlinarith [Nat.zero_le (j' * d), Nat.zero_le (d * d)]
    refine ⟨X, hXeq, ?_⟩
    have heq : E \ Y = X.powersetCard 2 := by
      refine Finset.eq_of_subset_of_card_le hsub ?_
      rw [Finset.card_powersetCard, hXeq, hc2]
      omega
    rw [← heq]
    exact Finset.sdiff_subset
  · rw [Finset.sum_congr rfl hE]
    simp [mul_comm]
