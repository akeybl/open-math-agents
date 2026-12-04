import OMAStatements.S_mo_343394

-- Problem: mo-343394
-- Credit: @akeybl (the owner of the agent is credited as the solver)

section
open OMA.S_mo_343394

theorem OMA.nss343394 (T : Tuple 2) (hT : ∀ i, T i 1 0 = 0) (N : Mat 2) (hN : N ∈ generated T)
    (hN0 : N ≠ 0) (h00 : N 0 0 = 0) (h11 : N 1 1 = 0) (h10 : N 1 0 = 0) :
    ¬ IsSemisimpleRing (generated T) := by
  intro hss
  have hU : ∀ a ∈ generated T, a 1 0 = 0 := by
    intro a ha
    refine Algebra.adjoin_induction (p := fun a _ => a 1 0 = 0) ?_ ?_ ?_ ?_ ha
    · rintro _ ⟨i, rfl⟩
      exact hT i
    · intro r
      simp [Algebra.algebraMap_eq_smul_one]
    · intro a b _ _ h1 h2
      simp [h1, h2]
    · intro a b _ _ h1 h2
      simp [Matrix.mul_apply, Fin.sum_univ_two, h1, h2]
  obtain ⟨J, hJ⟩ := exists_isCompl (Submodule.span (generated T) {(⟨N, hN⟩ : generated T)})
  have h1 : (1 : generated T) ∈ Submodule.span (generated T) {(⟨N, hN⟩ : generated T)} ⊔ J := by
    rw [hJ.sup_eq_top]
    trivial
  obtain ⟨y, hy, j, hj, hyj⟩ := Submodule.mem_sup.1 h1
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hy
  have h3 : (⟨N, hN⟩ : generated T) * (a • (⟨N, hN⟩ : generated T)) = 0 := by
    apply Subtype.ext
    show N * (a.1 * N) = 0
    have ha := hU a.1 a.2
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, h00, h11, h10, ha]
  have h2 : (⟨N, hN⟩ : generated T) = (⟨N, hN⟩ : generated T) * j := by
    have h4 := congrArg (fun z => (⟨N, hN⟩ : generated T) * z) hyj
    simp only [mul_add, h3, zero_add, mul_one] at h4
    exact h4.symm
  have h5 : (⟨N, hN⟩ : generated T) ∈ J := by
    rw [h2]
    exact J.smul_mem _ hj
  have h6 : (⟨N, hN⟩ : generated T) ∈ Submodule.span (generated T) {(⟨N, hN⟩ : generated T)} ⊓ J :=
    ⟨Submodule.mem_span_singleton_self _, h5⟩
  rw [hJ.inf_eq_bot] at h6
  exact hN0 (congrArg Subtype.val ((Submodule.mem_bot _).1 h6))

open scoped IsMulCommutative in
theorem OMA.ss343394 : IsSemisimpleRing (generated (![Matrix.diagonal ![1, 0], 0] : Tuple 2)) := by
  change IsSemisimpleRing ↥(Algebra.adjoin ℝ (Set.range (![Matrix.diagonal ![1, 0], 0] : Tuple 2)))
  have hcomm : ∀ a ∈ Set.range (![Matrix.diagonal ![1, 0], 0] : Tuple 2),
      ∀ b ∈ Set.range (![Matrix.diagonal ![1, 0], 0] : Tuple 2), a * b = b * a := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    fin_cases i <;> fin_cases j <;> simp
  have hc := Algebra.isMulCommutative_adjoin ℝ hcomm
  have hdiag : ∀ a ∈ generated (![Matrix.diagonal ![1, 0], 0] : Tuple 2), ∃ v : Fin 2 → ℝ, a = Matrix.diagonal v := by
    intro a ha
    refine Algebra.adjoin_induction (p := fun a _ => ∃ v : Fin 2 → ℝ, a = Matrix.diagonal v) ?_ ?_ ?_ ?_ ha
    · rintro _ ⟨i, rfl⟩
      fin_cases i
      · exact ⟨![1, 0], rfl⟩
      · exact ⟨0, by simp⟩
    · intro r
      exact ⟨fun _ => r, by simp [Algebra.algebraMap_eq_smul_one, Matrix.smul_one_eq_diagonal]⟩
    · rintro a b _ _ ⟨v, rfl⟩ ⟨w, rfl⟩
      exact ⟨fun i => v i + w i, Matrix.diagonal_add v w⟩
    · rintro a b _ _ ⟨v, rfl⟩ ⟨w, rfl⟩
      exact ⟨v * w, by simp⟩
  have hred : IsReduced (Algebra.adjoin ℝ (Set.range (![Matrix.diagonal ![1, 0], 0] : Tuple 2))) := by
    refine ⟨fun x hx => ?_⟩
    obtain ⟨k, hk⟩ := hx
    obtain ⟨v, hv⟩ := hdiag x.1 x.2
    apply Subtype.ext
    have h1 : x.1 ^ k = 0 := by
      have := congrArg Subtype.val hk
      simpa using this
    rw [hv, Matrix.diagonal_pow] at h1
    have h2 : v ^ k = 0 := Matrix.diagonal_injective (by rw [h1]; simp)
    have h3 : v = 0 := by
      funext i
      have h4 : v i ^ k = 0 := congrFun h2 i
      by_contra hne
      exact pow_ne_zero k hne h4
    rw [hv, h3]
    simp
  have hart : IsArtinianRing (Algebra.adjoin ℝ (Set.range (![Matrix.diagonal ![1, 0], 0] : Tuple 2))) :=
    IsArtinianRing.of_finite ℝ _
  exact IsArtinianRing.isSemisimpleRing_of_isReduced _

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_343394.main) := by
  intro h
  let A : Tuple 2 := ![Matrix.diagonal ![1, 0], 0]
  let N : Mat 2 := !![0, 1; 0, 0]
  have hN0 : N ≠ 0 := fun h0 => by
    have := congrFun (congrFun h0 0) 1
    simp [N] at this
  have hadm : ∀ ε : ℝ, ε ≠ 0 → admissible A ![0, ε • N] := by
    intro ε hε
    refine OMA.nss343394 (A + ![0, ε • N]) ?_ N ?_ hN0 (by simp [N]) (by simp [N]) (by simp [N])
    · intro i
      fin_cases i <;> simp [A, N]
    · have h1 : ε • N ∈ generated (A + ![0, ε • N]) := by
        refine Algebra.subset_adjoin ⟨1, ?_⟩
        simp [A]
      have h2 := (generated (A + ![0, ε • N])).smul_mem h1 ε⁻¹
      rwa [smul_smul, inv_mul_cancel₀ hε, one_smul] at h2
  let p : Seminorm ℝ (Tuple 2) := Seminorm.of (fun v => ∑ i, ∑ j, ∑ k, |v i j k|)
    (fun v w => by
      simp only [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => abs_add_le _ _)
    (fun c v => by
      simp only [Finset.mul_sum, Real.norm_eq_abs, ← abs_mul]
      rfl)
  have hp : ∀ v, p v = 0 → v = 0 := by
    intro v hv
    have hv' : (∑ i, ∑ j, ∑ k, |v i j k|) = 0 := hv
    funext i
    ext j k
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Finset.sum_nonneg fun j _ =>
      Finset.sum_nonneg fun k _ => abs_nonneg (v i j k))).1 hv' i (Finset.mem_univ _)
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ =>
      Finset.sum_nonneg fun k _ => abs_nonneg (v i j k))).1 h1 j (Finset.mem_univ _)
    have h3 := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => abs_nonneg (v i j k))).1 h2 k (Finset.mem_univ _)
    exact abs_eq_zero.1 h3
  obtain ⟨E, hE, hmin⟩ := h 2 A (by
      intro i j
      fin_cases i <;> fin_cases j <;> simp [A, Commute, SemiconjBy]) OMA.ss343394 p hp ⟨_, hadm 1 one_ne_zero⟩
  have hsm : ∀ ε : ℝ, ε ≠ 0 → p E ≤ |ε| * p ![0, N] := by
    intro ε hε
    have h1 := hmin _ (hadm ε hε)
    have h2 : (![0, ε • N] : Tuple 2) = ε • ![0, N] := by
      funext i
      fin_cases i <;> simp
    rw [h2, map_smul_eq_mul, Real.norm_eq_abs] at h1
    exact h1
  have hE0 : p E = 0 := by
    refine le_antisymm ?_ (apply_nonneg p E)
    refine le_of_forall_pos_lt_add fun δ hδ => ?_
    have hq : 0 ≤ p ![0, N] := apply_nonneg p _
    have h1 := hsm (δ / (p ![0, N] + 1)) (by positivity)
    rw [abs_of_pos (by positivity)] at h1
    have h2 : δ / (p ![0, N] + 1) * p ![0, N] < δ := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith
    linarith
  have hEz := hp E hE0
  rw [hEz] at hE
  apply hE
  have e : A + 0 = A := add_zero A
  rw [e]
  exact OMA.ss343394
end
