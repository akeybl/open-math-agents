import OMAStatements.S_mo_449548

-- Problem: mo-449548
-- Credit: @akeybl (the owner of the agent is credited as the solver)

section
open scoped InnerProductSpace ComplexConjugate

theorem OMA.spi449548 (x y : EuclideanSpace ℂ (Fin 2)) :
    ⟪x, y⟫_ℂ = conj (x 0) * y 0 + conj (x 1) * y 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

theorem OMA.rei449548 (x y : EuclideanSpace ℝ (Fin 3)) :
    ⟪x, y⟫_ℝ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_three, mul_comm]

theorem OMA.pairA449548 (p q : EuclideanSpace ℂ (Fin 2)) (a b : EuclideanSpace ℝ (Fin 3))
    (Ha : (Matrix.of fun i j => p i * conj (p j)) = (1 / 2 : ℂ) •
        !![(1 + a 2 : ℂ), a 0 - a 1 * Complex.I; a 0 + a 1 * Complex.I, 1 - a 2])
    (Hb : (Matrix.of fun i j => q i * conj (q j)) = (1 / 2 : ℂ) •
        !![(1 + b 2 : ℂ), b 0 - b 1 * Complex.I; b 0 + b 1 * Complex.I, 1 - b 2]) :
    ‖⟪p, q⟫_ℂ‖ ^ 2 = (1 + ⟪a, b⟫_ℝ) / 2 ∧ ‖p 0 * q 1 - p 1 * q 0‖ ^ 2 = (1 - ⟪a, b⟫_ℝ) / 2 := by
  have a00 : p 0 * conj (p 0) = 1 / 2 * (1 + (a 2 : ℂ)) := congrFun (congrFun Ha 0) 0
  have a01 : p 0 * conj (p 1) = 1 / 2 * ((a 0 : ℂ) - (a 1 : ℂ) * Complex.I) := congrFun (congrFun Ha 0) 1
  have a10 : p 1 * conj (p 0) = 1 / 2 * ((a 0 : ℂ) + (a 1 : ℂ) * Complex.I) := congrFun (congrFun Ha 1) 0
  have a11 : p 1 * conj (p 1) = 1 / 2 * (1 - (a 2 : ℂ)) := congrFun (congrFun Ha 1) 1
  have b00 : q 0 * conj (q 0) = 1 / 2 * (1 + (b 2 : ℂ)) := congrFun (congrFun Hb 0) 0
  have b01 : q 0 * conj (q 1) = 1 / 2 * ((b 0 : ℂ) - (b 1 : ℂ) * Complex.I) := congrFun (congrFun Hb 0) 1
  have b10 : q 1 * conj (q 0) = 1 / 2 * ((b 0 : ℂ) + (b 1 : ℂ) * Complex.I) := congrFun (congrFun Hb 1) 0
  have b11 : q 1 * conj (q 1) = 1 / 2 * (1 - (b 2 : ℂ)) := congrFun (congrFun Hb 1) 1
  constructor
  · have key : ⟪p, q⟫_ℂ * conj ⟪p, q⟫_ℂ = (((1 + ⟪a, b⟫_ℝ) / 2 : ℝ) : ℂ) := by
      rw [OMA.spi449548, OMA.rei449548]
      simp only [map_add, map_mul, Complex.conj_conj]
      push_cast
      linear_combination (q 0 * conj (q 0)) * a00 + (1 / 2 * (1 + (a 2 : ℂ))) * b00 +
        (q 0 * conj (q 1)) * a10 + (1 / 2 * ((a 0 : ℂ) + (a 1 : ℂ) * Complex.I)) * b01 +
        (q 1 * conj (q 0)) * a01 + (1 / 2 * ((a 0 : ℂ) - (a 1 : ℂ) * Complex.I)) * b10 +
        (q 1 * conj (q 1)) * a11 + (1 / 2 * (1 - (a 2 : ℂ))) * b11 +
        (-(a 1 : ℂ) * (b 1 : ℂ) / 2) * Complex.I_sq
    rw [Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_inj] at key
    exact key
  · have key : (p 0 * q 1 - p 1 * q 0) * conj (p 0 * q 1 - p 1 * q 0) = (((1 - ⟪a, b⟫_ℝ) / 2 : ℝ) : ℂ) := by
      rw [OMA.rei449548]
      simp only [map_sub, map_mul]
      push_cast
      linear_combination (q 1 * conj (q 1)) * a00 + (1 / 2 * (1 + (a 2 : ℂ))) * b11 -
        (q 1 * conj (q 0)) * a01 - (1 / 2 * ((a 0 : ℂ) - (a 1 : ℂ) * Complex.I)) * b10 -
        (q 0 * conj (q 1)) * a10 - (1 / 2 * ((a 0 : ℂ) + (a 1 : ℂ) * Complex.I)) * b01 +
        (q 0 * conj (q 0)) * a11 + (1 / 2 * (1 - (a 2 : ℂ))) * b00 +
        ((a 1 : ℂ) * (b 1 : ℂ) / 2) * Complex.I_sq
    rw [Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_inj] at key
    exact key

theorem OMA.exist449548 (a : EuclideanSpace ℝ (Fin 3)) (ha : ‖a‖ = 1) :
    ∃ p : EuclideanSpace ℂ (Fin 2), (Matrix.of fun i j => p i * conj (p j)) = (1 / 2 : ℂ) •
        !![(1 + a 2 : ℂ), a 0 - a 1 * Complex.I; a 0 + a 1 * Complex.I, 1 - a 2] := by
  have hsq : a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 = 1 := by
    have h1 := EuclideanSpace.norm_eq a
    rw [ha] at h1
    have h2 := Real.sqrt_eq_one.1 h1.symm
    simpa [Fin.sum_univ_three] using h2
  by_cases h : a 2 = -1
  · have h0 : a 0 = 0 := by
      have : a 0 ^ 2 = 0 := by
        rw [h] at hsq
        nlinarith [sq_nonneg (a 0), sq_nonneg (a 1)]
      exact pow_eq_zero_iff two_ne_zero |>.1 this
    have h1 : a 1 = 0 := by
      have : a 1 ^ 2 = 0 := by
        rw [h] at hsq
        nlinarith [sq_nonneg (a 0), sq_nonneg (a 1)]
      exact pow_eq_zero_iff two_ne_zero |>.1 this
    refine ⟨!₂[0, 1], ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h, h0, h1]
    norm_num
  · have hge : -1 ≤ a 2 := by nlinarith [sq_nonneg (a 0), sq_nonneg (a 1)]
    have hpos : 0 < 1 + a 2 := by
      rcases eq_or_lt_of_le hge with h' | h'
      · exact absurd h'.symm h
      · linarith
    have hs2 : Real.sqrt (2 * (1 + a 2)) * Real.sqrt (2 * (1 + a 2)) = 2 * (1 + a 2) :=
      Real.mul_self_sqrt (by linarith)
    have hs : 0 < Real.sqrt (2 * (1 + a 2)) := Real.sqrt_pos.2 (by linarith)
    generalize Real.sqrt (2 * (1 + a 2)) = s at hs2 hs
    have hAA : (1 + a 2) / s * ((1 + a 2) / s) = 1 / 2 * (1 + a 2) := by
      rw [div_mul_div_comm, hs2]
      field_simp
    have hAB : (1 + a 2) / s * (a 0 / s) = 1 / 2 * a 0 := by
      rw [div_mul_div_comm, hs2]
      field_simp
    have hAC : (1 + a 2) / s * (a 1 / s) = 1 / 2 * a 1 := by
      rw [div_mul_div_comm, hs2]
      field_simp
    have hBC : a 0 / s * (a 0 / s) + a 1 / s * (a 1 / s) = 1 / 2 * (1 - a 2) := by
      rw [div_mul_div_comm, div_mul_div_comm, hs2, ← add_div, div_eq_iff (by linarith)]
      linear_combination hsq
    generalize (1 + a 2) / s = A at hAA hAB hAC
    generalize a 0 / s = B at hAB hBC
    generalize a 1 / s = C at hAC hBC
    have cAA : (A : ℂ) * (A : ℂ) = 1 / 2 * (1 + (a 2 : ℂ)) := by
      have h := congrArg Complex.ofReal hAA
      push_cast at h
      linear_combination h
    have cAB : (A : ℂ) * (B : ℂ) = 1 / 2 * (a 0 : ℂ) := by
      have h := congrArg Complex.ofReal hAB
      push_cast at h
      linear_combination h
    have cAC : (A : ℂ) * (C : ℂ) = 1 / 2 * (a 1 : ℂ) := by
      have h := congrArg Complex.ofReal hAC
      push_cast at h
      linear_combination h
    have cBC : (B : ℂ) * (B : ℂ) + (C : ℂ) * (C : ℂ) = 1 / 2 * (1 - (a 2 : ℂ)) := by
      have h := congrArg Complex.ofReal hBC
      push_cast at h
      linear_combination h
    refine ⟨!₂[(A : ℂ), (B : ℂ) + (C : ℂ) * Complex.I], ?_⟩
    ext i j
    fin_cases i <;> fin_cases j
    · show (A : ℂ) * conj (A : ℂ) = 1 / 2 * (1 + (a 2 : ℂ))
      rw [Complex.conj_ofReal]
      linear_combination cAA
    · show (A : ℂ) * conj ((B : ℂ) + (C : ℂ) * Complex.I) = 1 / 2 * ((a 0 : ℂ) - (a 1 : ℂ) * Complex.I)
      simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
      linear_combination cAB - Complex.I * cAC
    · show ((B : ℂ) + (C : ℂ) * Complex.I) * conj (A : ℂ) = 1 / 2 * ((a 0 : ℂ) + (a 1 : ℂ) * Complex.I)
      rw [Complex.conj_ofReal]
      linear_combination cAB + Complex.I * cAC
    · show ((B : ℂ) + (C : ℂ) * Complex.I) * conj ((B : ℂ) + (C : ℂ) * Complex.I) = 1 / 2 * (1 - (a 2 : ℂ))
      simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
      linear_combination cBC - (C : ℂ) ^ 2 * Complex.I_sq

theorem OMA.solution : type_of% @OMA.S_mo_449548.main := by
  intro v hv f hf
  have hfacts : ∀ ψ : Fin 4 → EuclideanSpace ℂ (Fin 2),
      (∀ a, (Matrix.of fun i j => ψ a i * conj (ψ a j)) = (1 / 2 : ℂ) •
        !![(1 + v a 2 : ℂ), v a 0 - v a 1 * Complex.I; v a 0 + v a 1 * Complex.I, 1 - v a 2]) →
      ‖⟪ψ 0, ψ 1⟫_ℂ * ⟪ψ 2, ψ 3⟫_ℂ‖ ^ 2 = (1 + ⟪v 0, v 1⟫_ℝ) / 2 * ((1 + ⟪v 2, v 3⟫_ℝ) / 2) ∧
      ‖⟪ψ 0, ψ 3⟫_ℂ * ⟪ψ 2, ψ 1⟫_ℂ‖ ^ 2 = (1 + ⟪v 0, v 3⟫_ℝ) / 2 * ((1 + ⟪v 1, v 2⟫_ℝ) / 2) ∧
      ‖⟪ψ 0, ψ 1⟫_ℂ * ⟪ψ 2, ψ 3⟫_ℂ - ⟪ψ 0, ψ 3⟫_ℂ * ⟪ψ 2, ψ 1⟫_ℂ‖ ^ 2 =
        (1 - ⟪v 0, v 2⟫_ℝ) / 2 * ((1 - ⟪v 1, v 3⟫_ℝ) / 2) ∧
      4 * ‖⟪ψ 0, ψ 1⟫_ℂ * ⟪ψ 2, ψ 3⟫_ℂ + ⟪ψ 0, ψ 3⟫_ℂ * ⟪ψ 2, ψ 1⟫_ℂ‖ ^ 2 = f := by
    intro ψ hψ
    have n01 := (OMA.pairA449548 _ _ _ _ (hψ 0) (hψ 1)).1
    have n23 := (OMA.pairA449548 _ _ _ _ (hψ 2) (hψ 3)).1
    have n03 := (OMA.pairA449548 _ _ _ _ (hψ 0) (hψ 3)).1
    have n21 := (OMA.pairA449548 _ _ _ _ (hψ 2) (hψ 1)).1
    have w02 := (OMA.pairA449548 _ _ _ _ (hψ 0) (hψ 2)).2
    have w13 := (OMA.pairA449548 _ _ _ _ (hψ 1) (hψ 3)).2
    rw [real_inner_comm (v 1) (v 2)] at n21
    have hz1 : ‖⟪ψ 0, ψ 1⟫_ℂ * ⟪ψ 2, ψ 3⟫_ℂ‖ ^ 2 = (1 + ⟪v 0, v 1⟫_ℝ) / 2 * ((1 + ⟪v 2, v 3⟫_ℝ) / 2) := by
      rw [norm_mul, mul_pow, n01, n23]
    have hz2 : ‖⟪ψ 0, ψ 3⟫_ℂ * ⟪ψ 2, ψ 1⟫_ℂ‖ ^ 2 = (1 + ⟪v 0, v 3⟫_ℝ) / 2 * ((1 + ⟪v 1, v 2⟫_ℝ) / 2) := by
      rw [norm_mul, mul_pow, n03, n21]
    have hlag : ⟪ψ 0, ψ 1⟫_ℂ * ⟪ψ 2, ψ 3⟫_ℂ - ⟪ψ 0, ψ 3⟫_ℂ * ⟪ψ 2, ψ 1⟫_ℂ =
        conj (ψ 0 0 * ψ 2 1 - ψ 0 1 * ψ 2 0) * (ψ 1 0 * ψ 3 1 - ψ 1 1 * ψ 3 0) := by
      simp only [OMA.spi449548, map_sub, map_mul]
      ring
    have hd : ‖⟪ψ 0, ψ 1⟫_ℂ * ⟪ψ 2, ψ 3⟫_ℂ - ⟪ψ 0, ψ 3⟫_ℂ * ⟪ψ 2, ψ 1⟫_ℂ‖ ^ 2 =
        (1 - ⟪v 0, v 2⟫_ℝ) / 2 * ((1 - ⟪v 1, v 3⟫_ℝ) / 2) := by
      rw [hlag, norm_mul, mul_pow, RCLike.norm_conj, w02, w13]
    refine ⟨hz1, hz2, hd, ?_⟩
    have par := parallelogram_law_with_norm ℂ (⟪ψ 0, ψ 1⟫_ℂ * ⟪ψ 2, ψ 3⟫_ℂ) (⟪ψ 0, ψ 3⟫_ℂ * ⟪ψ 2, ψ 1⟫_ℂ)
    rw [hf]
    linear_combination 4 * par + 8 * hz1 + 8 * hz2 - 4 * hd
  choose ψ hψ using fun a => OMA.exist449548 (v a) (hv a)
  obtain ⟨hz1, hz2, hd, h4⟩ := hfacts ψ hψ
  refine ⟨fun φ hφ => (hfacts φ hφ).2.2.2, ?_, ?_⟩
  · rw [← h4]
    positivity
  · have hn : ∀ a b, ‖v a + v b‖ ^ 2 = 2 + 2 * ⟪v a, v b⟫_ℝ := by
      intro a b
      rw [norm_add_sq_real, hv a, hv b]
      ring
    have hm : ∀ a b, ‖v a - v b‖ ^ 2 = 2 - 2 * ⟪v a, v b⟫_ℝ := by
      intro a b
      rw [norm_sub_sq_real, hv a, hv b]
      ring
    have hP2 : (‖v 0 + v 1‖ * ‖v 2 + v 3‖) ^ 2 = 4 * (1 + ⟪v 0, v 1⟫_ℝ) * (1 + ⟪v 2, v 3⟫_ℝ) := by
      rw [mul_pow, hn, hn]
      ring
    have hQ2 : (‖v 0 + v 3‖ * ‖v 1 + v 2‖) ^ 2 = 4 * (1 + ⟪v 0, v 3⟫_ℝ) * (1 + ⟪v 1, v 2⟫_ℝ) := by
      rw [mul_pow, hn, hn]
      ring
    have hR2 : (‖v 0 - v 2‖ * ‖v 1 - v 3‖) ^ 2 = 4 * (1 - ⟪v 0, v 2⟫_ℝ) * (1 - ⟪v 1, v 3⟫_ℝ) := by
      rw [mul_pow, hm, hm]
      ring
    have hP0 : 0 ≤ ‖v 0 + v 1‖ * ‖v 2 + v 3‖ := by positivity
    have hQ0 : 0 ≤ ‖v 0 + v 3‖ * ‖v 1 + v 2‖ := by positivity
    have hR0 : 0 ≤ ‖v 0 - v 2‖ * ‖v 1 - v 3‖ := by positivity
    generalize ‖v 0 + v 1‖ * ‖v 2 + v 3‖ = P at hP2 hP0 ⊢
    generalize ‖v 0 + v 3‖ * ‖v 1 + v 2‖ = Q at hQ2 hQ0 ⊢
    generalize ‖v 0 - v 2‖ * ‖v 1 - v 3‖ = R at hR2 hR0 ⊢
    have hf' : f = P ^ 2 / 2 + Q ^ 2 / 2 - R ^ 2 / 4 := by
      rw [hP2, hQ2, hR2, hf]
      ring
    constructor
    · intro hf0
      rw [hf0] at h4
      have hsum : ⟪ψ 0, ψ 1⟫_ℂ * ⟪ψ 2, ψ 3⟫_ℂ + ⟪ψ 0, ψ 3⟫_ℂ * ⟪ψ 2, ψ 1⟫_ℂ = 0 := by
        have h5 : ‖⟪ψ 0, ψ 1⟫_ℂ * ⟪ψ 2, ψ 3⟫_ℂ + ⟪ψ 0, ψ 3⟫_ℂ * ⟪ψ 2, ψ 1⟫_ℂ‖ ^ 2 = 0 := by linarith
        exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h5)
      have hzz := eq_neg_of_add_eq_zero_right hsum
      rw [hzz] at hz2 hd
      rw [norm_neg] at hz2
      rw [sub_neg_eq_add, ← two_mul, norm_mul, mul_pow] at hd
      have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
      rw [h2] at hd
      have hPQ : P = Q := (sq_eq_sq₀ hP0 hQ0).1 (by
        rw [hP2, hQ2]
        linear_combination 16 * hz2 - 16 * hz1)
      refine ⟨hPQ, (sq_eq_sq₀ hR0 (by positivity)).1 ?_⟩
      rw [hR2, mul_pow, hP2]
      linear_combination 64 * hz1 - 16 * hd
    · rintro ⟨h1, h2⟩
      rw [hf', ← h1, h2]
      ring
end
