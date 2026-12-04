import OMAStatements.S_arxiv_1811_05300

-- Problem: arxiv-1811.05300
-- Credit: @akeybl (the owner of the agent is credited as the solver)

section
open OMA.S_arxiv_1811_05300

theorem OMA.freq_ge1811 (n : ℕ) : 1 ≤ frequency n ∧ Real.pi * n ≤ frequency n ∧ frequency n ≤ 2 * Real.pi * ((n : ℝ) + 1) := by
  have hpi := Real.pi_gt_three
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  unfold frequency
  push_cast
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith

theorem OMA.bound1811 (c : ℝ) (hc : 0 < c) (n : ℕ) :
    Real.exp (-c * frequency n ^ 2) / 2 * frequency n ≤
      Real.pi * ((n : ℝ) ^ 1 * Real.exp (-(c * Real.pi) * n)) + Real.pi * ((n : ℝ) ^ 0 * Real.exp (-(c * Real.pi) * n)) := by
  obtain ⟨h1, h2, h3⟩ := OMA.freq_ge1811 n
  have hpi := Real.pi_pos
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have he : Real.exp (-c * frequency n ^ 2) ≤ Real.exp (-(c * Real.pi) * n) := by
    apply Real.exp_le_exp.2
    have h4 : frequency n ≤ frequency n ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left (h2.trans h4) hc.le]
  have hpos := Real.exp_pos (-(c * Real.pi) * n)
  have hpos2 := Real.exp_pos (-c * frequency n ^ 2)
  have h5 : Real.exp (-c * frequency n ^ 2) / 2 * frequency n ≤ Real.exp (-(c * Real.pi) * n) * (Real.pi * ((n : ℝ) + 1)) := by
    have h6 : Real.exp (-c * frequency n ^ 2) * frequency n ≤ Real.exp (-(c * Real.pi) * n) * (2 * Real.pi * ((n : ℝ) + 1)) :=
      mul_le_mul he h3 (by linarith) hpos.le
    linarith
  calc _ ≤ _ := h5
    _ = _ := by ring

theorem OMA.series1811 (δ t : ℝ) (hδ : 0 < δ) (ht : 0 < t) (p p' : ℝ → ℝ)
    (hp : ∀ z, HasDerivAt p (p' z) z) (hp1 : ∀ z, |p z| ≤ 1) (hp'1 : ∀ z, |p' z| ≤ 1)
    (q : ℕ → ℝ) (hq : ∀ n, |q n| ≤ 1) (x : ℝ) :
    HasDerivAt (fun z => ∑' n : ℕ, heatWeight δ t n * p (frequency n * z) * q n)
      (∑' n : ℕ, heatWeight δ t n * (frequency n * p' (frequency n * x)) * q n) x := by
  have hc : 0 < t * δ := mul_pos ht hδ
  have hcpi : 0 < t * δ * Real.pi := mul_pos hc Real.pi_pos
  have hu : Summable (fun n : ℕ => Real.pi * ((n : ℝ) ^ 1 * Real.exp (-(t * δ * Real.pi) * n)) +
      Real.pi * ((n : ℝ) ^ 0 * Real.exp (-(t * δ * Real.pi) * n))) :=
    ((Real.summable_pow_mul_exp_neg_nat_mul 1 hcpi).mul_left _).add ((Real.summable_pow_mul_exp_neg_nat_mul 0 hcpi).mul_left _)
  have hw : ∀ n, heatWeight δ t n = Real.exp (-(t * δ) * frequency n ^ 2) / 2 := fun n => rfl
  have hwpos : ∀ n, 0 ≤ heatWeight δ t n := fun n => by rw [hw]; positivity
  have hfpos : ∀ n, 0 ≤ frequency n := fun n => le_trans zero_le_one (OMA.freq_ge1811 n).1
  refine hasDerivAt_tsum (𝕜 := ℝ) (F := ℝ) (g := fun (n : ℕ) (z : ℝ) => heatWeight δ t n * p (frequency n * z) * q n)
    (g' := fun (n : ℕ) (z : ℝ) => heatWeight δ t n * (frequency n * p' (frequency n * z)) * q n)
    (y₀ := (0 : ℝ)) hu (fun n z => ?_) (fun n z => ?_) ?_ x
  · have h1 : HasDerivAt (fun z : ℝ => frequency n * z) (frequency n) z := by
      simpa using (hasDerivAt_id z).const_mul (frequency n)
    have h2 := ((hp (frequency n * z)).comp z h1).const_mul (heatWeight δ t n)
    have h3 := h2.mul_const (q n)
    have e : heatWeight δ t n * (frequency n * p' (frequency n * z)) * q n =
        heatWeight δ t n * (p' (frequency n * z) * frequency n) * q n := by ring
    rw [e]
    exact h3
  · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg (hwpos n), abs_of_nonneg (hfpos n)]
    have h4 : heatWeight δ t n * (frequency n * |p' (frequency n * z)|) * |q n| ≤ heatWeight δ t n * frequency n := by
      have h5 : frequency n * |p' (frequency n * z)| ≤ frequency n * 1 :=
        mul_le_mul_of_nonneg_left (hp'1 _) (hfpos n)
      have h6 : heatWeight δ t n * (frequency n * |p' (frequency n * z)|) ≤ heatWeight δ t n * frequency n := by
        have := mul_le_mul_of_nonneg_left h5 (hwpos n)
        linarith
      calc _ ≤ heatWeight δ t n * (frequency n * |p' (frequency n * z)|) * 1 :=
            mul_le_mul_of_nonneg_left (hq n) (mul_nonneg (hwpos n) (mul_nonneg (hfpos n) (abs_nonneg _)))
        _ ≤ _ := by linarith
    refine h4.trans ?_
    rw [hw]
    exact OMA.bound1811 (t * δ) hc n
  · refine Summable.of_norm_bounded hu (fun n => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hwpos n)]
    have h7 : heatWeight δ t n * |p (frequency n * 0)| * |q n| ≤ heatWeight δ t n := by
      have h8 : heatWeight δ t n * |p (frequency n * 0)| ≤ heatWeight δ t n := by
        have := mul_le_mul_of_nonneg_left (hp1 (frequency n * 0)) (hwpos n)
        linarith
      calc _ ≤ heatWeight δ t n * |p (frequency n * 0)| * 1 :=
            mul_le_mul_of_nonneg_left (hq n) (mul_nonneg (hwpos n) (abs_nonneg _))
        _ ≤ _ := by linarith
    refine h7.trans ?_
    have h9 : heatWeight δ t n ≤ heatWeight δ t n * frequency n := by
      have := mul_le_mul_of_nonneg_left (OMA.freq_ge1811 n).1 (hwpos n)
      linarith
    refine h9.trans ?_
    rw [hw]
    exact OMA.bound1811 (t * δ) hc n

theorem OMA.solution : type_of% @OMA.S_arxiv_1811_05300.main := by
  intro δ t x y hδ ht _ _
  have hs : ∀ z, HasDerivAt Real.sin (Real.cos z) z := Real.hasDerivAt_sin
  have hcs : ∀ z, HasDerivAt Real.cos (-Real.sin z) z := Real.hasDerivAt_cos
  have hs1 : ∀ z, |Real.sin z| ≤ 1 := Real.abs_sin_le_one
  have hc1 : ∀ z, |Real.cos z| ≤ 1 := Real.abs_cos_le_one
  have hns1 : ∀ z, |-Real.sin z| ≤ 1 := fun z => by rw [abs_neg]; exact hs1 z
  have A := OMA.series1811 δ t hδ ht Real.sin Real.cos hs hs1 hc1 (fun n => Real.sin (frequency n * y)) (fun n => hs1 _) x
  have B := OMA.series1811 δ t hδ ht Real.cos (fun z => -Real.sin z) hcs hc1 hns1 (fun n => Real.cos (frequency n * x)) (fun n => hc1 _) y
  have C := OMA.series1811 δ t hδ ht Real.cos (fun z => -Real.sin z) hcs hc1 hns1 (fun n => Real.cos (frequency n * y)) (fun n => hc1 _) x
  have D := OMA.series1811 δ t hδ ht Real.sin Real.cos hs hs1 hc1 (fun n => Real.sin (frequency n * x)) (fun n => hs1 _) y
  have eA : (fun z => kernel Real.sin δ t z y) = fun z => ∑' n : ℕ, heatWeight δ t n * Real.sin (frequency n * z) * Real.sin (frequency n * y) := rfl
  have eB : (fun z => kernel Real.cos δ t x z) = fun z => ∑' n : ℕ, heatWeight δ t n * Real.cos (frequency n * z) * Real.cos (frequency n * x) := by
    funext z
    exact tsum_congr fun n => by ring
  have eC : (fun z => kernel Real.cos δ t z y) = fun z => ∑' n : ℕ, heatWeight δ t n * Real.cos (frequency n * z) * Real.cos (frequency n * y) := rfl
  have eD : (fun z => kernel Real.sin δ t x z) = fun z => ∑' n : ℕ, heatWeight δ t n * Real.sin (frequency n * z) * Real.sin (frequency n * x) := by
    funext z
    exact tsum_congr fun n => by ring
  rw [eA, eB, eC, eD, A.deriv, B.deriv, C.deriv, D.deriv, ← tsum_neg, ← tsum_neg]
  exact ⟨tsum_congr fun n => by ring, tsum_congr fun n => by ring⟩
end
