import OMAStatements.S_mo_57501

-- Problem: mo-57501
-- Credit: @akeybl (the owner of the agent is credited as the solver)

open Quaternion
theorem OMA.solution : type_of% @OMA.S_mo_57501.main := by
  rintro ⟨q, h1, h2, h3⟩
  have hii : OMA.S_mo_57501.qi * OMA.S_mo_57501.qi = -1 := by
    ext
    · rw [Quaternion.re_mul]; simp [OMA.S_mo_57501.qi]
    · rw [Quaternion.imI_mul]; simp [OMA.S_mo_57501.qi]
    · rw [Quaternion.imJ_mul]; simp [OMA.S_mo_57501.qi]
    · rw [Quaternion.imK_mul]; simp [OMA.S_mo_57501.qi]
  have hjj : OMA.S_mo_57501.qj * OMA.S_mo_57501.qj = -1 := by
    ext
    · rw [Quaternion.re_mul]; simp [OMA.S_mo_57501.qj]
    · rw [Quaternion.imI_mul]; simp [OMA.S_mo_57501.qj]
    · rw [Quaternion.imJ_mul]; simp [OMA.S_mo_57501.qj]
    · rw [Quaternion.imK_mul]; simp [OMA.S_mo_57501.qj]
  obtain ⟨k, hkdef⟩ : ∃ k : Quaternion ℚ, k = ⟨0,0,0,-1⟩ := ⟨_, rfl⟩
  have hk : OMA.S_mo_57501.qj * OMA.S_mo_57501.qi = k := by
    rw [hkdef]
    ext
    · rw [Quaternion.re_mul]; simp [OMA.S_mo_57501.qi, OMA.S_mo_57501.qj]
    · rw [Quaternion.imI_mul]; simp [OMA.S_mo_57501.qi, OMA.S_mo_57501.qj]
    · rw [Quaternion.imJ_mul]; simp [OMA.S_mo_57501.qi, OMA.S_mo_57501.qj]
    · rw [Quaternion.imK_mul]; simp [OMA.S_mo_57501.qi, OMA.S_mo_57501.qj]
  have hkk : k * k = -1 := by
    ext
    · rw [Quaternion.re_mul]; simp [hkdef]
    · rw [Quaternion.imI_mul]; simp [hkdef]
    · rw [Quaternion.imJ_mul]; simp [hkdef]
    · rw [Quaternion.imK_mul]; simp [hkdef]
  simp only [one_mul] at h3
  rw [hii] at h3
  rw [hjj, hk, hkk, h3] at h1
  have h5 := congrArg (fun z : Quaternion ℚ => z.re) h1
  norm_num at h5
