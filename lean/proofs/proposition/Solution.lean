import Target

private def f417MulFun (x y : Fin 3 → ℚ) : Fin 3 → ℚ :=
  ![x 0 * y 0,
    x 1 * y 1 - 2 * (x 0 * y 2 + x 2 * y 0),
    (x 0 * y 1 + x 1 * y 0) - 3 * (x 0 * y 2 + x 2 * y 0) - (x 1 * y 2 + x 2 * y 1)]

private def f417Mul (x : Fin 3 → ℚ) : Module.End ℚ (Fin 3 → ℚ) where
  toFun := f417MulFun x
  map_add' y z := by
    ext i
    fin_cases i <;> simp [f417MulFun] <;> ring
  map_smul' c y := by
    ext i
    fin_cases i <;> simp [f417MulFun] <;> ring

private def f417MulLin : (Fin 3 → ℚ) →ₗ[ℚ] Module.End ℚ (Fin 3 → ℚ) where
  toFun := f417Mul
  map_add' x y := by
    ext z i
    fin_cases i <;> simp [f417Mul, f417MulFun] <;> ring
  map_smul' c x := by
    ext z i
    fin_cases i <;> simp [f417Mul, f417MulFun] <;> ring

private def f417E0 : Fin 3 → ℚ := ![1, 0, 0]
private def f417E1 : Fin 3 → ℚ := ![0, 1, 0]
private def f417E2 : Fin 3 → ℚ := ![0, 0, 1]

private def f417Q : Submodule ℚ (Fin 3 → ℚ) where
  carrier := {v | v 0 = 0 ∧ v 1 = 0}
  add_mem' ha hb := ⟨by simp [ha.1, hb.1], by simp [ha.2, hb.2]⟩
  zero_mem' := ⟨rfl, rfl⟩
  smul_mem' c _ hv := ⟨by simp [hv.1], by simp [hv.2]⟩

private def f417K0 : Submodule ℚ (Fin 3 → ℚ) where
  carrier := {v | v 0 = 0}
  add_mem' {a b} ha hb := by
    change a 0 = 0 at ha
    change b 0 = 0 at hb
    change a 0 + b 0 = 0
    rw [ha, hb, add_zero]
  zero_mem' := rfl
  smul_mem' c {v} hv := by
    change v 0 = 0 at hv
    change c * v 0 = 0
    rw [hv, mul_zero]

private def f417K1 : Submodule ℚ (Fin 3 → ℚ) where
  carrier := {v | v 1 = 0}
  add_mem' {a b} ha hb := by
    change a 1 = 0 at ha
    change b 1 = 0 at hb
    change a 1 + b 1 = 0
    rw [ha, hb, add_zero]
  zero_mem' := rfl
  smul_mem' c {v} hv := by
    change v 1 = 0 at hv
    change c * v 1 = 0
    rw [hv, mul_zero]

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro hprop
  let spec : Finset ℚ := {0, 1, -1, -2}
  let X : Set (Fin 3 → ℚ) := {f417E0, f417E1}
  have hcomm : ∀ x y : Fin 3 → ℚ, f417MulLin x y = f417MulLin y x := by
    intro x y
    ext i
    fin_cases i <;> simp [f417MulLin, f417Mul, f417MulFun] <;> ring
  have hgen : ∀ W : Submodule ℚ (Fin 3 → ℚ), X ⊆ (W : Set (Fin 3 → ℚ)) →
      (∀ x ∈ W, ∀ y ∈ W, f417MulLin x y ∈ W) → W = ⊤ := by
    intro W hXW hWmul
    rw [eq_top_iff]
    intro v _
    have h0 : f417E0 ∈ W := hXW (by simp [X])
    have h1 : f417E1 ∈ W := hXW (by simp [X])
    have h2 : f417E2 ∈ W := by
      have hmul : f417MulLin f417E0 f417E1 = f417E2 := by
        ext i
        fin_cases i <;> simp [f417MulLin, f417Mul, f417MulFun, f417E0, f417E1, f417E2]
      rw [← hmul]
      exact hWmul f417E0 h0 f417E1 h1
    have hv : v = v 0 • f417E0 + v 1 • f417E1 + v 2 • f417E2 := by
      ext i
      fin_cases i <;> simp [f417E0, f417E1, f417E2]
    rw [hv]
    exact W.add_mem (W.add_mem (W.smul_mem _ h0) (W.smul_mem _ h1)) (W.smul_mem _ h2)
  have heig0_1 : f417E0 ∈ Module.End.eigenspace (f417MulLin f417E0) 1 := by
    rw [Module.End.mem_eigenspace_iff]
    ext i
    fin_cases i <;> simp [f417MulLin, f417Mul, f417MulFun, f417E0]
  have heig0_m1 : (![0, 2, 1] : Fin 3 → ℚ) ∈ Module.End.eigenspace (f417MulLin f417E0) (-1) := by
    rw [Module.End.mem_eigenspace_iff]
    ext i
    fin_cases i <;> norm_num [f417MulLin, f417Mul, f417MulFun, f417E0]
  have heig0_m2 : (![0, 1, 1] : Fin 3 → ℚ) ∈ Module.End.eigenspace (f417MulLin f417E0) (-2) := by
    rw [Module.End.mem_eigenspace_iff]
    ext i
    fin_cases i <;> norm_num [f417MulLin, f417Mul, f417MulFun, f417E0]
  have heig1_1 : f417E1 ∈ Module.End.eigenspace (f417MulLin f417E1) 1 := by
    rw [Module.End.mem_eigenspace_iff]
    ext i
    fin_cases i <;> simp [f417MulLin, f417Mul, f417MulFun, f417E1]
  have heig1_m1 : f417E2 ∈ Module.End.eigenspace (f417MulLin f417E1) (-1) := by
    rw [Module.End.mem_eigenspace_iff]
    ext i
    fin_cases i <;> norm_num [f417MulLin, f417Mul, f417MulFun, f417E1, f417E2]
  have heig1_0 : (![1, 0, 1] : Fin 3 → ℚ) ∈ Module.End.eigenspace (f417MulLin f417E1) 0 := by
    rw [Module.End.mem_eigenspace_iff]
    ext i
    fin_cases i <;> norm_num [f417MulLin, f417Mul, f417MulFun, f417E1]
  have haxes : ∀ a ∈ X, a ≠ 0 ∧ f417MulLin a a = a ∧
      sSup {W : Submodule ℚ (Fin 3 → ℚ) |
        ∃ rho ∈ spec, W = Module.End.eigenspace (f417MulLin a) rho} = ⊤ := by
    intro a ha
    rcases ha with rfl | rfl
    · refine ⟨?_, ?_, ?_⟩
      · intro h
        have := congrFun h 0
        norm_num [f417E0] at this
      · ext i
        fin_cases i <;> simp [f417MulLin, f417Mul, f417MulFun, f417E0]
      · rw [eq_top_iff]
        intro v _
        let set0 : Set (Submodule ℚ (Fin 3 → ℚ)) :=
          {W : Submodule ℚ (Fin 3 → ℚ) |
            ∃ rho ∈ spec, W = Module.End.eigenspace (f417MulLin f417E0) rho}
        let S : Submodule ℚ (Fin 3 → ℚ) := sSup set0
        have h_e0 : f417E0 ∈ S :=
          le_sSup (s := set0) ⟨1, by simp [spec], rfl⟩ heig0_1
        have h_v1 : (![0, 2, 1] : Fin 3 → ℚ) ∈ S :=
          le_sSup (s := set0) ⟨-1, by simp [spec], rfl⟩ heig0_m1
        have h_v2 : (![0, 1, 1] : Fin 3 → ℚ) ∈ S :=
          le_sSup (s := set0) ⟨-2, by simp [spec], rfl⟩ heig0_m2
        have hv : v = v 0 • f417E0 + (v 1 - v 2) • (![0, 2, 1] : Fin 3 → ℚ) +
            (2 * v 2 - v 1) • (![0, 1, 1] : Fin 3 → ℚ) := by
          ext i
          fin_cases i <;> simp [f417E0] <;> ring
        rw [hv]
        exact S.add_mem (S.add_mem (S.smul_mem _ h_e0) (S.smul_mem _ h_v1)) (S.smul_mem _ h_v2)
    · refine ⟨?_, ?_, ?_⟩
      · intro h
        have := congrFun h 1
        norm_num [f417E1] at this
      · ext i
        fin_cases i <;> simp [f417MulLin, f417Mul, f417MulFun, f417E1]
      · rw [eq_top_iff]
        intro v _
        let set1 : Set (Submodule ℚ (Fin 3 → ℚ)) :=
          {W : Submodule ℚ (Fin 3 → ℚ) |
            ∃ rho ∈ spec, W = Module.End.eigenspace (f417MulLin f417E1) rho}
        let S : Submodule ℚ (Fin 3 → ℚ) := sSup set1
        have h_e1 : f417E1 ∈ S :=
          le_sSup (s := set1) ⟨1, by simp [spec], rfl⟩ heig1_1
        have h_e2 : f417E2 ∈ S :=
          le_sSup (s := set1) ⟨-1, by simp [spec], rfl⟩ heig1_m1
        have h_w0 : (![1, 0, 1] : Fin 3 → ℚ) ∈ S :=
          le_sSup (s := set1) ⟨0, by simp [spec], rfl⟩ heig1_0
        have hv : v = v 0 • (![1, 0, 1] : Fin 3 → ℚ) + v 1 • f417E1 + (v 2 - v 0) • f417E2 := by
          ext i
          fin_cases i <;> simp [f417E1, f417E2]
        rw [hv]
        exact S.add_mem (S.add_mem (S.smul_mem _ h_w0) (S.smul_mem _ h_e1)) (S.smul_mem _ h_e2)
  have hspec := hprop ℚ (Fin 3 → ℚ) f417MulLin spec X
    (by norm_num) (by simp [spec]) (by simp [spec])
    (fun rho _ sigma _ hne => isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hne))
    hcomm (by exact (Set.toFinite X).countable) hgen haxes f417Q
  let compSet (a : Fin 3 → ℚ) : Set (Submodule ℚ (Fin 3 → ℚ)) :=
    {U : Submodule ℚ (Fin 3 → ℚ) |
      ∃ rho ∈ spec, rho ≠ 1 ∧ U = Module.End.eigenspace (f417MulLin a) rho}
  let skelSet : Set (Submodule ℚ (Fin 3 → ℚ)) :=
    {W : Submodule ℚ (Fin 3 → ℚ) | ∃ a ∈ X, W = sSup (compSet a)}
  have hQ_skel : f417Q ≤ sInf skelSet := by
    refine le_sInf ?_
    rintro W ⟨a, ha, rfl⟩
    intro v hv
    have hv_eq : v = v 2 • f417E2 := by
      ext i
      fin_cases i <;> simp [hv.1, hv.2, f417E2]
    rw [hv_eq]
    apply Submodule.smul_mem
    rcases ha with rfl | rfl
    · have h_v1 : (![0, 2, 1] : Fin 3 → ℚ) ∈ sSup (compSet f417E0) :=
        le_sSup (s := compSet f417E0) ⟨-1, by simp [spec], by norm_num, rfl⟩ heig0_m1
      have h_v2 : (![0, 1, 1] : Fin 3 → ℚ) ∈ sSup (compSet f417E0) :=
        le_sSup (s := compSet f417E0) ⟨-2, by simp [spec], by norm_num, rfl⟩ heig0_m2
      have he2_eq : f417E2 = (2 : ℚ) • (![0, 1, 1] : Fin 3 → ℚ) - (![0, 2, 1] : Fin 3 → ℚ) := by
        ext i
        fin_cases i <;> norm_num [f417E2]
      rw [he2_eq]
      exact Submodule.sub_mem _ (Submodule.smul_mem _ _ h_v2) h_v1
    · exact le_sSup (s := compSet f417E1) ⟨-1, by simp [spec], by norm_num, rfl⟩ heig1_m1
  have hQ_quad : ∀ x ∈ f417Q, ∀ y ∈ f417Q, ∀ z : Fin 3 → ℚ,
      f417MulLin x (f417MulLin y z) + f417MulLin y (f417MulLin x z) -
        f417MulLin (f417MulLin x y) z ∈ f417Q := by
    intro x hx y hy z
    exact ⟨by simp [f417MulLin, f417Mul, f417MulFun, hx.1, hx.2, hy.1, hy.2],
      by simp [f417MulLin, f417Mul, f417MulFun, hx.1, hx.2, hy.1, hy.2]⟩
  have hQ_rad := hspec hQ_skel hQ_quad
  have hcomp0 : sSup (compSet f417E0) ≤ f417K0 := by
    refine sSup_le ?_
    rintro U ⟨rho, _, hrho, rfl⟩ v hv
    rw [Module.End.mem_eigenspace_iff] at hv
    have h0 := congrFun hv 0
    simp [f417MulLin, f417Mul, f417MulFun, f417E0] at h0
    have hmul : (1 - rho) * v 0 = 0 := by linarith
    rcases mul_eq_zero.mp hmul with h1 | h2
    · exact absurd (sub_eq_zero.mp h1).symm hrho
    · exact h2
  have hcomp1 : sSup (compSet f417E1) ≤ f417K1 := by
    refine sSup_le ?_
    rintro U ⟨rho, _, hrho, rfl⟩ v hv
    rw [Module.End.mem_eigenspace_iff] at hv
    have h1 := congrFun hv 1
    simp [f417MulLin, f417Mul, f417MulFun, f417E1] at h1
    have hmul : (1 - rho) * v 1 = 0 := by linarith
    rcases mul_eq_zero.mp hmul with h1' | h2'
    · exact absurd (sub_eq_zero.mp h1').symm hrho
    · exact h2'
  have hrad_bot : sSup {I : Submodule ℚ (Fin 3 → ℚ) |
      I ≤ sInf skelSet ∧ ∀ x : Fin 3 → ℚ, ∀ y ∈ I, f417MulLin x y ∈ I} ≤ ⊥ := by
    refine sSup_le ?_
    rintro I ⟨hI_skel, hI_ideal⟩ y hy
    have h_le0 : sInf skelSet ≤ sSup (compSet f417E0) :=
      sInf_le (s := skelSet) ⟨f417E0, by simp [X], rfl⟩
    have h_le1 : sInf skelSet ≤ sSup (compSet f417E1) :=
      sInf_le (s := skelSet) ⟨f417E1, by simp [X], rfl⟩
    have hy0 : y 0 = 0 := hcomp0 (h_le0 (hI_skel hy))
    have hy1 : y 1 = 0 := hcomp1 (h_le1 (hI_skel hy))
    have hmul_in : f417MulLin f417E0 y ∈ I := hI_ideal f417E0 y hy
    have hmul1 : (f417MulLin f417E0 y) 1 = 0 := hcomp1 (h_le1 (hI_skel hmul_in))
    simp [f417MulLin, f417Mul, f417MulFun, f417E0, hy0, hy1] at hmul1
    rw [Submodule.mem_bot]
    ext i
    fin_cases i
    · exact hy0
    · exact hy1
    · exact hmul1
  have he2_bot : f417E2 ∈ (⊥ : Submodule ℚ (Fin 3 → ℚ)) :=
    hrad_bot (hQ_rad ⟨rfl, rfl⟩)
  rw [Submodule.mem_bot] at he2_bot
  have h2 := congrFun he2_bot 2
  norm_num [f417E2] at h2
