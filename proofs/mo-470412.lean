import OMAStatements.S_mo_470412
import Mathlib

namespace OMA.Aux_mo_470412

open Complex

lemma disc_law (g : Matrix.SpecialLinearGroup (Fin 2) ℤ) (z : ℂ) (hz : 0 < z.im) :
    ModularForm.eta ((((g 0 0 : ℤ) : ℂ) * z + ((g 0 1 : ℤ) : ℂ)) /
        (((g 1 0 : ℤ) : ℂ) * z + ((g 1 1 : ℤ) : ℂ))) ^ 24 =
      (((g 1 0 : ℤ) : ℂ) * z + ((g 1 1 : ℤ) : ℂ)) ^ (12 : ℤ) * ModularForm.eta z ^ 24 := by
  set τ : UpperHalfPlane := ⟨z, hz⟩ with hτ
  have h1 := SlashInvariantForm.slash_action_eqn' (CuspForm.discriminant)
    (γ := Matrix.SpecialLinearGroup.mapGL ℝ g) (Γ := MonoidHom.range (Matrix.SpecialLinearGroup.mapGL ℝ : Matrix.SpecialLinearGroup (Fin 2) ℤ →* GL (Fin 2) ℝ)) ⟨g, rfl⟩ τ
  rw [CuspForm.coe_discriminant] at h1
  have h2 := UpperHalfPlane.coe_specialLinearGroup_apply g τ
  simp only [ModularForm.discriminant] at h1
  have h3 : ((g • τ : UpperHalfPlane) : ℂ) = (((g 0 0 : ℤ) : ℂ) * z + ((g 0 1 : ℤ) : ℂ)) /
        (((g 1 0 : ℤ) : ℂ) * z + ((g 1 1 : ℤ) : ℂ)) := by
    rw [h2]; simp [hτ]
  rw [← h3]
  have h4 : (Matrix.SpecialLinearGroup.mapGL ℝ g) • τ = g • τ := rfl
  rw [h4] at h1
  rw [h1]
  simp [hτ]


lemma root_dvd (n : ℕ) (hn : 0 < n) (k : ℤ)
    (h : Complex.exp (((2 * Real.pi / n : ℝ) : ℂ) * Complex.I) ^ k = 1) : (n : ℤ) ∣ k := by
  rw [← Complex.exp_int_mul, Complex.exp_eq_one_iff] at h
  obtain ⟨m, hm⟩ := h
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  push_cast at hm
  have : (k : ℂ) = m * n := by
    field_simp at hm
    linear_combination hm
  exact ⟨m, by exact_mod_cast (by rw [this]; ring : (k : ℂ) = n * m)⟩

lemma I_eq : Complex.I = Complex.exp (((2 * Real.pi / (4 : ℕ) : ℝ) : ℂ) * Complex.I) := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have : (2 * Real.pi / ((4 : ℕ) : ℝ)) = Real.pi / 2 := by push_cast; ring
  rw [this, Real.cos_pi_div_two, Real.sin_pi_div_two]
  simp

lemma zeta_eq : (⟨1/2, Real.sqrt 3 / 2⟩ : ℂ) =
    Complex.exp (((2 * Real.pi / (6 : ℕ) : ℝ) : ℂ) * Complex.I) := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have : (2 * Real.pi / ((6 : ℕ) : ℝ)) = Real.pi / 3 := by push_cast; ring
  rw [this, Real.cos_pi_div_three, Real.sin_pi_div_three]
  apply Complex.ext <;> simp

lemma dvd_of_elliptic (k : ℤ) (h1 : Complex.I ^ k = 1)
    (h2 : (⟨1/2, Real.sqrt 3 / 2⟩ : ℂ) ^ k = 1) : 12 ∣ k := by
  rw [I_eq] at h1
  rw [zeta_eq] at h2
  have a := root_dvd 4 (by norm_num) k h1
  have b := root_dvd 6 (by norm_num) k h2
  push_cast at a b
  omega

lemma elliptic_I (k : ℤ) (a : ℂ → ℂ) (ha : ∀ z : ℂ, 0 < z.im → a z ≠ 0)
    (hg : ∀ g : Matrix.SpecialLinearGroup (Fin 2) ℤ, ∀ z : ℂ, 0 < z.im →
          a ((((g 0 0 : ℤ) : ℂ) * z + ((g 0 1 : ℤ) : ℂ)) /
              (((g 1 0 : ℤ) : ℂ) * z + ((g 1 1 : ℤ) : ℂ))) =
            (((g 1 0 : ℤ) : ℂ) * z + ((g 1 1 : ℤ) : ℂ)) ^ k * a z) :
    Complex.I ^ k = 1 := by
  have := hg ⟨!![0, -1; 1, 0], by simp [Matrix.det_fin_two]⟩ Complex.I (by simp)
  simp at this
  have hne := ha Complex.I (by simp)
  have h2 : a Complex.I * 1 = a Complex.I * Complex.I ^ k := by rw [mul_one, mul_comm]; exact this
  exact (mul_left_cancel₀ hne h2).symm

lemma elliptic_rho (k : ℤ) (a : ℂ → ℂ) (ha : ∀ z : ℂ, 0 < z.im → a z ≠ 0)
    (hg : ∀ g : Matrix.SpecialLinearGroup (Fin 2) ℤ, ∀ z : ℂ, 0 < z.im →
          a ((((g 0 0 : ℤ) : ℂ) * z + ((g 0 1 : ℤ) : ℂ)) /
              (((g 1 0 : ℤ) : ℂ) * z + ((g 1 1 : ℤ) : ℂ))) =
            (((g 1 0 : ℤ) : ℂ) * z + ((g 1 1 : ℤ) : ℂ)) ^ k * a z) :
    (⟨1/2, Real.sqrt 3 / 2⟩ : ℂ) ^ k = 1 := by
  have hs : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have him : 0 < (⟨-1/2, Real.sqrt 3 / 2⟩ : ℂ).im := by
    show 0 < Real.sqrt 3 / 2
    positivity
  have := hg ⟨!![0, -1; 1, 1], by simp [Matrix.det_fin_two]⟩ ⟨-1/2, Real.sqrt 3 / 2⟩ him
  have hden : (1 : ℂ) * (⟨-1/2, Real.sqrt 3 / 2⟩ : ℂ) + 1 = ⟨1/2, Real.sqrt 3 / 2⟩ := by
    apply Complex.ext <;> simp <;> norm_num
  have hζ : (⟨1/2, Real.sqrt 3 / 2⟩ : ℂ) ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
  have harg : ((0 : ℂ) * (⟨-1/2, Real.sqrt 3 / 2⟩ : ℂ) + -1) / (1 * (⟨-1/2, Real.sqrt 3 / 2⟩ : ℂ) + 1)
      = ⟨-1/2, Real.sqrt 3 / 2⟩ := by
    rw [hden, div_eq_iff hζ]
    apply Complex.ext <;> simp <;> nlinarith
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Matrix.head_cons, Matrix.empty_val', Int.cast_zero, Int.cast_one,
    Int.cast_neg, Matrix.SpecialLinearGroup.coe_mk] at this
  rw [harg, hden] at this
  have hne := ha _ him
  have h2 : a ⟨-1/2, Real.sqrt 3 / 2⟩ * 1 = a ⟨-1/2, Real.sqrt 3 / 2⟩ * (⟨1/2, Real.sqrt 3 / 2⟩ : ℂ) ^ k := by
    rw [mul_one, mul_comm]; exact this
  exact (mul_left_cancel₀ hne h2).symm

lemma disc_ex (m : ℤ) :
    DifferentiableOn ℂ (fun z => (ModularForm.eta z ^ 24) ^ m) {z : ℂ | 0 < z.im} ∧
    (∀ z : ℂ, 0 < z.im → (ModularForm.eta z ^ 24) ^ m ≠ 0) ∧
    ∀ g : Matrix.SpecialLinearGroup (Fin 2) ℤ, ∀ z : ℂ, 0 < z.im →
      (ModularForm.eta ((((g 0 0 : ℤ) : ℂ) * z + ((g 0 1 : ℤ) : ℂ)) /
          (((g 1 0 : ℤ) : ℂ) * z + ((g 1 1 : ℤ) : ℂ))) ^ 24) ^ m =
        (((g 1 0 : ℤ) : ℂ) * z + ((g 1 1 : ℤ) : ℂ)) ^ (12 * m) * (ModularForm.eta z ^ 24) ^ m := by
  refine ⟨?_, ?_, ?_⟩
  · intro z hz
    have hz' : z ∈ UpperHalfPlane.upperHalfPlaneSet := hz
    exact ((((ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet hz').pow 24).zpow
      (Or.inl (pow_ne_zero 24 (ModularForm.eta_ne_zero hz'))))).differentiableWithinAt
  · intro z hz
    exact zpow_ne_zero m (pow_ne_zero 24 (ModularForm.eta_ne_zero (show z ∈ UpperHalfPlane.upperHalfPlaneSet from hz)))
  · intro g z hz
    rw [disc_law g z hz, mul_zpow, zpow_mul]

end OMA.Aux_mo_470412

theorem OMA.solution : type_of% @OMA.S_mo_470412.main := by
  intro k _
  constructor
  · rintro ⟨a, _, ha, hg⟩
    exact OMA.Aux_mo_470412.dvd_of_elliptic k (OMA.Aux_mo_470412.elliptic_I k a ha hg)
      (OMA.Aux_mo_470412.elliptic_rho k a ha hg)
  · rintro ⟨m, rfl⟩
    obtain ⟨h1, h2, h3⟩ := OMA.Aux_mo_470412.disc_ex m
    exact ⟨_, h1, h2, h3⟩
