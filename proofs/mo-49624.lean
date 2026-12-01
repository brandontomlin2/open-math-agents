import OMAStatements.S_mo_49624
import Mathlib

namespace OMA.Aux_mo49624
open OMA.S_mo_49624 Matrix

lemma comb_herm {n k : ℕ} (A : Fin k → Matrix (Fin n) (Fin n) ℂ) (hA : ∀ i, (A i).IsHermitian)
    (w : Fin k → ℝ) : star (combination A w) = combination A w := by
  unfold combination
  rw [star_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [star_smul]
  have := (hA i).eq
  rw [show star (A i) = A i from this]
  simp

lemma comb_scale {n k : ℕ} (A : Fin k → Matrix (Fin n) (Fin n) ℂ) (w : Fin k → ℝ) (r : ℝ) :
    combination A (fun i => r * w i) = (r : ℂ) • combination A w := by
  unfold combination
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_smul]; push_cast; rfl

lemma part1 : ∀ (n k : ℕ) (A : Fin k → Matrix (Fin n) (Fin n) ℂ), (∀ i, (A i).IsHermitian) →
      ((∃ w : Fin k → ℝ, (∀ i, 0 < w i) ∧ combination A w ∈ Matrix.unitaryGroup (Fin n) ℂ) ↔
        ∃ (w : Fin k → ℝ) (t : ℝ), (∀ i, 0 < w i) ∧ 0 < t ∧
          combination A w * combination A w = (t : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)) := by
  intro n k A hA
  constructor
  · rintro ⟨w, hw, hU⟩
    refine ⟨w, 1, hw, one_pos, ?_⟩
    have h := Matrix.mem_unitaryGroup_iff'.mp hU
    rw [comb_herm A hA w] at h
    simpa using h
  · rintro ⟨w, t, hw, ht, h⟩
    have hs : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
    refine ⟨fun i => (Real.sqrt t)⁻¹ * w i, fun i => mul_pos (inv_pos.mpr hs) (hw i), ?_⟩
    rw [Matrix.mem_unitaryGroup_iff', comb_scale, star_smul, comb_herm A hA w, smul_mul_smul_comm, h, smul_smul]
    have : (star ((√t)⁻¹ : ℝ) : ℂ) = (((√t)⁻¹ : ℝ) : ℂ) := by simp
    have h2 : ((√t)⁻¹ : ℝ) * (√t)⁻¹ * t = 1 := by
      rw [← mul_inv, Real.mul_self_sqrt ht.le]; field_simp
    have h3 : (star (((√t)⁻¹ : ℝ) : ℂ) * (((√t)⁻¹ : ℝ) : ℂ)) * (t : ℂ) = 1 := by
      rw [Complex.star_def, Complex.conj_ofReal]; exact_mod_cast h2
    rw [h3, one_smul]

lemma energy_hom {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) (c : ℂ) (x : Fin n → ℂ) :
    energy A (c • x) = ‖c‖ ^ 2 * energy A x := by
  unfold energy
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mulVec_smul]; simp [mul_pow]

lemma energy_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) (x : Fin n → ℂ) : 0 ≤ energy A x :=
  Finset.sum_nonneg fun i _ => by positivity

lemma energy_cont {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) : Continuous (energy A) := by
  unfold energy
  fun_prop

lemma energy_pos {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) (x : Fin n → ℂ) (h : A *ᵥ x ≠ 0) :
    0 < energy A x := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp h
  unfold energy
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun i => ‖(A *ᵥ x) i‖^2)
    (fun j _ => by positivity) (Finset.mem_univ i))
  exact pow_pos (norm_pos_iff.mpr hi) 2

lemma part2 : ∀ (n p q : ℕ) (P : Matrix (Fin p) (Fin n) ℂ) (N : Matrix (Fin q) (Fin n) ℂ),
      (∀ x : Fin n → ℂ, x ≠ 0 → 0 < energy P x - energy N x) ↔
      (∀ x : Fin n → ℂ, P *ᵥ x = 0 → x = 0) ∧
      ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ ∀ x, energy N x ≤ ρ * energy P x := by
  intro n p q P N
  constructor
  · intro h
    have hinj : ∀ x : Fin n → ℂ, P *ᵥ x = 0 → x = 0 := by
      intro x hx
      by_contra hne
      have := h x hne
      have h0 : energy P x = 0 := by simp [energy, hx]
      have := energy_nonneg N x
      linarith
    refine ⟨hinj, ?_⟩
    have hPpos : ∀ x : Fin n → ℂ, x ≠ 0 → 0 < energy P x := fun x hx =>
      energy_pos P x (fun h0 => hx (hinj x h0))
    have key : ∀ x : Fin n → ℂ, x ≠ 0 → ∀ ρ : ℝ,
        energy N ((‖x‖⁻¹ : ℝ) • x) ≤ ρ * energy P ((‖x‖⁻¹ : ℝ) • x) →
        energy N x ≤ ρ * energy P x := by
      intro x hx ρ hρ
      have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx
      have e1 := energy_hom N (((‖x‖ : ℝ) : ℂ)) ((‖x‖⁻¹ : ℝ) • x)
      have e2 := energy_hom P (((‖x‖ : ℝ) : ℂ)) ((‖x‖⁻¹ : ℝ) • x)
      have hx' : (((‖x‖ : ℝ) : ℂ)) • ((‖x‖⁻¹ : ℝ) • x) = x := by
        rw [Complex.coe_smul, smul_smul]
        rw [mul_inv_cancel₀ hn.ne', one_smul]
      rw [hx'] at e1 e2
      rw [e1, e2]
      have : 0 ≤ ‖((‖x‖ : ℝ) : ℂ)‖ ^ 2 := by positivity
      nlinarith
    rcases (Metric.sphere (0 : Fin n → ℂ) 1).eq_empty_or_nonempty with he | hne
    · refine ⟨0, le_refl _, one_pos, fun x => ?_⟩
      by_cases hx : x = 0
      · subst hx; simp [energy]
      · exfalso
        have : ((‖x‖⁻¹ : ℝ) • x) ∈ Metric.sphere (0 : Fin n → ℂ) 1 := by
          simp [norm_smul, hx]
        rw [he] at this; exact this
    · have hcomp : IsCompact (Metric.sphere (0 : Fin n → ℂ) 1) := isCompact_sphere 0 1
      have hne0 : ∀ x ∈ Metric.sphere (0 : Fin n → ℂ) 1, x ≠ 0 := by
        intro x hx h0; subst h0; simp at hx
      have hcont : ContinuousOn (fun x => energy N x / energy P x) (Metric.sphere (0 : Fin n → ℂ) 1) :=
        ((energy_cont N).continuousOn).div (energy_cont P).continuousOn
          (fun x hx => (hPpos x (hne0 x hx)).ne')
      obtain ⟨x0, hx0, hmax⟩ := hcomp.exists_isMaxOn hne hcont
      have hlt : energy N x0 / energy P x0 < 1 := by
        have := h x0 (hne0 x0 hx0)
        rw [div_lt_one (hPpos x0 (hne0 x0 hx0))]; linarith
      refine ⟨max 0 (energy N x0 / energy P x0), le_max_left _ _, max_lt one_pos hlt, fun x => ?_⟩
      by_cases hx : x = 0
      · subst hx; simp [energy]
      · apply key x hx
        have hu : ((‖x‖⁻¹ : ℝ) • x) ∈ Metric.sphere (0 : Fin n → ℂ) 1 := by
          simp [norm_smul, hx]
        have hm := hmax hu
        simp only [Set.mem_ofPred_eq] at hm
        have hpu := hPpos _ (hne0 _ hu)
        rw [div_le_iff₀ hpu] at hm
        have := energy_nonneg P ((‖x‖⁻¹ : ℝ) • x)
        nlinarith [le_max_right 0 (energy N x0 / energy P x0)]
  · rintro ⟨hinj, ρ, hρ0, hρ1, hρ⟩ x hx
    have hP := energy_pos P x (fun h0 => hx (hinj x h0))
    have := hρ x
    nlinarith
end OMA.Aux_mo49624

theorem OMA.solution : type_of% @OMA.S_mo_49624.main :=
  ⟨OMA.Aux_mo49624.part1, OMA.Aux_mo49624.part2⟩
