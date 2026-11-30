import OMAStatements.S_mo_325679

open MeasureTheory ProbabilityTheory
open OMA.S_mo_325679
namespace OMA.Aux_mo325679

lemma quad_eq {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    quad S x = dotProduct x (S⁻¹.mulVec x) := by
  unfold quad
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma quad_nonneg {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) (hS : S.PosDef) (x : Fin n → ℝ) :
    0 ≤ quad S x := by
  rw [quad_eq]
  have := hS.inv.posSemidef
  have h := this.dotProduct_mulVec_nonneg x
  simpa using h

lemma quad_le {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) (hx : ∀ i, |x i| ≤ 1) :
    quad S x ≤ bound S⁻¹ := by
  unfold quad bound
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  have : |x i * x j| ≤ 1 := by
    rw [abs_mul]; exact mul_le_one₀ (hx i) (abs_nonneg _) (hx j)
  calc S⁻¹ i j * (x i * x j) ≤ |S⁻¹ i j * (x i * x j)| := le_abs_self _
    _ = |S⁻¹ i j| * |x i * x j| := abs_mul _ _
    _ ≤ |S⁻¹ i j| * 1 := by gcongr
    _ = _ := mul_one _


lemma part1 (n : ℕ) (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (X : Fin n → Ω → ℝ) (S : Matrix (Fin n) (Fin n) ℝ) (hS : S.PosDef)
      (hm : ∀ i, AEMeasurable (X i) μ) (hb : ∀ᵐ w ∂μ, ∀ i, |X i w| ≤ 1)
      (h0 : ∀ i, ∫ w, X i w ∂μ = 0) (hc : ∀ i j, covariance (X i) (X j) μ = S i j)
      (t : ℝ) (ht : 0 < t) :
        μ {w | t ≤ |quad S (fun i => X i w) - n|} ≤
          ENNReal.ofReal ((bound S⁻¹ - n) * n / t ^ 2) := by
  set Q : Ω → ℝ := fun w => quad S (fun i => X i w) with hQ
  set B := bound S⁻¹ with hB
  have hQm : AEMeasurable Q μ := by
    simp only [hQ, quad]
    exact Finset.aemeasurable_fun_sum _ fun i _ => Finset.aemeasurable_fun_sum _ fun j _ =>
      aemeasurable_const.mul ((hm i).mul (hm j))
  have hQ0 : ∀ w, 0 ≤ Q w := fun w => quad_nonneg S hS _
  have hQB : ∀ᵐ w ∂μ, Q w ≤ B := by
    filter_upwards [hb] with w hw using quad_le S _ hw
  have hQint : Integrable Q μ := by
    refine Integrable.of_bound (C := B) hQm.aestronglyMeasurable ?_
    filter_upwards [hQB] with w hw
    rw [Real.norm_eq_abs, abs_of_nonneg (hQ0 w)]; exact hw
  have hXX : ∀ i j, Integrable (fun w => X i w * X j w) μ := by
    intro i j
    refine Integrable.of_bound (C := 1) ((hm i).mul (hm j)).aestronglyMeasurable ?_
    filter_upwards [hb] with w hw
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_one₀ (hw i) (abs_nonneg _) (hw j)
  have hXXe : ∀ i j, ∫ w, X i w * X j w ∂μ = S i j := by
    intro i j
    have hL : ∀ i, MemLp (X i) 2 μ := fun i => by
      refine MemLp.of_bound (hm i).aestronglyMeasurable 1 ?_
      filter_upwards [hb] with w hw
      simpa using hw i
    rw [← hc i j, covariance_eq_sub (hL i) (hL j), h0 i, h0 j]
    simp [Pi.mul_def]
  have hsym : ∀ i j, S i j = S j i := fun i j => by
    have := hS.isHermitian.apply j i
    simpa using this
  have hinv : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul S (isUnit_iff_ne_zero.mpr hS.det_pos.ne')
  have hIQ : ∫ w, Q w ∂μ = n := by
    have e1 : ∫ w, Q w ∂μ = ∑ i, ∫ w, ∑ j, S⁻¹ i j * (X i w * X j w) ∂μ :=
      integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
        (hXX i j).const_mul _
    rw [e1]
    have : ∀ i, ∫ w, ∑ j, S⁻¹ i j * (X i w * X j w) ∂μ = ∑ j, S⁻¹ i j * S j i := by
      intro i
      rw [integral_finsetSum _ fun j _ => (hXX i j).const_mul _]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [integral_const_mul, hXXe, hsym]
    simp_rw [this]
    have h2 : ∀ i, ∑ j, S⁻¹ i j * S j i = (S⁻¹ * S) i i := fun i => by
      simp [Matrix.mul_apply]
    simp_rw [h2, hinv]
    simp
  have hsq : Integrable (fun w => (Q w - n) ^ 2) μ := by
    refine Integrable.of_bound (C := (B + n) ^ 2) ((hQm.sub_const _).pow_const 2).aestronglyMeasurable ?_
    filter_upwards [hQB] with w hw
    have h0' := hQ0 w
    have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    nlinarith
  have hint : ∫ w, (Q w - n) ^ 2 ∂μ ≤ (B - n) * n := by
    have hg : Integrable (fun w => (B - 2 * n) * Q w + (n:ℝ) ^ 2) μ :=
      (hQint.const_mul _).add (integrable_const _)
    have := integral_mono_ae hsq hg (by
      filter_upwards [hQB] with w hw
      have h0' := hQ0 w
      nlinarith)
    rw [integral_add (hQint.const_mul _) (integrable_const _), integral_const_mul, hIQ] at this
    simp at this
    nlinarith
  have hmark := mul_meas_ge_le_integral_of_nonneg (μ := μ) (f := fun w => (Q w - n) ^ 2)
    (Filter.Eventually.of_forall fun w => sq_nonneg _) hsq (t ^ 2)
  have hset : {w | t ≤ |Q w - n|} = {w | t ^ 2 ≤ (Q w - n) ^ 2} := by
    ext w
    simp only [Set.mem_setOf_eq]
    rw [← sq_le_sq₀ ht.le (abs_nonneg _), sq_abs]
  rw [hset, ← ofReal_measureReal]
  apply ENNReal.ofReal_le_ofReal
  rw [le_div_iff₀ (by positivity)]
  nlinarith


lemma flip_sum {n : ℕ} (i : Fin n) (g : (Fin n → Bool) → ℝ)
    (hg : ∀ s, g (Function.update s i (!s i)) = - g s) : ∑ s, g s = 0 := by
  have hinv : Function.Involutive (fun s : Fin n → Bool => Function.update s i (!s i)) := by
    intro s; funext k
    by_cases hk : k = i
    · subst hk; simp
    · simp [Function.update_of_ne hk]
  have : ∑ s, g s = ∑ s, g (Function.update s i (!s i)) :=
    (Fintype.sum_equiv hinv.toPerm _ _ (fun s => rfl)).symm
  simp only [hg, Finset.sum_neg_distrib] at this
  linarith

lemma sample_abs {n : ℕ} (b : Bool) (s : Fin n → Bool) (i : Fin n) : |sample b s i| ≤ 1 := by
  unfold sample; cases b <;> cases s i <;> simp

lemma sample_sq {n : ℕ} (s : Fin n → Bool) (i : Fin n) : sample true s i * sample true s i = 1 := by
  unfold sample; cases s i <;> simp

lemma avg_one {n : ℕ} (i : Fin n) : avg (n := n) (fun b s => sample b s i) = 0 := by
  unfold avg
  rw [Fintype.sum_bool]
  have h1 : ∑ s : Fin n → Bool, sample true s i = 0 := by
    refine flip_sum i _ fun s => ?_
    unfold sample; cases h : s i <;> simp [h]
  have h2 : ∑ s : Fin n → Bool, sample false s i = 0 := by simp [sample]
  rw [h1, h2]; simp

lemma avg_two {n : ℕ} (i j : Fin n) :
    avg (fun b s => sample b s i * sample b s j) = ((2:ℝ)⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ)) i j := by
  unfold avg
  rw [Fintype.sum_bool]
  have h2 : ∑ s : Fin n → Bool, sample false s i * sample false s j = 0 := by simp [sample]
  rw [h2]
  by_cases hij : i = j
  · subst hij
    simp only [sample_sq, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin]
    simp [Matrix.one_apply]
    field_simp
  · have h1 : ∑ s : Fin n → Bool, sample true s i * sample true s j = 0 := by
      refine flip_sum i _ fun s => ?_
      unfold sample
      simp only [Function.update_self, Function.update_of_ne (Ne.symm hij)]
      cases h : s i <;> cases h' : s j <;> simp [h, h']
    rw [h1]; simp [Matrix.one_apply, hij]

lemma inv_half {n : ℕ} : ((2:ℝ)⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ = (2:ℝ) • 1 := by
  apply Matrix.inv_eq_right_inv
  rw [smul_mul_smul_comm]; simp

lemma quad_half {n : ℕ} (x : Fin n → ℝ) :
    quad ((2:ℝ)⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ)) x = 2 * ∑ i, x i * x i := by
  unfold quad
  rw [inv_half, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Matrix.one_apply, Finset.sum_ite_eq]

lemma part2 {n : ℕ} (b : Bool) (s : Fin n → Bool) :
    |quad ((2:ℝ)⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ)) (sample b s) - n| = n := by
  rw [quad_half]
  cases b
  · simp [sample]
  · have : ∑ i, sample true s i * sample true s i = n := by simp [sample_sq]
    rw [this]
    have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
    rw [show 2 * (n:ℝ) - n = n by ring, abs_of_nonneg hn]

end OMA.Aux_mo325679

open OMA.Aux_mo325679 in
theorem OMA.solution : type_of% @OMA.S_mo_325679.main := by
  refine ⟨?_, ?_⟩
  · intro n Ω _ μ _ X S hS hm hb h0 hc t ht
    exact part1 n Ω μ X S hS hm hb h0 hc t ht
  · intro n S
    refine ⟨sample_abs, avg_one, avg_two, part2⟩
