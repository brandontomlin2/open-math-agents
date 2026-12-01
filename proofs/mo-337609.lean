import OMAStatements.S_mo_337609
import Mathlib

namespace OMA.Aux_mo_337609

structure D where
  val : ℝ

open Classical in
noncomputable def D.metric : MetricSpace D :=
  { dist := fun x y => if x = y then 0 else 1
    dist_self := by simp
    dist_comm := by intro x y; simp [eq_comm]
    dist_triangle := by
      intro x y z
      by_cases h1 : x = y <;> by_cases h2 : y = z <;> by_cases h3 : x = z <;> simp_all <;> norm_num
    eq_of_dist_eq_zero := by intro x y h; by_contra hne; simp [hne] at h }

theorem D.unc : ¬ (Set.univ : Set D).Countable := by
  intro h
  have hi : Function.Injective (fun r : ℝ => D.mk r) := fun a b hab => by simpa using hab
  haveI : Uncountable D := hi.uncountable
  haveI : Countable D := Set.countable_univ_iff.mp h
  exact not_countable (α := D) inferInstance


open MeasureTheory Topology in
theorem slice_formula (D' : Type) [MetricSpace D'] (s : Set (ℝ × D'))
    [MeasurableSpace (ℝ × D')] [BorelSpace (ℝ × D')] (hs : MeasurableSet s) :
    (Measure.sum (fun y : D' => (volume : Measure ℝ).map (fun x => (x, y)))) s
      = ∑' y : D', volume ((fun x : ℝ => (x, y)) ⁻¹' s) := by
  rw [Measure.sum_apply _ hs]
  congr 1
  ext y
  have hm : Measurable (fun x : ℝ => (x, y)) :=
    (Continuous.prodMk continuous_id continuous_const).measurable
  exact Measure.map_apply hm hs

end OMA.Aux_mo_337609

open MeasureTheory Topology OMA.Aux_mo_337609 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_337609.main) := by
  intro h
  letI : MetricSpace D := D.metric
  letI : MeasurableSpace (ℝ × D) := borel (ℝ × D)
  haveI : BorelSpace (ℝ × D) := ⟨rfl⟩
  let μ : Measure (ℝ × D) :=
    Measure.sum (fun y : D => (volume : Measure ℝ).map (fun x => (x, y)))
  have hf : ∀ s : Set (ℝ × D), MeasurableSet s →
      μ s = ∑' y : D, volume ((fun x : ℝ => (x, y)) ⁻¹' s) := fun s hs => slice_formula D s hs
  have hdist : ∀ y y' : D, y ≠ y' → dist y y' = 1 := by
    intro y y' hne
    classical
    show (if y = y' then (0:ℝ) else 1) = 1
    simp [hne]
  haveI : IsLocallyFiniteMeasure μ := ⟨fun p => by
    refine ⟨Metric.ball p 1, Metric.ball_mem_nhds p one_pos, ?_⟩
    rw [hf _ Metric.isOpen_ball.measurableSet, tsum_eq_single p.2]
    · calc volume ((fun x : ℝ => (x, p.2)) ⁻¹' Metric.ball p 1) ≤ volume (Metric.ball p.1 1) := by
            apply measure_mono
            intro x hx
            have : dist (x, p.2) p < 1 := hx
            rw [Prod.dist_eq] at this
            have h2 := (max_lt_iff.mp this).1
            exact h2
        _ < ⊤ := measure_ball_lt_top
    · intro y hy
      have : (fun x : ℝ => (x, y)) ⁻¹' Metric.ball p 1 = ∅ := by
        ext x
        simp only [Set.mem_preimage, Metric.mem_ball, Set.mem_empty_iff_false, iff_false, not_lt]
        rw [Prod.dist_eq]
        exact le_trans (le_of_eq (hdist y p.2 hy).symm) (le_max_right _ _)
      rw [this]; simp⟩
  obtain ⟨hout, -⟩ := h (ℝ × D) μ
  let A : Set (ℝ × D) := {p | p.1 = 0}
  have hA : IsClosed A := isClosed_eq continuous_fst continuous_const
  have hμA : μ A = 0 := by
    rw [hf A hA.measurableSet]
    have : ∀ y : D, volume ((fun x : ℝ => (x, y)) ⁻¹' A) = 0 := by
      intro y
      have : (fun x : ℝ => (x, y)) ⁻¹' A = {0} := by ext x; simp [A]
      rw [this]; exact Real.volume_singleton
    simp [this]
  obtain ⟨U, hAU, hU, hμU⟩ := hout.outerRegular hA.measurableSet 1 (by rw [hμA]; exact one_pos)
  have hpos : ∀ y : D, volume ((fun x : ℝ => (x, y)) ⁻¹' U) ≠ 0 := by
    intro y
    have hopen : IsOpen ((fun x : ℝ => (x, y)) ⁻¹' U) :=
      hU.preimage (Continuous.prodMk continuous_id continuous_const)
    exact (hopen.measure_pos volume ⟨0, hAU (show ((0:ℝ), y) ∈ A from rfl)⟩).ne'
  rw [hf U hU.measurableSet] at hμU
  have hne : ∑' y : D, volume ((fun x : ℝ => (x, y)) ⁻¹' U) ≠ ⊤ := ne_top_of_lt hμU
  have hc := Summable.countable_support_ennreal hne
  have : Function.support (fun y : D => volume ((fun x : ℝ => (x, y)) ⁻¹' U)) = Set.univ := by
    ext y; simp [hpos y]
  rw [this] at hc
  exact D.unc hc
