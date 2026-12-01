import OMAStatements.S_mo_404289
import Mathlib

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_404289.main := by
  intro Ω ι m0 _ μ _ X ℱ hX hM
  have hle : ∀ i, MeasureTheory.Filtration.natural X hX i ≤ ℱ i := by
    intro i
    show (⨆ j ≤ i, MeasurableSpace.comap (X j) (borel ℝ)) ≤ ℱ i
    refine iSup₂_le fun j hj => ?_
    have h1 : Measurable[ℱ j] (X j) := (hM.1 j).measurable
    have h2 : MeasurableSpace.comap (X j) (borel ℝ) ≤ ℱ j := by
      exact h1.comap_le
    exact h2.trans (ℱ.mono hj)
  have hadapt := MeasureTheory.Filtration.stronglyAdapted_natural hX
  refine ⟨hadapt, fun i j hij => ?_⟩
  have e1 : μ[X j | MeasureTheory.Filtration.natural X hX i] =ᵐ[μ]
      μ[μ[X j | ℱ i] | MeasureTheory.Filtration.natural X hX i] :=
    (MeasureTheory.condExp_condExp_of_le (hle i) (ℱ.le i)).symm
  have e2 := MeasureTheory.condExp_congr_ae (m := MeasureTheory.Filtration.natural X hX i)
    (hM.2 i j hij)
  have e3 : μ[X i | MeasureTheory.Filtration.natural X hX i] = X i :=
    MeasureTheory.condExp_of_stronglyMeasurable
      ((MeasureTheory.Filtration.natural X hX).le i) (hadapt i) (hM.integrable i)
  exact e1.trans (e2.trans (by rw [e3]))
