import OMAStatements.S_mo_356603
import Mathlib

namespace OMA.Aux_mo_356603
universe v
open Topology

lemma key {W : Type u} [TopologicalSpace W] (e : C(ULift.{v} ℚ, PUnit.{v+1} ⊕ W))
    (r : C(PUnit.{v+1} ⊕ W, ULift.{v} ℚ))
    (h1 : ContinuousMap.Homotopic (r.comp e) (ContinuousMap.id _))
    (h3 : ContinuousMap.Homotopic (e.comp (ContinuousMap.const _ (ULift.up 0)))
      (⟨Sum.inl, continuous_inl⟩ : C(PUnit.{v+1}, PUnit.{v+1} ⊕ W))) : False := by
  have ha : ∀ y, r (e y) = y := by
    intro y
    obtain ⟨H⟩ := h1
    have hc : Continuous fun t : unitInterval => H (t, y) :=
      H.continuous.comp (continuous_id.prodMk continuous_const)
    have hγ : Continuous fun t : unitInterval => (H (t, y)).down := continuous_uliftDown.comp hc
    have hs := (isPreconnected_range hγ).subsingleton
    have h := hs (⟨0, rfl⟩ : _ ∈ Set.range fun t : unitInterval => (H (t, y)).down)
      (⟨1, rfl⟩ : _ ∈ Set.range fun t : unitInterval => (H (t, y)).down)
    have h0 := H.apply_zero y
    have h1' := H.apply_one y
    simp only [Set.Icc.coe_zero, Set.Icc.coe_one] at h
    have e0 : ((0 : unitInterval), y) = (0, y) := rfl
    rw [show ((0 : unitInterval), y) = (0, y) from rfl, h0] at h
    rw [show ((1 : unitInterval), y) = (1, y) from rfl, h1'] at h
    exact ULift.ext _ _ h
  have hb : e (ULift.up 0) ∈ Set.range (Sum.inl : PUnit.{v+1} → PUnit.{v+1} ⊕ W) := by
    obtain ⟨F⟩ := h3
    have hc : Continuous fun t : unitInterval => F (t, PUnit.unit) :=
      F.continuous.comp (continuous_id.prodMk continuous_const)
    have hcl : IsClopen ((fun t : unitInterval => F (t, PUnit.unit)) ⁻¹'
        Set.range (Sum.inl : PUnit.{v+1} → PUnit.{v+1} ⊕ W)) :=
      ⟨isClosed_range_inl.preimage hc, isOpen_range_inl.preimage hc⟩
    have h1m : (1 : unitInterval) ∈ ((fun t : unitInterval => F (t, PUnit.unit)) ⁻¹'
        Set.range (Sum.inl : PUnit.{v+1} → PUnit.{v+1} ⊕ W)) := by
      show F (1, PUnit.unit) ∈ Set.range (Sum.inl : PUnit.{v+1} → PUnit.{v+1} ⊕ W)
      rw [F.apply_one]
      exact ⟨PUnit.unit, rfl⟩
    have hall := (isClopen_iff.mp hcl).resolve_left (fun h => by rw [h] at h1m; exact h1m)
    have h0m : (0 : unitInterval) ∈ ((fun t : unitInterval => F (t, PUnit.unit)) ⁻¹'
        Set.range (Sum.inl : PUnit.{v+1} → PUnit.{v+1} ⊕ W)) := by rw [hall]; trivial
    have h0m' : F (0, PUnit.unit) ∈ Set.range (Sum.inl : PUnit.{v+1} → PUnit.{v+1} ⊕ W) := h0m
    rw [F.apply_zero] at h0m'
    exact h0m'
  have hU : IsOpen {y : ULift.{v} ℚ | e y ∈ Set.range (Sum.inl : PUnit.{v+1} → PUnit.{v+1} ⊕ W)} :=
    isOpen_range_inl.preimage e.continuous
  have hsing : {y : ULift.{v} ℚ | e y ∈ Set.range (Sum.inl : PUnit.{v+1} → PUnit.{v+1} ⊕ W)}
      = {ULift.up 0} := by
    ext y
    constructor
    · rintro ⟨x, hx⟩
      obtain ⟨x', hx'⟩ := hb
      have : e y = e (ULift.up 0) := by
        rw [← hx, ← hx', Subsingleton.elim x x']
      have := congrArg r this
      rw [ha, ha] at this
      exact this
    · intro hy
      rw [Set.mem_singleton_iff.mp hy]
      exact hb
  rw [hsing] at hU
  have h0 : IsOpen ((ULift.up : ℚ → ULift.{v} ℚ) ⁻¹' {ULift.up 0}) := hU.preimage continuous_uliftUp
  have : ((ULift.up : ℚ → ULift.{v} ℚ) ⁻¹' {ULift.up 0}) = {0} := by
    ext q; simp
  rw [this] at h0
  have := NormedField.nhdsNE_neBot (0 : ℚ)
  exact not_isOpen_singleton (0 : ℚ) h0

end OMA.Aux_mo_356603

theorem OMA.solution : type_of% @OMA.S_mo_356603.main := by
  intro h
  obtain ⟨W, e, r, h1, h2, h3⟩ := h (TopCat.of PUnit.{_+1}) (TopCat.of (ULift.{_} ℚ))
    (ContinuousMap.const _ (ULift.up 0)) (by
      intro Z f g _
      have : f = g := ContinuousMap.ext fun z => Subsingleton.elim _ _
      rw [this])
  exact OMA.Aux_mo_356603.key e r h1 h3
