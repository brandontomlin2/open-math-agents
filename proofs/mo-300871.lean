import OMAStatements.S_mo_300871
import Mathlib

open scoped Matrix.Norms.Elementwise

namespace OMA.Aux_mo_300871

lemma exists_left_inv {n m : ℕ} (E : Matrix (Fin m) (Fin n) ℝ)
    (hE : Function.Injective (Matrix.toLin' E)) :
    ∃ F₀ : Matrix (Fin n) (Fin m) ℝ, F₀ * E = 1 := by
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective (Matrix.toLin' E)
    (LinearMap.ker_eq_bot.mpr hE)
  refine ⟨LinearMap.toMatrix' g, ?_⟩
  have : LinearMap.toMatrix' (g ∘ₗ Matrix.toLin' E) = LinearMap.toMatrix' (LinearMap.id) := by rw [hg]
  rw [LinearMap.toMatrix'_comp, LinearMap.toMatrix'_toLin', LinearMap.toMatrix'_id] at this
  exact this

lemma inj_transpose {n m : ℕ} (E : Matrix (Fin m) (Fin n) ℝ) (F : Matrix (Fin n) (Fin m) ℝ)
    (h : F * E = 1) : Function.Injective (Matrix.toLin' F.transpose) := by
  have h2 : E.transpose * F.transpose = 1 := by
    rw [← Matrix.transpose_mul, h, Matrix.transpose_one]
  intro x y hxy
  have := congrArg (Matrix.toLin' E.transpose) hxy
  have e : ∀ z, Matrix.toLin' E.transpose (Matrix.toLin' F.transpose z) = z := by
    intro z
    simp [Matrix.toLin'_apply, Matrix.mulVec_mulVec, h2]
  rwa [e, e] at this

end OMA.Aux_mo_300871

open OMA.Aux_mo_300871 in
theorem OMA.solution : type_of% @OMA.S_mo_300871.main := by
  intro n m hnm E hE
  obtain ⟨F₀, hF₀⟩ := exists_left_inv E hE
  let Φ : Matrix (Fin n) (Fin m) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ :=
    { toFun := fun G => G * E, map_add' := by intros; simp [Matrix.add_mul], map_smul' := by intros; simp [Matrix.smul_mul] }
  have hsurj : Function.Surjective Φ := by
    intro H
    refine ⟨H * F₀, ?_⟩
    show H * F₀ * E = H
    rw [Matrix.mul_assoc, hF₀, Matrix.mul_one]
  have hrn := LinearMap.finrank_range_add_finrank_ker Φ
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top] at hrn
  simp only [Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, mul_one] at hrn
  have hfin : Module.finrank ℝ (LinearMap.ker Φ) = n * (m - n) := by
    rw [Nat.mul_sub]; omega
  let ψ : (Fin (n * (m - n)) → ℝ) ≃ₗ[ℝ] LinearMap.ker Φ :=
    LinearEquiv.ofFinrankEq _ _ (by simp [hfin])
  obtain ⟨π, hπ⟩ := LinearMap.exists_leftInverse_of_injective (LinearMap.ker Φ).subtype
    (Submodule.ker_subtype _)
  let L : (Fin (n * (m - n)) → ℝ) →ₗ[ℝ] Matrix (Fin n) (Fin m) ℝ :=
    (LinearMap.ker Φ).subtype ∘ₗ ψ.toLinearMap
  let L' : Matrix (Fin n) (Fin m) ℝ →ₗ[ℝ] (Fin (n * (m - n)) → ℝ) :=
    ψ.symm.toLinearMap ∘ₗ π
  refine ⟨fun v => F₀ + L v, fun F => L' (F - F₀), ?_, ?_, ?_, ?_⟩
  · ext F
    simp only [Set.mem_range, Set.mem_setOf_eq]
    constructor
    · rintro ⟨v, rfl⟩
      have hk : ((ψ v : LinearMap.ker Φ) : Matrix (Fin n) (Fin m) ℝ) * E = 0 := (LinearMap.mem_ker.mp (ψ v).2)
      have h1 : (F₀ + L v) * E = 1 := by
        rw [Matrix.add_mul, hF₀]
        have : L v * E = 0 := hk
        rw [this, add_zero]
      exact ⟨h1, inj_transpose E _ h1⟩
    · rintro ⟨hF, -⟩
      have hmem : F - F₀ ∈ LinearMap.ker Φ := by
        rw [LinearMap.mem_ker]
        show (F - F₀) * E = 0
        rw [Matrix.sub_mul, hF, hF₀, sub_self]
      refine ⟨ψ.symm ⟨F - F₀, hmem⟩, ?_⟩
      show F₀ + (ψ (ψ.symm ⟨F - F₀, hmem⟩) : Matrix (Fin n) (Fin m) ℝ) = F
      rw [ψ.apply_symm_apply]
      simp
  · intro v
    show ψ.symm (π (F₀ + L v - F₀)) = v
    rw [add_sub_cancel_left]
    have : π (L v) = ψ v := by
      have := LinearMap.congr_fun hπ (ψ v)
      simpa [L] using this
    rw [this]; simp
  · exact contDiff_const.add (LinearMap.toContinuousLinearMap L).contDiff
  · exact (LinearMap.toContinuousLinearMap L').contDiff.comp (contDiff_id.sub contDiff_const)
