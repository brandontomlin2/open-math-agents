import OMAStatements.S_mo_472282
import Mathlib

namespace OMA.Aux_mo_472282
open scoped ContDiff Manifold
open OMA.S_mo_472282

abbrev W (n : ℕ) := (Fin (n+1) → ℝ) × (Fin n → ℝ)

def U (n : ℕ) : Set (W n) :=
  {w | (∀ l, 0 < w.2 l) ∧ ∑ l, w.2 l < 1}

lemma isOpen_U (n : ℕ) : IsOpen (U n) := by
  have h1 : IsOpen {w : W n | ∀ l, 0 < w.2 l} := by
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun l => isOpen_lt continuous_const (by fun_prop)
  have h2 : IsOpen {w : W n | ∑ l, w.2 l < 1} :=
    isOpen_lt (by fun_prop) continuous_const
  exact h1.inter h2

noncomputable def cc {n : ℕ} (w : W n) : Fin (n+1) → ℝ :=
  Fin.lastCases (motive := fun _ => ℝ) (1 - ∑ l, w.2 l) (fun l => w.2 l)

lemma cc_castSucc {n : ℕ} (w : W n) (l : Fin n) : cc w l.castSucc = w.2 l := by
  simp [cc]

lemma cc_last {n : ℕ} (w : W n) : cc w (Fin.last n) = 1 - ∑ l, w.2 l := by
  simp [cc]

lemma cc_sum {n : ℕ} (w : W n) : ∑ i, cc w i = 1 := by
  rw [Fin.sum_univ_castSucc]
  simp only [cc_castSucc, cc_last]
  ring

lemma cc_pos {n : ℕ} {w : W n} (hw : w ∈ U n) (i : Fin (n+1)) : 0 < cc w i := by
  refine Fin.lastCases ?_ (fun l => ?_) i
  · rw [cc_last]; linarith [hw.2]
  · rw [cc_castSucc]; exact hw.1 l

lemma mem_mm {n : ℕ} (w : W n) (hw : w ∈ U n) :
    (fun k i => cc w i * w.1 i ^ k) ∈ momentMatrices (n+1) :=
  ⟨cc w, w.1, cc_sum w, cc_pos hw, fun _ _ => rfl⟩

lemma M_pos {n : ℕ} (M : momentMatrices (n+1)) (i : Fin (n+1)) : 0 < M.1 0 i := by
  obtain ⟨c, x, _, hc, hM⟩ := M.2
  rw [hM]; simpa using hc i

lemma toU_mem {n : ℕ} (M : momentMatrices (n+1)) :
    ((fun i => M.1 1 i / M.1 0 i, fun l => M.1 0 l.castSucc) : W n) ∈ U n := by
  obtain ⟨c, x, hs, hc, hM⟩ := M.2
  refine ⟨fun l => ?_, ?_⟩
  · simp only [hM]; simpa using hc l.castSucc
  · simp only [hM]
    rw [Fin.sum_univ_castSucc] at hs
    simp only [pow_zero, mul_one]
    linarith [hc (Fin.last n)]

noncomputable def e1 (n : ℕ) : momentMatrices (n+1) ≃ₜ U n where
  toFun M := ⟨((fun i => M.1 1 i / M.1 0 i, fun l => M.1 0 l.castSucc) : W n), toU_mem M⟩
  invFun w := ⟨fun k i => cc w.1 i * w.1.1 i ^ k, mem_mm w.1 w.2⟩
  left_inv M := by
    obtain ⟨c, x, hs, hc, hM⟩ := M.2
    apply Subtype.ext
    funext k i
    have hx : ∀ i, M.1 1 i / M.1 0 i = x i := by
      intro i
      have := hc i
      simp only [hM, pow_one, pow_zero, mul_one]
      field_simp
    have hcc : ∀ i, cc ((fun i => M.1 1 i / M.1 0 i, fun l => M.1 0 l.castSucc) : W n) i = c i := by
      intro i
      refine Fin.lastCases ?_ (fun l => ?_) i
      · rw [cc_last]
        simp only [hM, pow_zero, mul_one]
        rw [Fin.sum_univ_castSucc] at hs
        linarith
      · rw [cc_castSucc]
        simp only [hM, pow_zero, mul_one]
    show cc _ i * (M.1 1 i / M.1 0 i) ^ k = M.1 k i
    rw [hcc, hx, hM]
  right_inv w := by
    apply Subtype.ext
    have hp := cc_pos w.2
    refine Prod.ext ?_ ?_
    · funext i
      show cc w.1 i * w.1.1 i ^ 1 / (cc w.1 i * w.1.1 i ^ 0) = w.1.1 i
      have := (hp i).ne'
      simp only [pow_one, pow_zero, mul_one]
      field_simp
    · funext l
      show cc w.1 l.castSucc * w.1.1 l.castSucc ^ 0 = w.1.2 l
      simp [cc_castSucc]
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
    · refine continuous_pi fun i => Continuous.div ?_ ?_ fun M => (M_pos M i).ne'
      · exact (continuous_apply i).comp ((continuous_apply 1).comp continuous_subtype_val)
      · exact (continuous_apply i).comp ((continuous_apply 0).comp continuous_subtype_val)
    · exact continuous_pi fun l =>
        (continuous_apply l.castSucc).comp ((continuous_apply 0).comp continuous_subtype_val)
  continuous_invFun := by
    refine Continuous.subtype_mk (continuous_pi fun k => continuous_pi fun i => ?_) _
    refine Continuous.mul ?_ ?_
    · refine Fin.lastCases ?_ (fun l => ?_) i
      · simp only [cc_last]
        fun_prop
      · simp only [cc_castSucc]
        fun_prop
    · fun_prop

end OMA.Aux_mo_472282

namespace OMA.Aux_mo_472282
open scoped ContDiff Manifold
open OMA.S_mo_472282

lemma finrank_eq (n : ℕ) : Module.finrank ℝ (W n) = Module.finrank ℝ (Model n) := by
  rw [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_fin_fun]
  simp only [Model, finrank_euclideanSpace_fin]
  omega

noncomputable def Psi (n : ℕ) : W n ≃ₜ Model n :=
  (ContinuousLinearEquiv.ofFinrankEq (finrank_eq n)).toHomeomorph

noncomputable def F (n : ℕ) : momentMatrices (n+1) → Model n :=
  fun M => Psi n (((e1 n) M).1)

lemma F_open (n : ℕ) : Topology.IsOpenEmbedding (F n) :=
  (Psi n).isOpenEmbedding.comp ((isOpen_U n).isOpenEmbedding_subtypeVal.comp (e1 n).isOpenEmbedding)

lemma nonempty_mm (n : ℕ) : Nonempty (momentMatrices (n+1)) := by
  refine ⟨⟨fun k _ => (1 / ((n:ℝ)+1)) * 0 ^ k, fun _ => 1 / ((n:ℝ)+1), fun _ => 0, ?_, ?_, fun _ _ => rfl⟩⟩
  · simp
    field_simp
  · intro i; positivity

end OMA.Aux_mo_472282

open OMA.Aux_mo_472282 in
theorem OMA.solution : type_of% @OMA.S_mo_472282.main := by
  intro n
  have := nonempty_mm n
  exact ⟨(F_open n).singletonChartedSpace, (F_open n).isManifold_singleton⟩
