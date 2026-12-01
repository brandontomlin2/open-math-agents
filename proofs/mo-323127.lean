import OMAStatements.S_mo_323127
import Mathlib

namespace OMA.Aux_mo_323127
open OMA.S_mo_323127

noncomputable def coinLaw : PMF ℝ :=
  PMF.uniformOfFinset ({0, 1} : Finset ℝ) (Finset.insert_nonempty 0 {1})

lemma coinLaw_support : coinLaw.support = (({0, 1} : Finset ℝ) : Set ℝ) :=
  PMF.support_uniformOfFinset _

noncomputable def lawF : Parameter → PMF ℝ
  | .coin => coinLaw
  | .add p q => (lawF p).bind (fun x => (lawF q).map (fun y => x + y))
  | .mul p q => (lawF p).bind (fun x => (lawF q).map (fun y => x * y))

lemma good (p : Parameter) : (lawF p).support.Finite ∧
    ∃ x y : ℝ, x ∈ (lawF p).support ∧ y ∈ (lawF p).support ∧ x ≠ y := by
  induction p with
  | coin =>
    rw [show lawF .coin = coinLaw from rfl, coinLaw_support]
    exact ⟨Finset.finite_toSet _, 0, 1, by simp, by simp, by norm_num⟩
  | add p q ihp ihq =>
    obtain ⟨fp, x, x', hx, hx', hne⟩ := ihp
    obtain ⟨fq, y, y', hy, hy', hne'⟩ := ihq
    refine ⟨?_, x + y, x' + y, ?_, ?_, ?_⟩
    · simp only [lawF, PMF.support_bind, PMF.support_map]
      exact fp.biUnion (fun a _ => fq.image (fun y => a + y))
    · simp only [lawF, PMF.mem_support_bind_iff, PMF.mem_support_map_iff]
      exact ⟨x, hx, y, hy, rfl⟩
    · simp only [lawF, PMF.mem_support_bind_iff, PMF.mem_support_map_iff]
      exact ⟨x', hx', y, hy, rfl⟩
    · simpa using hne
  | mul p q ihp ihq =>
    obtain ⟨fp, x, x', hx, hx', hne⟩ := ihp
    obtain ⟨fq, y, y', hy, hy', hne'⟩ := ihq
    obtain ⟨z, hz, hz0⟩ : ∃ z ∈ (lawF q).support, z ≠ 0 := by
      by_cases h : y = 0
      · exact ⟨y', hy', by rintro rfl; exact hne' h⟩
      · exact ⟨y, hy, h⟩
    refine ⟨?_, x * z, x' * z, ?_, ?_, ?_⟩
    · simp only [lawF, PMF.support_bind, PMF.support_map]
      exact fp.biUnion (fun a _ => fq.image (fun y => a * y))
    · simp only [lawF, PMF.mem_support_bind_iff, PMF.mem_support_map_iff]
      exact ⟨x, hx, z, hz, rfl⟩
    · simp only [lawF, PMF.mem_support_bind_iff, PMF.mem_support_map_iff]
      exact ⟨x', hx', z, hz, rfl⟩
    · exact fun h => hne (mul_right_cancel₀ hz0 h)

end OMA.Aux_mo_323127

theorem OMA.solution : type_of% @OMA.S_mo_323127.main := by
  refine ⟨OMA.Aux_mo_323127.lawF, OMA.Aux_mo_323127.good, ?_, ?_⟩ <;> intro p q <;> rfl
