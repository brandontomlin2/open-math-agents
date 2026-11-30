import OMAStatements.S_mo_173281
import Mathlib
namespace OMA.Aux_mo_173281

theorem h1 {G : Type _} [Group G] (u v : G) :
    OMA.S_mo_173281.solves (MulAut.conj u) (MulAut.conj u) u v (u * v) := by
  simp only [OMA.S_mo_173281.solves, MulAut.conj_apply]
  group

end OMA.Aux_mo_173281

theorem OMA.solution : type_of% @OMA.S_mo_173281.main := by
  refine ⟨fun G _ u v => OMA.Aux_mo_173281.h1 u v, MulAut.conj (FreeGroup.of true),
    MulAut.conj (FreeGroup.of true), FreeGroup.of true, FreeGroup.of false,
    FreeGroup.of true * FreeGroup.of false, ?_, OMA.Aux_mo_173281.h1 _ _, ?_⟩
  · exact Commute.refl _
  · unfold Commute SemiconjBy
    decide
