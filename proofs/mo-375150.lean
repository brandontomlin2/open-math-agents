import OMAStatements.S_mo_375150
import Mathlib

namespace OMA.Aux_mo_375150

inductive V5 | z | a | b | d | t deriving DecidableEq
inductive C3 | z | d | t deriving DecidableEq

def V5.sup : V5 → V5 → V5
  | .z, y => y | x, .z => x | .t, _ => .t | _, .t => .t
  | .a, .a => .a | .b, .b => .b | .d, _ => .d | _, .d => .d
  | .a, .b => .d | .b, .a => .d
def V5.inf : V5 → V5 → V5
  | .t, y => y | x, .t => x | .z, _ => .z | _, .z => .z
  | .d, y => y | x, .d => x
  | .a, .a => .a | .b, .b => .b | .a, .b => .z | .b, .a => .z
def V5.compl : V5 → V5
  | .z => .t | .a => .b | .b => .a | .d => .z | .t => .z
def V5.himp : V5 → V5 → V5
  | .z, _ => .t
  | .t, y => y
  | _, .t => .t
  | .a, .z => .b | .a, .a => .t | .a, .b => .b | .a, .d => .t
  | .b, .z => .a | .b, .a => .a | .b, .b => .t | .b, .d => .t
  | .d, .z => .z | .d, .a => .a | .d, .b => .b | .d, .d => .t

def toV5 : C3 → V5
  | .z => .z | .d => .d | .t => .t

def V5.heyting : HeytingAlgebra V5 :=
  { le := fun x y => V5.sup x y = y
    sup := V5.sup
    inf := V5.inf
    top := .t
    bot := .z
    himp := V5.himp
    compl := V5.compl
    le_refl := by intro a; cases a <;> decide
    le_trans := by intro a b c; cases a <;> cases b <;> cases c <;> decide
    le_antisymm := by intro a b; cases a <;> cases b <;> decide
    le_sup_left := by intro a b; cases a <;> cases b <;> decide
    le_sup_right := by intro a b; cases a <;> cases b <;> decide
    sup_le := by intro a b c; cases a <;> cases b <;> cases c <;> decide
    inf_le_left := by intro a b; cases a <;> cases b <;> decide
    inf_le_right := by intro a b; cases a <;> cases b <;> decide
    le_inf := by intro a b c; cases a <;> cases b <;> cases c <;> decide
    le_top := by intro a; cases a <;> decide
    bot_le := by intro a; cases a <;> decide
    le_himp_iff := by intro a b c; cases a <;> cases b <;> cases c <;> decide
    himp_bot := by intro a; cases a <;> decide }

def C3.sup : C3 → C3 → C3
  | .z, y => y | x, .z => x | .t, _ => .t | _, .t => .t | .d, .d => .d
def C3.inf : C3 → C3 → C3
  | .t, y => y | x, .t => x | .z, _ => .z | _, .z => .z | .d, .d => .d
def C3.compl : C3 → C3
  | .z => .t | .d => .z | .t => .z
def C3.himp : C3 → C3 → C3
  | .z, _ => .t
  | .t, y => y
  | _, .t => .t
  | .d, .z => .z | .d, .d => .t

def C3.heyting : HeytingAlgebra C3 :=
  { le := fun x y => C3.sup x y = y
    sup := C3.sup
    inf := C3.inf
    top := .t
    bot := .z
    himp := C3.himp
    compl := C3.compl
    le_refl := by intro a; cases a <;> decide
    le_trans := by intro a b c; cases a <;> cases b <;> cases c <;> decide
    le_antisymm := by intro a b; cases a <;> cases b <;> decide
    le_sup_left := by intro a b; cases a <;> cases b <;> decide
    le_sup_right := by intro a b; cases a <;> cases b <;> decide
    sup_le := by intro a b c; cases a <;> cases b <;> cases c <;> decide
    inf_le_left := by intro a b; cases a <;> cases b <;> decide
    inf_le_right := by intro a b; cases a <;> cases b <;> decide
    le_inf := by intro a b c; cases a <;> cases b <;> cases c <;> decide
    le_top := by intro a; cases a <;> decide
    bot_le := by intro a; cases a <;> decide
    le_himp_iff := by intro a b c; cases a <;> cases b <;> cases c <;> decide
    himp_bot := by intro a; cases a <;> decide }

end OMA.Aux_mo_375150

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_375150.main) := by
  open OMA.Aux_mo_375150 in
  letI : HeytingAlgebra V5 := V5.heyting
  letI : HeytingAlgebra C3 := C3.heyting
  let ι : OMA.S_mo_375150.heytingLanguage.Embedding C3 V5 :=
    { toFun := toV5
      inj' := by intro a b; cases a <;> cases b <;> decide
      map_fun' := by
        intro n f x
        cases f
        · rfl
        · rfl
        · show toV5 (C3.compl (x 0)) = V5.compl (toV5 (x 0))
          generalize x 0 = u; cases u <;> decide
        · show toV5 (C3.inf (x 0) (x 1)) = V5.inf (toV5 (x 0)) (toV5 (x 1))
          generalize x 0 = u; generalize x 1 = v; cases u <;> cases v <;> decide
        · show toV5 (C3.sup (x 0) (x 1)) = V5.sup (toV5 (x 0)) (toV5 (x 1))
          generalize x 0 = u; generalize x 1 = v; cases u <;> cases v <;> decide
        · show toV5 (C3.himp (x 0) (x 1)) = V5.himp (toV5 (x 0)) (toV5 (x 1))
          generalize x 0 = u; generalize x 1 = v; cases u <;> cases v <;> decide
      map_rel' := by
        intro n r
        exact (r : Empty).elim }
  rintro ⟨⟨φ, hqf, hφ⟩, -⟩
  have h1 : φ.Realize ![V5.d, V5.d] :=
    (hφ V5 V5.d V5.d).mpr ⟨V5.a, V5.b, by decide, by decide, by decide⟩
  have e1 : ι ∘ ![C3.d, C3.d] = ![V5.d, V5.d] := by
    funext i; fin_cases i <;> rfl
  have e2 : (ι ∘ (default : Fin 0 → C3)) = default := Subsingleton.elim _ _
  have h2 : φ.Realize ![C3.d, C3.d] := by
    unfold FirstOrder.Language.Formula.Realize at h1 ⊢
    rw [← hqf.realize_embedding ι, e1, e2]
    exact h1
  obtain ⟨q, q', h3, h4, h5⟩ := (hφ C3 C3.d C3.d).mp h2
  cases q <;> cases q' <;> revert h3 h4 h5 <;> decide
