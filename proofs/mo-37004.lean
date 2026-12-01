import OMAStatements.S_mo_37004
import Mathlib

namespace OMA.Aux_mo_37004
open MvPolynomial OMA.S_mo_37004

abbrev L := HahnSeries ℤ ℂ
noncomputable abbrev ι : PowerSeries ℂ →+* L := HahnSeries.ofPowerSeries ℤ ℂ
noncomputable def w : PowerSeries ℂ := (1 - PowerSeries.X ^ 3)⁻¹
lemma w_mul : (1 - PowerSeries.X ^ 3 : PowerSeries ℂ) * w = 1 := by
  apply PowerSeries.mul_inv_cancel
  simp

lemma ι_inj : Function.Injective ι := HahnSeries.ofPowerSeries_injective

lemma ι_X : ι PowerSeries.X = HahnSeries.single (1:ℤ) (1:ℂ) := HahnSeries.ofPowerSeries_X

lemma u_ne : ι (PowerSeries.X : PowerSeries ℂ) ≠ 0 := by
  intro h
  exact PowerSeries.X_ne_zero (ι_inj (by simpa using h))

lemma relA : (X 1 ^ 3 - X 0 ^ 2 * (X 0 - 1) : MvPolynomial (Fin 3) ℂ) =
    X 1 ^ 2 * (X 1 - X 2 ^ 2 * (X 0 - 1)) - (X 1 * X 2 + X 0) * (X 0 - 1) * (X 0 - X 1 * X 2) := by
  ring

noncomputable def φ₀ : A →ₐ[ℂ] B :=
  Ideal.Quotient.liftₐ _ (MvPolynomial.aeval ![(Ideal.Quotient.mk _ (X 0) : B), Ideal.Quotient.mk _ (X 1)]) (by
    intro a ha
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp ha
    simp only [map_mul]
    have : (MvPolynomial.aeval ![(Ideal.Quotient.mk _ (X 0) : B), Ideal.Quotient.mk _ (X 1)])
        (X 1 ^ 3 - X 0 ^ 2 * (X 0 - 1) : MvPolynomial (Fin 2) ℂ) = 0 := by
      have h : (Ideal.Quotient.mk (Ideal.span {(X 0 - X 1 * X 2 : MvPolynomial (Fin 3) ℂ), X 1 - X 2 ^ 2 * (X 0 - 1)}))
          (X 1 ^ 3 - X 0 ^ 2 * (X 0 - 1)) = 0 := by
        rw [Ideal.Quotient.eq_zero_iff_mem, relA]
        refine Ideal.sub_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))) (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
      simpa using h
    rw [this, mul_zero])

lemma φ₀_x : φ₀ (Ideal.Quotient.mk _ (X 0)) = Ideal.Quotient.mk _ (X 0) := by
  show (MvPolynomial.aeval ![(Ideal.Quotient.mk _ (X 0) : B), Ideal.Quotient.mk _ (X 1)]) (X _) = _
  simp
lemma φ₀_y : φ₀ (Ideal.Quotient.mk _ (X 1)) = Ideal.Quotient.mk _ (X 1) := by
  show (MvPolynomial.aeval ![(Ideal.Quotient.mk _ (X 0) : B), Ideal.Quotient.mk _ (X 1)]) (X _) = _
  simp

-- θ : A → power series
noncomputable def θ : A →+* PowerSeries ℂ :=
  Ideal.Quotient.lift _ (MvPolynomial.eval₂Hom (PowerSeries.C (R := ℂ)) ![w, PowerSeries.X * w]) (by
    intro a ha
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp ha
    have h3 := w_mul
    have : (MvPolynomial.eval₂Hom (PowerSeries.C (R := ℂ)) ![w, PowerSeries.X * w])
        (X 1 ^ 3 - X 0 ^ 2 * (X 0 - 1) : MvPolynomial (Fin 2) ℂ) = 0 := by
      simp
      linear_combination (-w^2) * h3
    simp only [map_mul, this, mul_zero])

lemma fe (u W : L) (hu : u ≠ 0) (hW : W - 1 = u ^ 3 * W) :
    W - u * W * u⁻¹ = 0 ∧ u * W - u⁻¹ ^ 2 * (W - 1) = 0 := by
  constructor
  · field_simp
    ring
  · rw [hW]
    field_simp
    ring

noncomputable def Ψ : B →+* L :=
  Ideal.Quotient.lift _ (MvPolynomial.eval₂Hom (HahnSeries.C : ℂ →+* L)
      ![ι w, ι (PowerSeries.X * w), (ι PowerSeries.X)⁻¹]) (by
    have hu := u_ne
    have h3 : (1 - ι PowerSeries.X ^ 3) * ι w = 1 := by
      have := congrArg ι w_mul
      simpa using this
    have hW : ι w - 1 = ι PowerSeries.X ^ 3 * ι w := by linear_combination h3
    have hle : Ideal.span {(X 0 - X 1 * X 2 : MvPolynomial (Fin 3) ℂ), X 1 - X 2 ^ 2 * (X 0 - 1)} ≤
        RingHom.ker (MvPolynomial.eval₂Hom (HahnSeries.C : ℂ →+* L)
      ![ι w, ι (PowerSeries.X * w), (ι PowerSeries.X)⁻¹]) := by
      rw [Ideal.span_le]
      rintro g (rfl | rfl)
      · simp only [SetLike.mem_coe, RingHom.mem_ker, map_sub, map_mul, eval₂Hom_X',
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons]
        exact (fe _ _ hu hW).1
      · simp only [SetLike.mem_coe, RingHom.mem_ker, map_sub, map_mul, map_pow, map_one, eval₂Hom_X',
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons]
        exact (fe _ _ hu hW).2
    intro a ha
    exact hle ha)

lemma compat (φ : A →ₐ[ℂ] B)
    (hx : φ (Ideal.Quotient.mk _ (X 0)) = Ideal.Quotient.mk _ (X 0))
    (hy : φ (Ideal.Quotient.mk _ (X 1)) = Ideal.Quotient.mk _ (X 1)) :
    Ψ.comp (φ : A →+* B) = ι.comp θ := by
  apply Ideal.Quotient.ringHom_ext
  apply MvPolynomial.ringHom_ext
  · intro c
    have h1 : φ (Ideal.Quotient.mk _ (C c)) = Ideal.Quotient.mk _ (C c) := φ.commutes c
    have h2 : Ψ (Ideal.Quotient.mk _ (C c)) = HahnSeries.C c := by
      show (MvPolynomial.eval₂Hom (HahnSeries.C : ℂ →+* L) _) (C c) = _
      simp
    have h3 : θ (Ideal.Quotient.mk _ (C c)) = PowerSeries.C c := by
      show (MvPolynomial.eval₂Hom (PowerSeries.C (R := ℂ)) _) (C c) = _
      simp
    simp only [RingHom.comp_apply, RingHom.coe_coe, h1, h2, h3]
    exact (HahnSeries.ofPowerSeries_C c).symm
  · intro i
    fin_cases i
    · have h2 : Ψ (Ideal.Quotient.mk _ (X 0)) = ι w := by
        show (MvPolynomial.eval₂Hom (HahnSeries.C : ℂ →+* L) _) (X 0) = _
        simp
      have h3 : θ (Ideal.Quotient.mk _ (X 0)) = w := by
        show (MvPolynomial.eval₂Hom (PowerSeries.C (R := ℂ)) _) (X 0) = _
        simp
      simp only [RingHom.comp_apply, RingHom.coe_coe, Fin.zero_eta, hx, h2, h3]
    · have h2 : Ψ (Ideal.Quotient.mk _ (X 1)) = ι (PowerSeries.X * w) := by
        show (MvPolynomial.eval₂Hom (HahnSeries.C : ℂ →+* L) _) (X 1) = _
        simp
      have h3 : θ (Ideal.Quotient.mk _ (X 1)) = PowerSeries.X * w := by
        show (MvPolynomial.eval₂Hom (PowerSeries.C (R := ℂ)) _) (X 1) = _
        simp
      simp only [RingHom.comp_apply, RingHom.coe_coe, Fin.mk_one, hy, h2, h3]

lemma Ψ_s : Ψ (Ideal.Quotient.mk _ (X 2)) = (ι PowerSeries.X)⁻¹ := by
  show (MvPolynomial.eval₂Hom (HahnSeries.C : ℂ →+* L) _) (X 2) = _
  simp

lemma no_monic (φ : A →ₐ[ℂ] B)
    (hx : φ (Ideal.Quotient.mk _ (X 0)) = Ideal.Quotient.mk _ (X 0))
    (hy : φ (Ideal.Quotient.mk _ (X 1)) = Ideal.Quotient.mk _ (X 1))
    (p : Polynomial A) (hp : p.Monic)
    (h0 : p.eval₂ (φ : A →+* B) (Ideal.Quotient.mk _ (X 2)) = 0) : False := by
  have hu := u_ne
  have h1 : p.eval₂ (Ψ.comp (φ : A →+* B)) (ι PowerSeries.X)⁻¹ = 0 := by
    rw [← Ψ_s, ← Polynomial.hom_eval₂, h0, map_zero]
  haveI : Invertible ((ι PowerSeries.X)⁻¹ : L) := invertibleOfNonzero (inv_ne_zero hu)
  have h2 := Polynomial.eval₂_reverse_mul_pow (Ψ.comp (φ : A →+* B)) ((ι PowerSeries.X)⁻¹ : L) p
  rw [h1] at h2
  have hi : ⅟((ι PowerSeries.X)⁻¹ : L) = ι PowerSeries.X := by
    rw [invOf_eq_inv, inv_inv]
  rw [hi] at h2
  have h3 : p.reverse.eval₂ (Ψ.comp (φ : A →+* B)) (ι PowerSeries.X) = 0 := by
    rcases mul_eq_zero.mp h2 with h | h
    · exact h
    · exact absurd h (pow_ne_zero _ (inv_ne_zero hu))
  rw [compat φ hx hy] at h3
  have h4 : ι (p.reverse.eval₂ θ PowerSeries.X) = 0 := by
    rw [Polynomial.hom_eval₂]; exact h3
  have h5 : p.reverse.eval₂ θ PowerSeries.X = 0 := ι_inj (by rw [h4, map_zero])
  have h6 := congrArg (PowerSeries.constantCoeff (R := ℂ)) h5
  rw [Polynomial.hom_eval₂, PowerSeries.constantCoeff_X, Polynomial.eval₂_at_zero, map_zero] at h6
  rw [Polynomial.coeff_zero_reverse, hp.leadingCoeff] at h6
  simp at h6

end OMA.Aux_mo_37004

open OMA.Aux_mo_37004 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_37004.main) := by
  intro h
  obtain ⟨p, hp, h0⟩ := h φ₀ φ₀_x φ₀_y
  exact no_monic φ₀ φ₀_x φ₀_y p hp h0
