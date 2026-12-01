import OMAStatements.S_mo_206987
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_206987.main := by
  intro Ω _ μ _ θ θhat score h1 h2 h3 K hK hs
  have hab : MeasureTheory.Integrable (fun ω => |θhat ω - θ|) μ := h1.abs
  have hle : ∀ᵐ ω ∂μ, |(θhat ω - θ) * score ω| ≤ K * |θhat ω - θ| := by
    filter_upwards [hs] with ω hω
    rw [abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right hω (abs_nonneg _)
  have h4 : |∫ ω, (θhat ω - θ) * score ω ∂μ| ≤ ∫ ω, |(θhat ω - θ) * score ω| ∂μ :=
    MeasureTheory.abs_integral_le_integral_abs
  have h5 : ∫ ω, |(θhat ω - θ) * score ω| ∂μ ≤ ∫ ω, K * |θhat ω - θ| ∂μ :=
    MeasureTheory.integral_mono_ae h2.abs (hab.const_mul K) hle
  rw [MeasureTheory.integral_const_mul] at h5
  rw [h3, abs_one] at h4
  rw [div_le_iff₀ hK]
  linarith
