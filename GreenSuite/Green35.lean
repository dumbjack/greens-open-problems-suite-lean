module

public import Mathlib

@[expose] public section

namespace Green35

open MeasureTheory
open scoped Convolution ENNReal

/-- A nonnegative integrable function on $[0,1]$ with total integral $1$. -/
def IsUnitIntervalDensity (f : ℝ → ℝ) : Prop :=
  Integrable f ∧ (∀ x, 0 ≤ f x) ∧ Function.support f ⊆ .Icc (0 : ℝ) 1 ∧ ∫ x, f x = 1

/-- The infimum of $\|f \ast f\|_p$ over unit-interval densities. -/
noncomputable def c (p : ℝ≥0∞) : ℝ≥0∞ :=
  sInf { r | ∃ f, IsUnitIntervalDensity f ∧ r = eLpNorm (f ⋆ f) p }

namespace C2LowerProof

open Set Finset

/-- Autocorrelation of `f`: `h(u) = (f ⋆ f(-·))(u) = ∫ t, f(t) f(t - u) dt`. -/
private noncomputable def autocorr (f : ℝ → ℝ) : ℝ → ℝ :=
  f ⋆ (fun x => f (-x))

private lemma autocorr_apply (f : ℝ → ℝ) (u : ℝ) :
    autocorr f u = ∫ t, f t * f (t - u) := by
  simp only [autocorr, convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul, neg_sub]

private lemma autocorr_integrable {f : ℝ → ℝ} (hf : IsUnitIntervalDensity f) :
    Integrable (autocorr f) :=
  hf.1.integrable_convolution _ hf.1.comp_neg

private lemma autocorr_nonneg {f : ℝ → ℝ} (hf : IsUnitIntervalDensity f) (u : ℝ) :
    0 ≤ autocorr f u := by
  rw [autocorr_apply]
  exact integral_nonneg fun t => mul_nonneg (hf.2.1 t) (hf.2.1 (t - u))

private lemma autocorr_support {f : ℝ → ℝ} (hf : IsUnitIntervalDensity f) :
    Function.support (autocorr f) ⊆ Icc (-1 : ℝ) 1 := by
  intro u hu
  by_contra hnot
  apply hu
  rw [autocorr_apply]
  have hzero : ∀ t : ℝ, f t * f (t - u) = 0 := by
    intro t
    by_cases ht : t ∈ Icc (0 : ℝ) 1
    · have htu : t - u ∉ Icc (0 : ℝ) 1 := by
        intro hmem
        apply hnot
        constructor <;> linarith [ht.1, ht.2, hmem.1, hmem.2]
      have hftu : f (t - u) = 0 := by
        by_contra hne
        exact htu (hf.2.2.1 hne)
      simp [hftu]
    · have hft : f t = 0 := by
        by_contra hne
        exact ht (hf.2.2.1 hne)
      simp [hft]
  simp [hzero]

private lemma autocorr_integral {f : ℝ → ℝ} (hf : IsUnitIntervalDensity f) :
    ∫ u, autocorr f u = 1 := by
  rw [autocorr, integral_convolution _ hf.1 hf.1.comp_neg, integral_neg_eq_self]
  simp [hf.2.2.2]

private lemma autocorr_integral_Icc {f : ℝ → ℝ} (hf : IsUnitIntervalDensity f) :
    ∫ u in Icc (-1 : ℝ) 1, autocorr f u = 1 := by
  calc (∫ u in Icc (-1 : ℝ) 1, autocorr f u)
      = ∫ u, autocorr f u := by
        refine setIntegral_eq_integral_of_forall_compl_eq_zero fun u hu => ?_
        by_contra hne
        exact hu (autocorr_support hf hne)
    _ = 1 := autocorr_integral hf

/-- Key `L²` identity via Tonelli's theorem: `‖f ⋆ f‖₂² = ‖f ⋆ f(-·)‖₂²` in `ℝ≥0∞`. -/
private lemma lintegral_conv_sq_eq_autocorr_sq {f : ℝ → ℝ} (hf : IsUnitIntervalDensity f) :
    (∫⁻ x, ENNReal.ofReal ((f ⋆ f) x) ^ 2) = ∫⁻ u, ENNReal.ofReal (autocorr f u) ^ 2 := by
  obtain ⟨hint, hnn, -, -⟩ := hf
  -- Replace `f` with a strictly measurable a.e.-equal nonnegative function `g`
  set g₀ : ℝ → ℝ := hint.aestronglyMeasurable.mk f
  have hfg : f =ᵐ[volume] g₀ := hint.aestronglyMeasurable.ae_eq_mk
  have hg₀_meas : Measurable g₀ := hint.aestronglyMeasurable.measurable_mk
  set g : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal (g₀ x)
  have hg_meas : Measurable g := hg₀_meas.ennreal_ofReal
  have hfg_enn : (fun x => ENNReal.ofReal (f x)) =ᵐ[volume] g :=
    hfg.mono fun x hx => congrArg ENNReal.ofReal hx
  -- For a.e. x, ENNReal.ofReal ((f ⋆ f) x) = ∫⁻ s, g s * g (x - s)
  have hconv_ae : (fun x => ENNReal.ofReal ((f ⋆ f) x)) =ᵐ[volume]
      (fun x => ∫⁻ s, g s * g (x - s)) := by
    have hae := (hint.convolution_integrand (ContinuousLinearMap.lsmul ℝ ℝ) hint).prod_right_ae
    filter_upwards [hae] with x hx
    rw [convolution_def]
    simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
    have hx' : Integrable (fun s => f s * f (x - s)) := by
      simpa [ContinuousLinearMap.lsmul_apply, smul_eq_mul] using hx
    rw [ofReal_integral_eq_lintegral_ofReal hx' (ae_of_all _ fun s => mul_nonneg (hnn s) (hnn (x - s)))]
    refine lintegral_congr_ae ?_
    have hshift : (fun s => ENNReal.ofReal (f (x - s))) =ᵐ[volume] (fun s => g (x - s)) := by
      have hmp : MeasurePreserving (fun s : ℝ => x - s) volume volume :=
        Measure.measurePreserving_sub_left volume x
      exact hmp.quasiMeasurePreserving.ae_eq_comp hfg_enn
    filter_upwards [hfg_enn, hshift] with s hs1 hs2
    rw [ENNReal.ofReal_mul (hnn s), hs1, hs2]
  -- Similarly for a.e. u, ENNReal.ofReal (autocorr f u) = ∫⁻ s, g s * g (s - u)
  have hauto_ae : (fun u => ENNReal.ofReal (autocorr f u)) =ᵐ[volume]
      (fun u => ∫⁻ s, g s * g (s - u)) := by
    have hae := (hint.convolution_integrand (ContinuousLinearMap.lsmul ℝ ℝ) hint.comp_neg).prod_right_ae
    filter_upwards [hae] with u hu
    rw [autocorr, convolution_def]
    simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul, neg_sub]
    have hu' : Integrable (fun s => f s * f (s - u)) := by
      simpa [ContinuousLinearMap.lsmul_apply, smul_eq_mul, neg_sub] using hu
    rw [ofReal_integral_eq_lintegral_ofReal hu' (ae_of_all _ fun s => mul_nonneg (hnn s) (hnn (s - u)))]
    refine lintegral_congr_ae ?_
    have hshift : (fun s => ENNReal.ofReal (f (s - u))) =ᵐ[volume] (fun s => g (s - u)) := by
      have hmp : MeasurePreserving (fun s : ℝ => s - u) volume volume :=
        measurePreserving_sub_right volume u
      exact hmp.quasiMeasurePreserving.ae_eq_comp hfg_enn
    filter_upwards [hfg_enn, hshift] with s hs1 hs2
    rw [ENNReal.ofReal_mul (hnn s), hs1, hs2]
  have hL : (∫⁻ x, ENNReal.ofReal ((f ⋆ f) x) ^ 2) = ∫⁻ x, (∫⁻ s, g s * g (x - s)) ^ 2 :=
    lintegral_congr_ae (hconv_ae.mono fun x hx => by dsimp only at hx ⊢; rw [hx])
  have hR : (∫⁻ u, ENNReal.ofReal (autocorr f u) ^ 2) = ∫⁻ u, (∫⁻ s, g s * g (s - u)) ^ 2 :=
    lintegral_congr_ae (hauto_ae.mono fun u hu => by dsimp only at hu ⊢; rw [hu])
  rw [hL, hR]
  -- Pure Tonelli identity for measurable `g : ℝ → ℝ≥0∞`
  have hstep1 :
      (∫⁻ x, (∫⁻ s, g s * g (x - s)) ^ 2) =
      ∫⁻ x, ∫⁻ s, ∫⁻ t, g s * g (x - s) * (g t * g (x - t)) := by
    refine lintegral_congr fun x => ?_
    rw [sq, ← lintegral_mul_const _ (by fun_prop)]
    refine lintegral_congr fun s => ?_
    rw [← lintegral_const_mul _ (by fun_prop)]
  rw [hstep1]
  rw [lintegral_lintegral_swap (by fun_prop)]
  have hstep2 :
      (∫⁻ s, ∫⁻ x, ∫⁻ t, g s * g (x - s) * (g t * g (x - t))) =
      ∫⁻ s, ∫⁻ t, ∫⁻ y, g s * g y * (g t * g (y + s - t)) := by
    refine lintegral_congr fun s => ?_
    rw [lintegral_lintegral_swap (by fun_prop)]
    refine lintegral_congr fun t => ?_
    rw [← lintegral_add_right_eq_self (fun x => g s * g (x - s) * (g t * g (x - t))) s]
    refine lintegral_congr fun y => ?_
    simp [add_sub_cancel_right]
  rw [hstep2]
  rw [lintegral_lintegral_swap (by fun_prop)]
  have hstep3 :
      (∫⁻ t, ∫⁻ s, ∫⁻ y, g s * g y * (g t * g (y + s - t))) =
      ∫⁻ t, ∫⁻ u, ∫⁻ y, g (u + t) * g y * (g t * g (y + u)) := by
    refine lintegral_congr fun t => ?_
    rw [← lintegral_add_right_eq_self (fun s => ∫⁻ y, g s * g y * (g t * g (y + s - t))) t]
    refine lintegral_congr fun u => lintegral_congr fun y => ?_
    have hsub : y + (u + t) - t = y + u := by ring
    rw [hsub]
  rw [hstep3]
  rw [lintegral_lintegral_swap (by fun_prop)]
  refine lintegral_congr fun u => ?_
  have hfac :
      (∫⁻ t, ∫⁻ y, g (u + t) * g y * (g t * g (y + u))) =
      (∫⁻ t, g (u + t) * g t) * (∫⁻ y, g y * g (y + u)) := by
    have hre : ∀ t y, g (u + t) * g y * (g t * g (y + u)) = (g (u + t) * g t) * (g y * g (y + u)) := by
      intro t y; ring
    simp_rw [hre]
    rw [← lintegral_mul_const _ (by fun_prop)]
    refine lintegral_congr fun t => ?_
    rw [lintegral_const_mul _ (by fun_prop)]
  rw [hfac, sq]
  have h1 : (∫⁻ t, g (u + t) * g t) = ∫⁻ s, g s * g (s - u) := by
    rw [← lintegral_sub_right_eq_self (fun t => g (u + t) * g t) u]
    refine lintegral_congr fun s => ?_
    have : u + (s - u) = s := by ring
    rw [this]
  have h2 : (∫⁻ y, g y * g (y + u)) = ∫⁻ s, g s * g (s - u) := by
    rw [← lintegral_sub_right_eq_self (fun y => g y * g (y + u)) u]
    refine lintegral_congr fun s => ?_
    have : s - u + u = s := by ring
    rw [this, mul_comm]
  rw [h1, h2]

/-- Positive-definiteness of `autocorr f`: `∫ u, autocorr f u * cos (ω * u) ≥ 0`. -/
private lemma autocorr_cos_integral_nonneg {f : ℝ → ℝ} (hf : IsUnitIntervalDensity f) (ω : ℝ) :
    0 ≤ ∫ u, autocorr f u * Real.cos (ω * u) := by
  obtain ⟨hint, hnn, -, -⟩ := hf
  have hprod_int : Integrable (fun p : ℝ × ℝ => f p.2 * f (p.2 - p.1)) (volume.prod volume) := by
    have h0 := hint.convolution_integrand (ContinuousLinearMap.lsmul ℝ ℝ) hint.comp_neg
    simpa [ContinuousLinearMap.lsmul_apply, smul_eq_mul, neg_sub] using h0
  have hprod_cos : Integrable (fun p : ℝ × ℝ => f p.2 * f (p.2 - p.1) * Real.cos (ω * p.1))
      (volume.prod volume) := by
    refine hprod_int.mono' ?_ ?_
    · exact hprod_int.aestronglyMeasurable.mul
        (Real.continuous_cos.comp (continuous_const.mul continuous_fst)).aestronglyMeasurable
    · refine ae_of_all _ fun p => ?_
      rw [norm_mul, Real.norm_of_nonneg (mul_nonneg (hnn p.2) (hnn (p.2 - p.1)))]
      calc f p.2 * f (p.2 - p.1) * ‖Real.cos (ω * p.1)‖
          ≤ f p.2 * f (p.2 - p.1) * 1 := by
            gcongr
            · exact mul_nonneg (hnn p.2) (hnn (p.2 - p.1))
            · exact Real.abs_cos_le_one _
        _ = f p.2 * f (p.2 - p.1) := mul_one _
  have hcos_int : Integrable (fun s => f s * Real.cos (ω * s)) := by
    refine hint.mono' ?_ ?_
    · exact hint.aestronglyMeasurable.mul
        (Real.continuous_cos.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
    · refine ae_of_all _ fun s => ?_
      rw [norm_mul, Real.norm_of_nonneg (hnn s)]
      calc f s * ‖Real.cos (ω * s)‖ ≤ f s * 1 := by gcongr; exact hnn s; exact Real.abs_cos_le_one _
        _ = f s := mul_one _
  have hsin_int : Integrable (fun s => f s * Real.sin (ω * s)) := by
    refine hint.mono' ?_ ?_
    · exact hint.aestronglyMeasurable.mul
        (Real.continuous_sin.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
    · refine ae_of_all _ fun s => ?_
      rw [norm_mul, Real.norm_of_nonneg (hnn s)]
      calc f s * ‖Real.sin (ω * s)‖ ≤ f s * 1 := by gcongr; exact hnn s; exact Real.abs_sin_le_one _
        _ = f s := mul_one _
  have hEq :
      (∫ u, autocorr f u * Real.cos (ω * u)) =
      (∫ t, f t * Real.cos (ω * t)) ^ 2 + (∫ t, f t * Real.sin (ω * t)) ^ 2 := by
    calc (∫ u, autocorr f u * Real.cos (ω * u))
        = ∫ u, ∫ t, f t * f (t - u) * Real.cos (ω * u) := by
          refine integral_congr_ae (ae_of_all _ fun u => ?_)
          dsimp only
          rw [autocorr_apply, ← integral_mul_const]
      _ = ∫ t, ∫ u, f t * f (t - u) * Real.cos (ω * u) :=
          integral_integral_swap hprod_cos
      _ = ∫ t, ∫ s, f t * f s * Real.cos (ω * (t - s)) := by
          refine integral_congr_ae (ae_of_all _ fun t => ?_)
          dsimp only
          rw [← integral_sub_left_eq_self (fun u => f t * f (t - u) * Real.cos (ω * u)) volume t]
          refine integral_congr_ae (ae_of_all _ fun s => ?_)
          simp [sub_sub_cancel]
      _ = ∫ t, ((f t * Real.cos (ω * t)) * (∫ s, f s * Real.cos (ω * s)) +
                (f t * Real.sin (ω * t)) * (∫ s, f s * Real.sin (ω * s))) := by
          refine integral_congr_ae (ae_of_all _ fun t => ?_)
          dsimp only
          have htrig : ∀ s, f t * f s * Real.cos (ω * (t - s)) =
              (f t * Real.cos (ω * t)) * (f s * Real.cos (ω * s)) +
              (f t * Real.sin (ω * t)) * (f s * Real.sin (ω * s)) := by
            intro s
            rw [mul_sub, Real.cos_sub]
            ring
          simp_rw [htrig]
          rw [integral_add (hcos_int.const_mul _) (hsin_int.const_mul _),
              integral_const_mul, integral_const_mul]
      _ = (∫ t, f t * Real.cos (ω * t)) ^ 2 + (∫ t, f t * Real.sin (ω * t)) ^ 2 := by
          rw [integral_add (hcos_int.mul_const _) (hsin_int.mul_const _),
              integral_mul_const, integral_mul_const, sq, sq]
  rw [hEq]
  positivity

private lemma autocorr_cos_integral_Icc_nonneg {f : ℝ → ℝ} (hf : IsUnitIntervalDensity f) (ω : ℝ) :
    0 ≤ ∫ u in Icc (-1 : ℝ) 1, autocorr f u * Real.cos (ω * u) := by
  have heq : (∫ u in Icc (-1 : ℝ) 1, autocorr f u * Real.cos (ω * u)) =
      ∫ u, autocorr f u * Real.cos (ω * u) := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun u hu => ?_
    have h0 : autocorr f u = 0 := by
      by_contra hne
      exact hu (autocorr_support hf hne)
    simp [h0]
  rw [heq]
  exact autocorr_cos_integral_nonneg hf ω

/-! ### Orthogonal half-integer cosine dual certificate (`M = 14`) -/

/-- Frequencies `ω m = (4m + 3) * π / 2` for `m ∈ {0, ..., 13}`. -/
private noncomputable def ω (m : ℕ) : ℝ :=
  ((4 * m + 3 : ℕ) : ℝ) * Real.pi / 2

/-- Positive weights `b m = 4 / ((4m + 3) * π)`. -/
private noncomputable def b (m : ℕ) : ℝ :=
  4 / (((4 * m + 3 : ℕ) : ℝ) * Real.pi)

private lemma b_pos (m : ℕ) : 0 < b m := by
  unfold b
  positivity

private lemma ω_pos (m : ℕ) : 0 < ω m := by
  unfold ω
  positivity

/-- Elementary integral `∫ u in (-1)..1, cos (a * u) = 2 * sin a / a` for `a ≠ 0`. -/
private lemma integral_cos_mul_neg_one_one {a : ℝ} (ha : a ≠ 0) :
    ∫ u in (-1 : ℝ)..1, Real.cos (a * u) = 2 * Real.sin a / a := by
  have hderiv : ∀ u ∈ uIcc (-1 : ℝ) 1,
      HasDerivAt (fun x => Real.sin (a * x) / a) (Real.cos (a * u)) u := by
    intro u _
    have h1 : HasDerivAt (fun x => a * x) a u := by
      simpa using (hasDerivAt_id u).const_mul a
    have h2 : HasDerivAt (fun x => Real.sin (a * x)) (Real.cos (a * u) * a) u :=
      (Real.hasDerivAt_sin (a * u)).comp u h1
    simpa [mul_div_cancel_right₀ _ ha] using h2.div_const a
  have hint : IntervalIntegrable (fun u => Real.cos (a * u)) volume (-1) 1 :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable (-1) 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [mul_one, mul_neg, Real.sin_neg]
  ring

private lemma sin_ω (m : ℕ) : Real.sin (ω m) = -1 := by
  unfold ω
  have h : ((4 * m + 3 : ℕ) : ℝ) * Real.pi / 2 =
      Real.pi / 2 + Real.pi + (m : ℕ) * (2 * Real.pi) := by
    push_cast
    ring
  rw [h, Real.sin_add_nat_mul_two_pi, Real.sin_add_pi, Real.sin_pi_div_two]

private lemma integral_Icc_cos_ω (m : ℕ) :
    ∫ u in Icc (-1 : ℝ) 1, Real.cos (ω m * u) = -b m := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      integral_cos_mul_neg_one_one (ω_pos m).ne', sin_ω]
  unfold ω b
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hm : ((4 * m + 3 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp [hpi, hm]
  ring

private lemma integral_Icc_cos_ω_mul_cos_ω (j k : ℕ) :
    ∫ u in Icc (-1 : ℝ) 1, Real.cos (ω j * u) * Real.cos (ω k * u) =
      if j = k then 1 else 0 := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  have htrig : ∀ u : ℝ, Real.cos (ω j * u) * Real.cos (ω k * u) =
      (Real.cos ((ω j - ω k) * u) + Real.cos ((ω j + ω k) * u)) / 2 := by
    intro u
    have h1 : (ω j - ω k) * u = ω j * u - ω k * u := by ring
    have h2 : (ω j + ω k) * u = ω j * u + ω k * u := by ring
    rw [h1, h2, Real.cos_sub, Real.cos_add]
    ring
  simp_rw [htrig]
  have hint1 : IntervalIntegrable (fun u => Real.cos ((ω j - ω k) * u)) volume (-1) 1 :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable (-1) 1
  have hint2 : IntervalIntegrable (fun u => Real.cos ((ω j + ω k) * u)) volume (-1) 1 :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable (-1) 1
  rw [intervalIntegral.integral_div, intervalIntegral.integral_add hint1 hint2]
  have hsum_ne : ω j + ω k ≠ 0 := (add_pos (ω_pos j) (ω_pos k)).ne'
  have hsum_sin : Real.sin (ω j + ω k) = 0 := by
    unfold ω
    have h : ((4 * j + 3 : ℕ) : ℝ) * Real.pi / 2 + ((4 * k + 3 : ℕ) : ℝ) * Real.pi / 2 =
        ((2 * j + 2 * k + 3 : ℕ) : ℝ) * Real.pi := by
      push_cast; ring
    rw [h, Real.sin_nat_mul_pi]
  rw [integral_cos_mul_neg_one_one hsum_ne, hsum_sin, mul_zero, zero_div, add_zero]
  split_ifs with hjk
  · subst hjk
    simp only [sub_self, zero_mul, Real.cos_zero, intervalIntegral.integral_const, smul_eq_mul]
    norm_num
  · have hdiff_ne : ω j - ω k ≠ 0 := by
      unfold ω
      intro heq
      have : ((4 * j + 3 : ℕ) : ℝ) = ((4 * k + 3 : ℕ) : ℝ) := by
        have h1 : (((4 * j + 3 : ℕ) : ℝ) - ((4 * k + 3 : ℕ) : ℝ)) * (Real.pi / 2) = 0 := by
          linarith
        rcases mul_eq_zero.mp h1 with h2 | h2
        · linarith
        · linarith [Real.pi_pos]
      have : 4 * j + 3 = 4 * k + 3 := by exact_mod_cast this
      omega
    have hdiff_sin : Real.sin (ω j - ω k) = 0 := by
      unfold ω
      have h : ((4 * j + 3 : ℕ) : ℝ) * Real.pi / 2 - ((4 * k + 3 : ℕ) : ℝ) * Real.pi / 2 =
          ((2 * (j : ℤ) - 2 * (k : ℤ) : ℤ) : ℝ) * Real.pi := by
        push_cast; ring
      rw [h, Real.sin_int_mul_pi]
    rw [integral_cos_mul_neg_one_one hdiff_ne, hdiff_sin]
    norm_num

/-- Number of orthogonal cosine terms (`M = 14`). -/
private abbrev M : ℕ := 14

/-- Dual test function `ψ(u) = 1 + ∑_{m=0}^{13} b m * cos (ω m * u)`. -/
private noncomputable def ψ (u : ℝ) : ℝ :=
  1 + ∑ m ∈ Finset.range M, b m * Real.cos (ω m * u)

private lemma ψ_continuous : Continuous ψ := by
  unfold ψ
  fun_prop

/-- Squared L² sum `S = ∑_{m=0}^{13} (b m)²`. -/
private noncomputable def S : ℝ :=
  ∑ m ∈ Finset.range M, b m ^ 2

private lemma S_ge_quarter : (1 / 4 : ℝ) ≤ S := by
  unfold S b
  have hsum_eq :
      (∑ m ∈ Finset.range M, (4 / (((4 * m + 3 : ℕ) : ℝ) * Real.pi)) ^ 2) =
      (16 / Real.pi ^ 2) * ∑ m ∈ Finset.range M, (1 : ℝ) / (((4 * m + 3 : ℕ) : ℝ) ^ 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    ring
  rw [hsum_eq]
  have hrat : (3.1416 : ℝ) ^ 2 / 64 ≤ ∑ m ∈ Finset.range M, (1 : ℝ) / (((4 * m + 3 : ℕ) : ℝ) ^ 2) := by
    norm_num [M, Finset.sum_range_succ]
  have hpi_sq : Real.pi ^ 2 < (3.1416 : ℝ) ^ 2 := by
    have h1 : Real.pi < 3.1416 := Real.pi_lt_d4
    have h2 : 0 < Real.pi := Real.pi_pos
    nlinarith
  have hpi_sq_pos : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
  have h1 : Real.pi ^ 2 / 64 ≤ ∑ m ∈ Finset.range M, (1 : ℝ) / (((4 * m + 3 : ℕ) : ℝ) ^ 2) := by
    linarith
  calc (1 / 4 : ℝ)
      = (16 / Real.pi ^ 2) * (Real.pi ^ 2 / 64) := by field_simp [hpi_sq_pos.ne']; ring
    _ ≤ (16 / Real.pi ^ 2) * ∑ m ∈ Finset.range M, (1 : ℝ) / (((4 * m + 3 : ℕ) : ℝ) ^ 2) := by
        gcongr

private lemma S_lt_two : S < 2 := by
  unfold S b
  have hsum_eq :
      (∑ m ∈ Finset.range M, (4 / (((4 * m + 3 : ℕ) : ℝ) * Real.pi)) ^ 2) =
      (16 / Real.pi ^ 2) * ∑ m ∈ Finset.range M, (1 : ℝ) / (((4 * m + 3 : ℕ) : ℝ) ^ 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    ring
  rw [hsum_eq]
  have hrat : ∑ m ∈ Finset.range M, (1 : ℝ) / (((4 * m + 3 : ℕ) : ℝ) ^ 2) < 1 / 4 := by
    norm_num [M, Finset.sum_range_succ]
  have hpi_gt : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi_sq : (9 : ℝ) < Real.pi ^ 2 := by nlinarith
  have h16 : 16 / Real.pi ^ 2 < 2 := by
    rw [div_lt_iff₀ (by positivity : 0 < Real.pi ^ 2)]
    linarith
  have hsum_nonneg : 0 ≤ ∑ m ∈ Finset.range M, (1 : ℝ) / (((4 * m + 3 : ℕ) : ℝ) ^ 2) :=
    Finset.sum_nonneg fun m _ => by positivity
  nlinarith

private lemma integrable_sum_aux {ι : Type*} (s : Finset ι) {μ : Measure ℝ}
    {F : ι → ℝ → ℝ} (hF : ∀ i ∈ s, Integrable (F i) μ) :
    Integrable (fun u => ∑ i ∈ s, F i u) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hF a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hF i (Finset.mem_insert_of_mem hi))

private lemma integral_sum_aux {ι : Type*} (s : Finset ι) {μ : Measure ℝ}
    {F : ι → ℝ → ℝ} (hF : ∀ i ∈ s, Integrable (F i) μ) :
    (∫ u, ∑ i ∈ s, F i u ∂μ) = ∑ i ∈ s, ∫ u, F i u ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hF a (Finset.mem_insert_self a s))
      (integrable_sum_aux s fun i hi => hF i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hF i (Finset.mem_insert_of_mem hi)]

/-- Exact `L²` norm of the dual certificate `ψ` on `[-1, 1]`: `∫_{-1}^1 ψ(u)² du = 2 - S`. -/
private lemma integral_Icc_ψ_sq :
    ∫ u in Icc (-1 : ℝ) 1, ψ u ^ 2 = 2 - S := by
  have hint_c : ∀ m : ℕ, IntegrableOn (fun u => Real.cos (ω m * u)) (Icc (-1 : ℝ) 1) := fun m =>
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).continuousOn.integrableOn_compact
      isCompact_Icc
  have hint_cc : ∀ j k : ℕ,
      IntegrableOn (fun u => Real.cos (ω j * u) * Real.cos (ω k * u)) (Icc (-1 : ℝ) 1) := fun j k =>
    ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id))).continuousOn.integrableOn_compact
      isCompact_Icc
  have hexp : ∀ u : ℝ, ψ u ^ 2 =
      (1 + 2 * (∑ m ∈ Finset.range M, b m * Real.cos (ω m * u))) +
      ∑ j ∈ Finset.range M, ∑ k ∈ Finset.range M,
        (b j * b k) * (Real.cos (ω j * u) * Real.cos (ω k * u)) := by
    intro u
    unfold ψ
    have hsq : (∑ m ∈ Finset.range M, b m * Real.cos (ω m * u)) ^ 2 =
        ∑ j ∈ Finset.range M, ∑ k ∈ Finset.range M,
          (b j * b k) * (Real.cos (ω j * u) * Real.cos (ω k * u)) := by
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    linarith [add_sq (1 : ℝ) (∑ m ∈ Finset.range M, b m * Real.cos (ω m * u)), hsq]
  simp_rw [hexp]
  have hint1 : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Icc (-1 : ℝ) 1) :=
    continuousOn_const.integrableOn_compact isCompact_Icc
  have hint2 : IntegrableOn (fun u => 2 * ∑ m ∈ Finset.range M, b m * Real.cos (ω m * u))
      (Icc (-1 : ℝ) 1) :=
    (integrable_sum_aux (Finset.range M) fun m _ => (hint_c m).const_mul (b m)).const_mul 2
  have hint12 : IntegrableOn (fun u => 1 + 2 * ∑ m ∈ Finset.range M, b m * Real.cos (ω m * u))
      (Icc (-1 : ℝ) 1) := hint1.add hint2
  have hint3 : IntegrableOn (fun u => ∑ j ∈ Finset.range M, ∑ k ∈ Finset.range M,
      (b j * b k) * (Real.cos (ω j * u) * Real.cos (ω k * u))) (Icc (-1 : ℝ) 1) :=
    integrable_sum_aux (Finset.range M) fun j _ =>
      integrable_sum_aux (Finset.range M) fun k _ => (hint_cc j k).const_mul (b j * b k)
  rw [integral_add hint12 hint3, integral_add hint1 hint2]
  have ht1 : ∫ _ in Icc (-1 : ℝ) 1, (1 : ℝ) = 2 := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
        intervalIntegral.integral_const, smul_eq_mul]
    norm_num
  have ht2 : ∫ u in Icc (-1 : ℝ) 1, (2 * ∑ m ∈ Finset.range M, b m * Real.cos (ω m * u)) = -2 * S := by
    rw [integral_const_mul, integral_sum_aux (Finset.range M) fun m _ => (hint_c m).const_mul (b m)]
    have : ∑ m ∈ Finset.range M, ∫ u in Icc (-1 : ℝ) 1, b m * Real.cos (ω m * u) = -S := by
      unfold S
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [integral_const_mul, integral_Icc_cos_ω]
      ring
    rw [this]; ring
  have ht3 : ∫ u in Icc (-1 : ℝ) 1,
      (∑ j ∈ Finset.range M, ∑ k ∈ Finset.range M,
        (b j * b k) * (Real.cos (ω j * u) * Real.cos (ω k * u))) = S := by
    rw [integral_sum_aux (Finset.range M) fun j _ =>
      integrable_sum_aux (Finset.range M) fun k _ => (hint_cc j k).const_mul (b j * b k)]
    unfold S
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [integral_sum_aux (Finset.range M) fun k _ => (hint_cc j k).const_mul (b j * b k)]
    have : ∑ k ∈ Finset.range M,
        ∫ u in Icc (-1 : ℝ) 1, (b j * b k) * (Real.cos (ω j * u) * Real.cos (ω k * u)) =
        ∑ k ∈ Finset.range M, if j = k then b j ^ 2 else 0 := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [integral_const_mul, integral_Icc_cos_ω_mul_cos_ω]
      split_ifs with hjk
      · subst hjk; ring
      · ring
    rw [this, Finset.sum_ite_eq (Finset.range M) _]
    simp [hj]
  rw [ht1, ht2, ht3]
  ring

/-- Inner product lower bound: `1 ≤ ∫_{-1}^1 autocorr f u * ψ u du`. -/
private lemma one_le_integral_Icc_autocorr_mul_ψ {f : ℝ → ℝ} (hf : IsUnitIntervalDensity f) :
    1 ≤ ∫ u in Icc (-1 : ℝ) 1, autocorr f u * ψ u := by
  have hhint : IntegrableOn (autocorr f) (Icc (-1 : ℝ) 1) :=
    (autocorr_integrable hf).integrableOn
  have hterm : ∀ m : ℕ,
      IntegrableOn (fun u => b m * (autocorr f u * Real.cos (ω m * u))) (Icc (-1 : ℝ) 1) := by
    intro m
    refine Integrable.const_mul ?_ (b m)
    refine ((autocorr_integrable hf).mono' ?_ ?_).integrableOn
    · exact (autocorr_integrable hf).aestronglyMeasurable.mul
        (Real.continuous_cos.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
    · refine ae_of_all _ fun u => ?_
      rw [norm_mul, Real.norm_of_nonneg (autocorr_nonneg hf u)]
      calc autocorr f u * ‖Real.cos (ω m * u)‖
          ≤ autocorr f u * 1 := by gcongr; exact autocorr_nonneg hf u; exact Real.abs_cos_le_one _
        _ = autocorr f u := mul_one _
  have hexp : ∀ u : ℝ, autocorr f u * ψ u =
      autocorr f u + ∑ m ∈ Finset.range M, b m * (autocorr f u * Real.cos (ω m * u)) := by
    intro u
    unfold ψ
    rw [mul_add, mul_one, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun m _ => by ring
  simp_rw [hexp]
  rw [integral_add hhint (integrable_sum_aux (Finset.range M) fun m _ => hterm m),
      autocorr_integral_Icc hf,
      integral_sum_aux (Finset.range M) fun m _ => hterm m]
  have hsum_nn : 0 ≤ ∑ m ∈ Finset.range M,
      ∫ u in Icc (-1 : ℝ) 1, b m * (autocorr f u * Real.cos (ω m * u)) := by
    refine Finset.sum_nonneg fun m _ => ?_
    rw [integral_const_mul]
    exact mul_nonneg (b_pos m).le (autocorr_cos_integral_Icc_nonneg hf (ω m))
  linarith

/-- Main L² lower bound for any unit-interval density `f`: `√(4/7) ≤ eLpNorm (f ⋆ f) 2`. -/
private lemma sqrt_four_sevenths_le_eLpNorm_conv {f : ℝ → ℝ} (hf : IsUnitIntervalDensity f) :
    ENNReal.ofReal (Real.sqrt (4 / 7)) ≤ eLpNorm (f ⋆ f) 2 := by
  have hgint : Integrable (f ⋆ f) := hf.1.integrable_convolution _ hf.1
  have hgnn : ∀ x, 0 ≤ (f ⋆ f) x := fun x => by
    simp only [convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
    exact integral_nonneg fun t => mul_nonneg (hf.2.1 _) (hf.2.1 _)
  have h2 := eLpNorm_nnreal_pow_eq_lintegral (f := f ⋆ f) (μ := volume) (p := 2) two_ne_zero
    hgint.aestronglyMeasurable
  norm_num at h2
  have hnorm_eq : (∫⁻ x, ‖(f ⋆ f) x‖ₑ ^ 2) = ∫⁻ u, ENNReal.ofReal (autocorr f u) ^ 2 := by
    rw [← lintegral_conv_sq_eq_autocorr_sq hf]
    refine lintegral_congr fun x => ?_
    rw [Real.eNorm_eq_ofReal (hgnn x)]
  by_cases htop : (∫⁻ u, ENNReal.ofReal (autocorr f u) ^ 2) = ⊤
  · have heq : eLpNorm (f ⋆ f) 2 ^ 2 = ⊤ := by rw [h2, hnorm_eq, htop]
    have hinf : eLpNorm (f ⋆ f) 2 = ⊤ := by
      by_contra hne
      have : eLpNorm (f ⋆ f) 2 ^ 2 ≠ ⊤ := ENNReal.pow_ne_top hne
      exact this heq
    rw [hinf]
    exact le_top
  have hsq_int : Integrable (fun u => autocorr f u ^ 2) := by
    have hmeas : AEStronglyMeasurable (fun u => autocorr f u ^ 2) volume :=
      (autocorr_integrable hf).aestronglyMeasurable.pow 2
    refine ⟨hmeas, ?_⟩
    rw [HasFiniteIntegral]
    have hlt : (∫⁻ u, ENNReal.ofReal (autocorr f u) ^ 2) < ⊤ := lt_top_iff_ne_top.mpr htop
    refine lt_of_le_of_lt (le_of_eq ?_) hlt
    refine lintegral_congr fun u => ?_
    rw [Real.eNorm_eq_ofReal (sq_nonneg _), ENNReal.ofReal_pow (autocorr_nonneg hf u)]
  have hsq_val : (∫⁻ u, ENNReal.ofReal (autocorr f u) ^ 2) =
      ENNReal.ofReal (∫ u in Icc (-1 : ℝ) 1, autocorr f u ^ 2) := by
    have hsupp : (∫ u in Icc (-1 : ℝ) 1, autocorr f u ^ 2) = ∫ u, autocorr f u ^ 2 := by
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun u hu => ?_
      have h0 : autocorr f u = 0 := by
        by_contra hne
        exact hu (autocorr_support hf hne)
      simp [h0]
    rw [hsupp, ofReal_integral_eq_lintegral_ofReal hsq_int (ae_of_all _ fun u => sq_nonneg _)]
    refine lintegral_congr fun u => ?_
    rw [ENNReal.ofReal_pow (autocorr_nonneg hf u)]
  set lam : ℝ := 1 / (2 - S)
  have h2S_pos : 0 < 2 - S := by linarith [S_lt_two]
  have hlam_pos : 0 < lam := div_pos one_pos h2S_pos
  have hint_h2 : IntegrableOn (fun u => autocorr f u ^ 2) (Icc (-1 : ℝ) 1) := hsq_int.integrableOn
  have hint_ψ2 : IntegrableOn (fun u => ψ u ^ 2) (Icc (-1 : ℝ) 1) :=
    (ψ_continuous.pow 2).continuousOn.integrableOn_compact isCompact_Icc
  have hint_hψ : IntegrableOn (fun u => autocorr f u * ψ u) (Icc (-1 : ℝ) 1) := by
    have hbdd : ∃ C, ∀ u ∈ Icc (-1 : ℝ) 1, ‖ψ u‖ ≤ C :=
      isCompact_Icc.exists_bound_of_continuousOn ψ_continuous.continuousOn
    rcases hbdd with ⟨C, hC⟩
    exact (autocorr_integrable hf).integrableOn.mul_bdd
      ψ_continuous.aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Icc hC)
  have hint_sub : IntegrableOn (fun u => autocorr f u ^ 2 - 2 * lam * (autocorr f u * ψ u))
      (Icc (-1 : ℝ) 1) :=
    hint_h2.sub (hint_hψ.const_mul (2 * lam))
  have hcs : 0 ≤ ∫ u in Icc (-1 : ℝ) 1, (autocorr f u - lam * ψ u) ^ 2 :=
    setIntegral_nonneg measurableSet_Icc fun u _ => sq_nonneg _
  have hexp : ∀ u : ℝ, (autocorr f u - lam * ψ u) ^ 2 =
      (autocorr f u ^ 2 - (2 * lam) * (autocorr f u * ψ u)) + lam ^ 2 * ψ u ^ 2 := fun u => by ring
  simp_rw [hexp] at hcs
  rw [integral_add hint_sub (hint_ψ2.const_mul (lam ^ 2)),
      integral_sub hint_h2 (hint_hψ.const_mul (2 * lam)),
      integral_const_mul, integral_const_mul, integral_Icc_ψ_sq] at hcs
  have hinner : 1 ≤ ∫ u in Icc (-1 : ℝ) 1, autocorr f u * ψ u :=
    one_le_integral_Icc_autocorr_mul_ψ hf
  have hbound_real : (4 / 7 : ℝ) ≤ ∫ u in Icc (-1 : ℝ) 1, autocorr f u ^ 2 := by
    have h1 : lam ≤ ∫ u in Icc (-1 : ℝ) 1, autocorr f u ^ 2 := by
      have hlam_sq : lam ^ 2 * (2 - S) = lam := by
        unfold lam
        field_simp [h2S_pos.ne']
      nlinarith
    have h2 : (4 / 7 : ℝ) ≤ lam := by
      unfold lam
      rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 7) h2S_pos]
      linarith [S_ge_quarter]
    linarith
  have hsq_le : ENNReal.ofReal (Real.sqrt (4 / 7)) ^ 2 ≤ eLpNorm (f ⋆ f) 2 ^ 2 := by
    rw [h2, hnorm_eq, hsq_val, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _),
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 4 / 7)]
    exact ENNReal.ofReal_le_ofReal hbound_real
  by_contra hlt
  push Not at hlt
  have hsq_lt : eLpNorm (f ⋆ f) 2 ^ 2 < ENNReal.ofReal (Real.sqrt (4 / 7)) ^ 2 := by
    rw [sq, sq]
    exact ENNReal.mul_lt_mul hlt hlt
  exact not_lt_of_ge hsq_le hsq_lt

end C2LowerProof

namespace variants

/-- Lower bound for $c(2)$ from Green's first paper ([Gr01]); the constant is `sqrt(4/7)` (about 0.7559). -/
theorem c_2_lower : ENNReal.ofReal (Real.sqrt (4 / 7)) ≤ c 2 := by
  refine le_sInf ?_
  rintro _ ⟨f, hf, rfl⟩
  exact C2LowerProof.sqrt_four_sevenths_le_eLpNorm_conv hf

end variants

end Green35
