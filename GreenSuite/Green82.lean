module

public import Mathlib

@[expose] public section

open Filter Real Set MeasureTheory
open scoped Finset

namespace Green82

/-! ### Helper lemmas for cardinality and Dirichlet kernel -/

private lemma ncard_le_of_forall_finset_card_le {α : Type*} {S : Set α} {B : ℕ}
    (hB : ∀ F : Finset α, (↑F : Set α) ⊆ S → F.card ≤ B) :
    S.Finite ∧ S.ncard ≤ B := by
  have hfin : S.Finite := by
    by_contra hinf
    obtain ⟨F, hFS, hFcard⟩ := Set.Infinite.exists_subset_card_eq hinf (B + 1)
    have := hB F hFS
    omega
  refine ⟨hfin, ?_⟩
  rw [← hfin.coe_toFinset, Set.ncard_coe_finset]
  exact hB hfin.toFinset (by simp)

private lemma finset_prod_le_prod_of_nonneg {ι : Type*} {s : Finset ι} {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hga : f a ≤ g a := hfg a (Finset.mem_insert_self a s)
    have hps : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have hih := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      (fun i hi => hfg i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul hga hih hps (le_trans hfa hga)

private noncomputable def dirichletCos (n : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), Real.cos ((k : ℝ) * x)

private lemma dirichletCos_eq_sin_div (n : ℕ) {x : ℝ} (hsin : Real.sin (x / 2) ≠ 0) :
    dirichletCos n x = 1 / 2 + Real.sin (((n : ℝ) + 1 / 2) * x) / (2 * Real.sin (x / 2)) := by
  induction n with
  | zero =>
    simp [dirichletCos]
    field_simp [hsin]
    ring
  | succ n ih =>
    rw [dirichletCos, Finset.sum_range_succ, ← dirichletCos, ih]
    have htrig : Real.sin (((n + 1 : ℕ) + 1 / 2 : ℝ) * x) -
        Real.sin (((n : ℝ) + 1 / 2) * x) =
        2 * Real.cos (((n + 1 : ℕ) : ℝ) * x) * Real.sin (x / 2) := by
      have h1 : (((n + 1 : ℕ) + 1 / 2 : ℝ) * x) = ((n + 1 : ℕ) : ℝ) * x + x / 2 := by
        push_cast; ring
      have h2 : (((n : ℝ) + 1 / 2) * x) = ((n + 1 : ℕ) : ℝ) * x - x / 2 := by
        push_cast; ring
      rw [h1, h2, Real.sin_add, Real.sin_sub]
      ring
    have h3 : (Real.sin (((n + 1 : ℕ) + 1 / 2 : ℝ) * x) -
        Real.sin (((n : ℝ) + 1 / 2) * x)) / (2 * Real.sin (x / 2)) =
        Real.cos (((n + 1 : ℕ) : ℝ) * x) := by
      rw [htrig]
      field_simp [hsin]
    linarith [sub_div (Real.sin (((n + 1 : ℕ) + 1 / 2 : ℝ) * x))
      (Real.sin (((n : ℝ) + 1 / 2) * x)) (2 * Real.sin (x / 2))]

/-! ### Module 1: Iterated Rolle / MVT and Short-Interval Zero Bound -/

private lemma exists_finset_deriv_zeros_of_zeros {f : ℝ → ℝ} {a b : ℝ} {ℓ : ℕ}
    (hf : Differentiable ℝ f)
    {S : Finset ℝ} (hS : (↑S : Set ℝ) ⊆ Icc a b) (hcard : S.card = ℓ + 1)
    (hzero : ∀ x ∈ S, f x = 0) :
    ∃ T : Finset ℝ, (↑T : Set ℝ) ⊆ Icc a b ∧ T.card = ℓ ∧ ∀ x ∈ T, deriv f x = 0 := by
  let L := S.sort (· ≤ ·)
  have hLlen : L.length = ℓ + 1 := by simp [L, hcard]
  have hLsorted : L.Pairwise (· < ·) := by
    have hnd : L.Pairwise (· ≠ ·) := S.sort_nodup (· ≤ ·)
    have hle : L.Pairwise (· ≤ ·) := S.pairwise_sort (· ≤ ·)
    exact (List.Pairwise.and hle hnd).imp (fun h => lt_of_le_of_ne h.1 h.2)
  have hLmem : ∀ i (hi : i < L.length), L[i] ∈ S := by
    intro i hi
    exact (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hi)
  have hex : ∀ i : Fin ℓ, ∃ c ∈ Ioo L[i.val] L[i.val + 1], deriv f c = 0 := by
    intro i
    have hi1 : i.val < L.length := by omega
    have hi2 : i.val + 1 < L.length := by omega
    have hlt : L[i.val] < L[i.val + 1] := by
      rw [List.pairwise_iff_getElem] at hLsorted
      exact hLsorted i.val (i.val + 1) hi1 hi2 (by omega)
    have hf0 : f L[i.val] = f L[i.val + 1] := by
      rw [hzero _ (hLmem _ hi1), hzero _ (hLmem _ hi2)]
    exact exists_deriv_eq_zero hlt hf.continuous.continuousOn hf0
  choose c hc_mem hc_zero using hex
  refine ⟨Finset.univ.image c, ?_, ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
    have hi1 : i.val < L.length := by omega
    have hi2 : i.val + 1 < L.length := by omega
    have h1 := hS (hLmem _ hi1)
    have h2 := hS (hLmem _ hi2)
    have hci := hc_mem i
    exact ⟨le_trans h1.1 (le_of_lt hci.1), le_trans (le_of_lt hci.2) h2.2⟩
  · rw [Finset.card_image_of_injective _ (fun i j hij => by
      by_contra hne
      wlog hlt : i < j generalizing i j
      · exact this j i hij.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))
      have hi2 : i.val + 1 < L.length := by omega
      have hj1 : j.val < L.length := by omega
      have hle : L[i.val + 1] ≤ L[j.val] := by
        by_cases heq : i.val + 1 = j.val
        · simp [heq]
        · rw [List.pairwise_iff_getElem] at hLsorted
          exact le_of_lt (hLsorted (i.val + 1) j.val hi2 hj1 (by omega))
      have hci := (hc_mem i).2
      have hcj := (hc_mem j).1
      linarith)]
    simp
  · intro x hx
    rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
    exact hc_zero i

private lemma abs_le_of_zeros_in_Icc {f : ℝ → ℝ} {a b M : ℝ} {ℓ : ℕ}
    (hf : ContDiff ℝ ℓ f) (hM : 0 ≤ M)
    (hderiv : ∀ y ∈ Icc a b, |iteratedDeriv ℓ f y| ≤ M)
    {S : Finset ℝ} (hS : (↑S : Set ℝ) ⊆ Icc a b) (hcard : ℓ ≤ S.card)
    (hzero : ∀ x ∈ S, f x = 0) :
    ∀ x ∈ Icc a b, |f x| ≤ (b - a) ^ ℓ * M := by
  induction ℓ generalizing f S with
  | zero =>
    intro x hx
    simpa using hderiv x hx
  | succ ℓ ih =>
    obtain ⟨S', hS'sub, hS'card⟩ := Finset.exists_subset_card_eq hcard
    have hS'Icc : (↑S' : Set ℝ) ⊆ Icc a b := Subset.trans (Finset.coe_subset.mpr hS'sub) hS
    have hS'zero : ∀ x ∈ S', f x = 0 := fun x hx => hzero x (hS'sub hx)
    have hfdiff : Differentiable ℝ f := hf.differentiable (by norm_cast)
    obtain ⟨T, hTsub, hTcard, hTzero⟩ :=
      exists_finset_deriv_zeros_of_zeros hfdiff hS'Icc hS'card hS'zero
    have hdf : ContDiff ℝ ℓ (deriv f) := (contDiff_succ_iff_deriv.mp hf).2.2
    have hd_bound : ∀ y ∈ Icc a b, |iteratedDeriv ℓ (deriv f) y| ≤ M := by
      intro y hy
      rw [← iteratedDeriv_succ']
      exact hderiv y hy
    have hderiv_le : ∀ y ∈ Icc a b, |deriv f y| ≤ (b - a) ^ ℓ * M :=
      ih hdf hd_bound hTsub (le_of_eq hTcard.symm) hTzero
    obtain ⟨t0, ht0⟩ := Finset.card_pos.mp (by omega : 0 < S'.card)
    have ht0Icc : t0 ∈ Icc a b := hS'Icc ht0
    intro x hx
    have hba : 0 ≤ b - a := by linarith [hx.1, hx.2]
    have hdist : |x - t0| ≤ b - a := by
      rw [abs_le]
      constructor <;> linarith [hx.1, hx.2, ht0Icc.1, ht0Icc.2]
    have hLip : |f x - f t0| ≤ ((b - a) ^ ℓ * M) * |x - t0| := by
      by_cases hxt : x = t0
      · simp [hxt]
      · have hmv : ∃ c ∈ Ioo (min x t0) (max x t0),
            deriv f c = (f (max x t0) - f (min x t0)) / (max x t0 - min x t0) :=
          exists_deriv_eq_slope f (by
            rcases lt_or_gt_of_ne hxt with h | h
            · simp [min_eq_left h.le, max_eq_right h.le, h]
            · simp [min_eq_right h.le, max_eq_left h.le, h])
            hfdiff.continuous.continuousOn hfdiff.differentiableOn
        rcases hmv with ⟨c, hc, hslope⟩
        have hcIcc : c ∈ Icc a b := by
          constructor
          · exact le_trans (le_min hx.1 ht0Icc.1) (le_of_lt hc.1)
          · exact le_trans (le_of_lt hc.2) (max_le hx.2 ht0Icc.2)
        have hpos : 0 < max x t0 - min x t0 := by
          rcases lt_or_gt_of_ne hxt with h | h
          · simp [min_eq_left h.le, max_eq_right h.le]; linarith
          · simp [min_eq_right h.le, max_eq_left h.le]; linarith
        have heq : |f x - f t0| = |deriv f c| * |x - t0| := by
          have h1 : |f x - f t0| = |f (max x t0) - f (min x t0)| := by
            rcases le_total x t0 with h | h
            · rw [max_eq_right h, min_eq_left h, abs_sub_comm]
            · rw [max_eq_left h, min_eq_right h]
          have h2 : |x - t0| = max x t0 - min x t0 := by
            rcases le_total x t0 with h | h
            · rw [max_eq_right h, min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
            · rw [max_eq_left h, min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
          rw [h1, h2, hslope, abs_div, abs_of_pos hpos, div_mul_cancel₀ _ (ne_of_gt hpos)]
        rw [heq]
        exact mul_le_mul_of_nonneg_right (hderiv_le c hcIcc) (abs_nonneg _)
    rw [hS'zero t0 ht0, sub_zero] at hLip
    calc |f x| ≤ ((b - a) ^ ℓ * M) * |x - t0| := hLip
      _ ≤ ((b - a) ^ ℓ * M) * (b - a) :=
          mul_le_mul_of_nonneg_left hdist (mul_nonneg (pow_nonneg hba _) hM)
      _ = (b - a) ^ (ℓ + 1) * M := by ring

/-! #### Fact 2.3: Elementary derivative bounds for `(sin (x / 2))⁻¹` -/

private noncomputable def invSinPoly : ℕ → Polynomial ℝ
  | 0 => 1
  | r + 1 =>
    -(1 / 2 : ℝ) •
      (Polynomial.derivative (invSinPoly r) * (1 - Polynomial.X ^ 2) +
        ((r + 1 : ℕ) : ℝ) • (invSinPoly r * Polynomial.X))

private lemma iteratedDeriv_invSinHalf (r : ℕ) :
    ∀ x ∈ Ioo (0 : ℝ) (2 * π),
      iteratedDeriv r (fun y => (Real.sin (y / 2))⁻¹) x =
        (invSinPoly r).eval (Real.cos (x / 2)) / (Real.sin (x / 2)) ^ (r + 1) := by
  induction r with
  | zero =>
    intro x _
    simp [invSinPoly]
  | succ r ih =>
    intro x hx
    rw [iteratedDeriv_succ]
    have hnhds : Ioo (0 : ℝ) (2 * π) ∈ nhds x := isOpen_Ioo.mem_nhds hx
    have heq_on : (iteratedDeriv r (fun y => (Real.sin (y / 2))⁻¹)) =ᶠ[nhds x]
        (fun y => (invSinPoly r).eval (Real.cos (y / 2)) / (Real.sin (y / 2)) ^ (r + 1)) :=
      Filter.eventuallyEq_of_mem hnhds ih
    rw [heq_on.deriv_eq]
    have hsin_pos : 0 < Real.sin (x / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [hx.1]) (by linarith [hx.2])
    have hsin_ne : Real.sin (x / 2) ≠ 0 := hsin_pos.ne'
    have hdiv : HasDerivAt (fun y : ℝ => y / 2) (1 / 2) x := by
      simpa using (hasDerivAt_id x).div_const (2 : ℝ)
    have hcos_deriv : HasDerivAt (fun y => Real.cos (y / 2)) (-(Real.sin (x / 2) / 2)) x := by
      convert hdiv.cos using 1; ring
    have hsin_deriv : HasDerivAt (fun y => Real.sin (y / 2)) (Real.cos (x / 2) / 2) x := by
      convert hdiv.sin using 1; ring
    have hnum_deriv : HasDerivAt (fun y => (invSinPoly r).eval (Real.cos (y / 2)))
        ((Polynomial.derivative (invSinPoly r)).eval (Real.cos (x / 2)) *
          (-(Real.sin (x / 2) / 2))) x := by
      simpa [Function.comp_def] using
        ((invSinPoly r).hasDerivAt (Real.cos (x / 2))).comp x hcos_deriv
    have hden_deriv : HasDerivAt (fun y => (Real.sin (y / 2)) ^ (r + 1))
        (((r + 1 : ℕ) : ℝ) * (Real.sin (x / 2)) ^ r * (Real.cos (x / 2) / 2)) x := by
      convert hsin_deriv.pow (r + 1) using 1
      simp
    have hq : HasDerivAt
        (fun y => (invSinPoly r).eval (Real.cos (y / 2)) / (Real.sin (y / 2)) ^ (r + 1))
        (((Polynomial.derivative (invSinPoly r)).eval (Real.cos (x / 2)) *
            (-(Real.sin (x / 2) / 2)) * (Real.sin (x / 2)) ^ (r + 1) -
          (invSinPoly r).eval (Real.cos (x / 2)) *
            (((r + 1 : ℕ) : ℝ) * (Real.sin (x / 2)) ^ r * (Real.cos (x / 2) / 2))) /
          ((Real.sin (x / 2)) ^ (r + 1)) ^ 2) x :=
      hnum_deriv.div hden_deriv (pow_ne_zero (r + 1) hsin_ne)
    rw [hq.deriv]
    have hsc : 1 - Real.cos (x / 2) ^ 2 = Real.sin (x / 2) ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq (x / 2)]
    simp only [invSinPoly, Polynomial.eval_smul, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_pow, Polynomial.eval_X,
      smul_eq_mul, hsc]
    field_simp [hsin_ne]
    ring

private lemma exists_bound_iteratedDeriv_invSinHalf (r : ℕ) :
    ∃ K > 0, ∀ x ∈ Ioc (0 : ℝ) π,
      |iteratedDeriv r (fun y => (Real.sin (y / 2))⁻¹) x| ≤ K / x ^ (r + 1) := by
  have hcont : Continuous (fun u : ℝ => |(invSinPoly r).eval u|) :=
    (invSinPoly r).continuous.abs
  obtain ⟨u0, _, hu0⟩ := isCompact_Icc.exists_isMaxOn (⟨0, by norm_num⟩ : (Icc (-1 : ℝ) 1).Nonempty)
    hcont.continuousOn
  let M : ℝ := |(invSinPoly r).eval u0| + 1
  have hM_pos : 0 < M := by positivity
  refine ⟨M * π ^ (r + 1), by positivity, fun x hx => ?_⟩
  have hxIoo : x ∈ Ioo (0 : ℝ) (2 * π) := ⟨hx.1, by linarith [hx.2, Real.pi_pos]⟩
  rw [iteratedDeriv_invSinHalf r x hxIoo, abs_div, abs_pow]
  have hsin_lb : x / π ≤ Real.sin (x / 2) := by
    have h1 := Real.mul_le_sin (by linarith [hx.1] : (0 : ℝ) ≤ x / 2)
      (by linarith [hx.2] : x / 2 ≤ π / 2)
    have h2 : (2 / π) * (x / 2) = x / π := by field_simp
    linarith
  have hx_pos : 0 < x := hx.1
  have hsin_pos : 0 < Real.sin (x / 2) := lt_of_lt_of_le (by positivity) hsin_lb
  have hnum_le : |(invSinPoly r).eval (Real.cos (x / 2))| ≤ M := by
    have hcos_mem : Real.cos (x / 2) ∈ Icc (-1 : ℝ) 1 :=
      ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩
    have hle : |(invSinPoly r).eval (Real.cos (x / 2))| ≤ |(invSinPoly r).eval u0| :=
      isMaxOn_iff.mp hu0 _ hcos_mem
    dsimp only [M]
    linarith
  rw [abs_of_pos hsin_pos]
  calc |(invSinPoly r).eval (Real.cos (x / 2))| / (Real.sin (x / 2)) ^ (r + 1)
      ≤ M / (x / π) ^ (r + 1) := by
        apply div_le_div₀ hM_pos.le hnum_le (by positivity)
        exact pow_le_pow_left₀ (by positivity) hsin_lb (r + 1)
    _ = M * π ^ (r + 1) / x ^ (r + 1) := by
        rw [div_pow, div_div_eq_mul_div]

/-! #### Fact 2.4: Lower bound on `|sinDeriv r (T * x)|` on short intervals -/

private noncomputable def sinDeriv (r : ℕ) : ℝ → ℝ :=
  match r % 4 with
  | 0 => Real.sin
  | 1 => Real.cos
  | 2 => -Real.sin
  | _ => -Real.cos

private lemma hasDerivAt_sinDeriv (r : ℕ) (u : ℝ) :
    HasDerivAt (sinDeriv r) (sinDeriv (r + 1) u) u := by
  have hmod : r % 4 = 0 ∨ r % 4 = 1 ∨ r % 4 = 2 ∨ r % 4 = 3 := by omega
  rcases hmod with h | h | h | h
  · have h1 : (r + 1) % 4 = 1 := by omega
    unfold sinDeriv; rw [h, h1]; exact Real.hasDerivAt_sin u
  · have h1 : (r + 1) % 4 = 2 := by omega
    unfold sinDeriv; rw [h, h1]; exact Real.hasDerivAt_cos u
  · have h1 : (r + 1) % 4 = 3 := by omega
    unfold sinDeriv; rw [h, h1]; exact (Real.hasDerivAt_sin u).neg
  · have h1 : (r + 1) % 4 = 0 := by omega
    unfold sinDeriv; rw [h, h1]
    simpa [neg_neg] using (Real.hasDerivAt_cos u).neg

private lemma iteratedDeriv_sin_mul (T : ℝ) (r : ℕ) :
    ∀ x : ℝ, iteratedDeriv r (fun y => Real.sin (T * y)) x = T ^ r * sinDeriv r (T * x) := by
  induction r with
  | zero =>
    intro x; simp [sinDeriv]
  | succ r ih =>
    intro x
    rw [iteratedDeriv_succ]
    have hfun : iteratedDeriv r (fun y => Real.sin (T * y)) =
        fun y => T ^ r * sinDeriv r (T * y) := funext ih
    rw [hfun]
    have hd : HasDerivAt (fun y => T ^ r * sinDeriv r (T * y))
        (T ^ r * (sinDeriv (r + 1) (T * x) * T)) x := by
      have h1 := (hasDerivAt_sinDeriv r (T * x)).comp x ((hasDerivAt_id x).const_mul T)
      simpa using h1.const_mul (T ^ r)
    rw [hd.deriv]
    ring

private lemma abs_sinDeriv_le_one (r : ℕ) (u : ℝ) : |sinDeriv r u| ≤ 1 := by
  have hmod : r % 4 = 0 ∨ r % 4 = 1 ∨ r % 4 = 2 ∨ r % 4 = 3 := by omega
  rcases hmod with h | h | h | h <;>
    simp [sinDeriv, h, Real.abs_sin_le_one, Real.abs_cos_le_one]

private lemma exists_abs_sin_ge_quarter_len {u v : ℝ} (huv : 0 < v - u) (hle : v - u ≤ 1) :
    ∃ t ∈ Icc u v, (v - u) / 4 ≤ |Real.sin t| := by
  let m : ℝ := (u + v) / 2
  let k : ℤ := ⌊m / π + 1 / 2⌋
  let t0 : ℝ := (k : ℝ) * π
  have hk1 : (k : ℝ) ≤ m / π + 1 / 2 := Int.floor_le _
  have hk2 : m / π + 1 / 2 < (k : ℝ) + 1 := Int.lt_floor_add_one _
  have hpi : 0 < π := Real.pi_pos
  have hmt0 : |m - t0| ≤ π / 2 := by
    rw [abs_le]
    have h1 : t0 ≤ m + π / 2 := by
      have := mul_le_mul_of_nonneg_right hk1 hpi.le
      dsimp only [t0]
      have : (m / π + 1 / 2) * π = m + π / 2 := by field_simp
      linarith
    have h2 : m - π / 2 ≤ t0 := by
      have := mul_le_mul_of_nonneg_right hk2.le hpi.le
      dsimp only [t0]
      have : (m / π + 1 / 2) * π = m + π / 2 := by field_simp
      linarith
    constructor <;> linarith
  have hsin_lb : ∀ y : ℝ, (v - u) / 2 ≤ y → y ≤ π / 2 + 1 / 2 →
      (v - u) / 4 ≤ Real.sin y := by
    intro y hy1 hy2
    have hpi3 : (3 : ℝ) < π := Real.pi_gt_three
    have hpi4 : π < (4 : ℝ) := Real.pi_lt_four
    by_cases hy : y ≤ π / 2
    · have h1 := Real.mul_le_sin (by linarith) hy
      have h2 : (v - u) / 4 ≤ (2 / π) * y := by
        rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 4)]
        have : (2 / π) * y * 4 = 8 * y / π := by ring
        rw [this, le_div_iff₀ hpi]
        nlinarith
      linarith
    · have hy' : 0 ≤ π - y := by linarith
      have hy'' : π - y ≤ π / 2 := by linarith
      have h1 := Real.mul_le_sin hy' hy''
      rw [Real.sin_pi_sub] at h1
      have hpy : (v - u) / 2 ≤ π - y := by linarith
      have h2 : (v - u) / 4 ≤ (2 / π) * (π - y) := by
        rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 4)]
        have : (2 / π) * (π - y) * 4 = 8 * (π - y) / π := by ring
        rw [this, le_div_iff₀ hpi]
        nlinarith
      linarith
  have habs_sin_int_pi : ∀ (z : ℝ) (j : ℤ), |Real.sin (z + (j : ℝ) * π)| = |Real.sin z| := by
    intro z j
    rw [Real.sin_add_int_mul_pi, abs_mul]
    have h1 : |(-1 : ℝ) ^ j| = 1 := by
      rw [abs_zpow, abs_neg, abs_one, one_zpow]
    rw [h1, one_mul]
  by_cases hm : t0 ≤ m
  · refine ⟨v, ⟨by linarith, le_rfl⟩, ?_⟩
    have hy1 : (v - u) / 2 ≤ v - t0 := by dsimp only [m] at hm; linarith
    have hy2 : v - t0 ≤ π / 2 + 1 / 2 := by
      have := (abs_le.mp hmt0).2
      dsimp only [m] at this; linarith
    have hper : |Real.sin v| = |Real.sin (v - t0)| := by
      have hv : v = (v - t0) + (k : ℝ) * π := by ring
      conv_lhs => rw [hv]
      exact habs_sin_int_pi (v - t0) k
    rw [hper, abs_of_nonneg (by linarith [hsin_lb (v - t0) hy1 hy2])]
    exact hsin_lb (v - t0) hy1 hy2
  · refine ⟨u, ⟨le_rfl, by linarith⟩, ?_⟩
    have hy1 : (v - u) / 2 ≤ t0 - u := by dsimp only [m] at hm; linarith
    have hy2 : t0 - u ≤ π / 2 + 1 / 2 := by
      have := (abs_le.mp hmt0).1
      dsimp only [m] at this; linarith
    have hper : |Real.sin u| = |Real.sin (t0 - u)| := by
      have hu : u = -(t0 - u) + (k : ℝ) * π := by ring
      conv_lhs => rw [hu]
      rw [habs_sin_int_pi, Real.sin_neg, abs_neg]
    rw [hper, abs_of_nonneg (by linarith [hsin_lb (t0 - u) hy1 hy2])]
    exact hsin_lb (t0 - u) hy1 hy2

private lemma exists_abs_sinDeriv_ge_quarter_len (r : ℕ) {u v : ℝ}
    (huv : 0 < v - u) (hle : v - u ≤ 1) :
    ∃ t ∈ Icc u v, (v - u) / 4 ≤ |sinDeriv r t| := by
  have hcos : ∀ t : ℝ, |Real.cos t| = |Real.sin (t + π / 2)| := by
    intro t; rw [Real.sin_add_pi_div_two]
  have hmod : r % 4 = 0 ∨ r % 4 = 1 ∨ r % 4 = 2 ∨ r % 4 = 3 := by omega
  rcases hmod with h | h | h | h
  · obtain ⟨t, ht, hge⟩ := exists_abs_sin_ge_quarter_len huv hle
    exact ⟨t, ht, by simpa [sinDeriv, h] using hge⟩
  · obtain ⟨t', ht', hge⟩ :=
      exists_abs_sin_ge_quarter_len (u := u + π / 2) (v := v + π / 2)
        (by linarith) (by linarith)
    refine ⟨t' - π / 2, ⟨by linarith [ht'.1], by linarith [ht'.2]⟩, ?_⟩
    simp only [sinDeriv, h, hcos, sub_add_cancel]
    linarith
  · obtain ⟨t, ht, hge⟩ := exists_abs_sin_ge_quarter_len huv hle
    exact ⟨t, ht, by simpa [sinDeriv, h] using hge⟩
  · obtain ⟨t', ht', hge⟩ :=
      exists_abs_sin_ge_quarter_len (u := u + π / 2) (v := v + π / 2)
        (by linarith) (by linarith)
    refine ⟨t' - π / 2, ⟨by linarith [ht'.1], by linarith [ht'.2]⟩, ?_⟩
    simp only [sinDeriv, h, Pi.neg_apply, abs_neg, hcos, sub_add_cancel]
    linarith

/-! #### Lemma 2.5, Lemma 2.6, and Short-Interval Zero Bound (Lemma 2.1) -/

private noncomputable def epsCos (m : ℕ) (ε : Fin (m + 1) → Bool) (x : ℝ) : ℝ :=
  ∑ k : Fin (m + 1), if ε k then Real.cos ((k.val : ℝ) * x) else 0

private lemma contDiff_dirichletCos (n : ℕ) (r : ℕ) :
    ContDiff ℝ r (dirichletCos n) := by
  unfold dirichletCos
  exact ContDiff.sum (fun k _ => Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))

private lemma iteratedDeriv_const_of_pos (c : ℝ) {r : ℕ} (hr : 1 ≤ r) (x : ℝ) :
    iteratedDeriv r (fun _ : ℝ => c) x = 0 := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  clear hr
  induction r generalizing x with
  | zero =>
    rw [iteratedDeriv_one]
    exact (hasDerivAt_const (𝕜 := ℝ) x c).deriv
  | succ r ih =>
    rw [iteratedDeriv_succ]
    have hfun : iteratedDeriv (r + 1) (fun _ : ℝ => c) = fun _ : ℝ => (0 : ℝ) := funext ih
    rw [hfun]
    exact (hasDerivAt_const (𝕜 := ℝ) x (0 : ℝ)).deriv

private lemma contDiff_iteratedDeriv_add {f : ℝ → ℝ} (k m : ℕ)
    (hf : ContDiff ℝ (k + m : ℕ) f) : ContDiff ℝ m (iteratedDeriv k f) := by
  induction k generalizing f with
  | zero => simpa using hf
  | succ k ih =>
    have hf1 : ContDiff ℝ ((k + m) + 1 : ℕ) f := by
      convert hf using 1; norm_cast; omega
    have hdf : ContDiff ℝ (k + m : ℕ) (deriv f) := (contDiff_succ_iff_deriv.mp hf1).2.2
    have h := ih hdf
    have heq : iteratedDeriv (k + 1) f = iteratedDeriv k (deriv f) :=
      iteratedDeriv_succ'
    rwa [heq]

private lemma iteratedDeriv_comp_iteratedDeriv (f : ℝ → ℝ) (m k : ℕ) (x : ℝ) :
    iteratedDeriv m (iteratedDeriv k f) x = iteratedDeriv (m + k) f x := by
  induction m generalizing x with
  | zero => simp
  | succ m ih =>
    rw [iteratedDeriv_succ]
    have hfun : iteratedDeriv m (iteratedDeriv k f) = iteratedDeriv (m + k) f := funext ih
    rw [hfun, ← iteratedDeriv_succ]
    have : m + 1 + k = m + k + 1 := by omega
    rw [this]

private lemma contDiff_epsCos (m : ℕ) (ε : Fin (m + 1) → Bool) (r : ℕ) :
    ContDiff ℝ r (epsCos m ε) := by
  unfold epsCos
  refine ContDiff.sum (fun k _ => ?_)
  by_cases h : ε k = true
  · simp only [h, ↓reduceIte]
    exact Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)
  · simp only [h]
    exact contDiff_const

private lemma abs_iteratedDeriv_cos_mul (c : ℝ) (r : ℕ) (x : ℝ) :
    |iteratedDeriv r (fun y => Real.cos (c * y)) x| ≤ |c| ^ r := by
  have h1 : ∀ y : ℝ, Real.cos (c * y) = sinDeriv 1 (c * y) := by
    intro y; simp [sinDeriv]
  have hrec : ∀ k : ℕ, ∀ y : ℝ,
      iteratedDeriv k (fun z => Real.cos (c * z)) y = c ^ k * sinDeriv (k + 1) (c * y) := by
    intro k
    induction k with
    | zero => intro y; simp [sinDeriv]
    | succ k ih =>
      intro y
      rw [iteratedDeriv_succ, show iteratedDeriv k (fun z => Real.cos (c * z)) =
        fun z => c ^ k * sinDeriv (k + 1) (c * z) from funext ih]
      have hd : HasDerivAt (fun z => c ^ k * sinDeriv (k + 1) (c * z))
          (c ^ k * (sinDeriv (k + 2) (c * y) * c)) y := by
        have hcomp := (hasDerivAt_sinDeriv (k + 1) (c * y)).comp y ((hasDerivAt_id y).const_mul c)
        simpa using hcomp.const_mul (c ^ k)
      rw [hd.deriv]; ring
  rw [hrec r x, abs_mul, abs_pow]
  calc |c| ^ r * |sinDeriv (r + 1) (c * x)|
      ≤ |c| ^ r * 1 := mul_le_mul_of_nonneg_left (abs_sinDeriv_le_one _ _) (by positivity)
    _ = |c| ^ r := mul_one _

private lemma abs_iteratedDeriv_epsCos_le (m : ℕ) (ε : Fin (m + 1) → Bool) (r : ℕ) (x : ℝ) :
    |iteratedDeriv r (epsCos m ε) x| ≤ ((m : ℝ) + 1) ^ (r + 1) := by
  have hsum : iteratedDeriv r (epsCos m ε) x =
      ∑ k : Fin (m + 1), iteratedDeriv r (fun y => if ε k then Real.cos ((k.val : ℝ) * y) else 0) x := by
    have heq_f : epsCos m ε = ∑ k : Fin (m + 1),
        (fun y : ℝ => if ε k then Real.cos ((k.val : ℝ) * y) else 0) := by
      ext y; simp [epsCos]
    rw [heq_f]
    exact iteratedDeriv_sum (I := Finset.univ)
      (f := fun (k : Fin (m + 1)) (y : ℝ) => if ε k then Real.cos ((k.val : ℝ) * y) else 0)
      (fun k _ => by
        by_cases h : ε k = true
        · have heq : (fun y : ℝ => if ε k = true then Real.cos ((k.val : ℝ) * y) else 0) =
              fun y => Real.cos ((k.val : ℝ) * y) := by ext y; simp [h]
          rw [heq]
          exact (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)).contDiffAt
        · have heq : (fun y : ℝ => if ε k = true then Real.cos ((k.val : ℝ) * y) else 0) =
              fun _ => (0 : ℝ) := by ext y; simp [h]
          rw [heq]
          exact contDiffAt_const)
  rw [hsum]
  calc |∑ k : Fin (m + 1), iteratedDeriv r
          (fun y => if ε k then Real.cos ((k.val : ℝ) * y) else 0) x|
      ≤ ∑ k : Fin (m + 1), |iteratedDeriv r
          (fun y => if ε k then Real.cos ((k.val : ℝ) * y) else 0) x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k : Fin (m + 1), ((m : ℝ) + 1) ^ r := by
        apply Finset.sum_le_sum
        intro k _
        by_cases h : ε k = true
        · have heq : (fun y => if ε k = true then Real.cos ((k.val : ℝ) * y) else 0) =
              fun y => Real.cos ((k.val : ℝ) * y) := by ext y; simp [h]
          rw [heq]
          calc |iteratedDeriv r (fun y => Real.cos ((k.val : ℝ) * y)) x|
              ≤ |(k.val : ℝ)| ^ r := abs_iteratedDeriv_cos_mul _ r x
            _ ≤ ((m : ℝ) + 1) ^ r := by
                rw [abs_of_nonneg (Nat.cast_nonneg _)]
                exact pow_le_pow_left₀ (Nat.cast_nonneg _)
                  (by exact_mod_cast (le_of_lt k.isLt)) r
        · have heq : (fun y => if ε k = true then Real.cos ((k.val : ℝ) * y) else 0) =
              fun _ => (0 : ℝ) := by ext y; simp [h]
          rw [heq]
          have h0 : iteratedDeriv r (fun _ : ℝ => (0 : ℝ)) x = 0 := by
            cases r with
            | zero => simp
            | succ r => exact iteratedDeriv_const_of_pos 0 (by omega) x
          rw [h0, abs_zero]
          positivity
    _ = ((m : ℝ) + 1) ^ (r + 1) := by
        simp [pow_succ']

private lemma exists_dirichlet_deriv_bounds (r : ℕ) (hr : 1 ≤ r) (δ : ℝ)
    (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1 / 2) :
    ∃ L ≥ 2,
      (∀ (n : ℕ), 1 ≤ n → ∀ x ∈ Icc (L / (n : ℝ)) π,
        |iteratedDeriv r (dirichletCos n) x| ≤ 3 * ((n : ℝ) + 1 / 2) ^ r / x) ∧
      (∀ (n : ℕ), 1 ≤ n → ∀ a : ℝ, L / (n : ℝ) ≤ a → a + δ / (n : ℝ) ≤ π →
        ∃ x0 ∈ Icc a (a + δ / (n : ℝ)),
          (δ / 8) * ((n : ℝ) + 1 / 2) ^ r / x0 ≤ |iteratedDeriv r (dirichletCos n) x0|) := by
  have hK : ∀ i : Fin (r + 1), ∃ K > 0, ∀ x ∈ Ioc (0 : ℝ) π,
      |iteratedDeriv i.val (fun y => (Real.sin (y / 2))⁻¹) x| ≤ K / x ^ (i.val + 1) :=
    fun i => exists_bound_iteratedDeriv_invSinHalf i.val
  choose K hK_pos hK_bound using hK
  let S_rem : ℝ := ∑ i ∈ Finset.univ.filter (fun i : Fin (r + 1) => 1 ≤ i.val),
    (r.choose i.val : ℝ) * K i
  let L : ℝ := max 2 ((16 / δ) * S_rem + 2)
  have hL2 : 2 ≤ L := le_max_left _ _
  have hL_pos : 0 < L := by linarith
  have hrem_small : ∀ (n : ℕ), 1 ≤ n → ∀ x ∈ Icc (L / (n : ℝ)) π,
      |iteratedDeriv r (dirichletCos n) x -
        ((n : ℝ) + 1 / 2) ^ r * sinDeriv r (((n : ℝ) + 1 / 2) * x) / (2 * Real.sin (x / 2))| ≤
      (δ / 32) * ((n : ℝ) + 1 / 2) ^ r / x := by
    intro n hn x hx
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hx_pos : 0 < x := lt_of_lt_of_le (by positivity) hx.1
    have hxIoo : x ∈ Ioo (0 : ℝ) (2 * π) := ⟨hx_pos, by linarith [hx.2, Real.pi_pos]⟩
    let T : ℝ := (n : ℝ) + 1 / 2
    have hT_pos : 0 < T := by positivity
    have hT_ge : (n : ℝ) ≤ T := by dsimp only [T]; linarith
    have heq_on : dirichletCos n =ᶠ[nhds x]
        fun y => 1 / 2 + (Real.sin (y / 2))⁻¹ * (Real.sin (T * y) / 2) := by
      filter_upwards [isOpen_Ioo.mem_nhds hxIoo] with y hy
      have hsin_ne : Real.sin (y / 2) ≠ 0 :=
        (Real.sin_pos_of_pos_of_lt_pi (by linarith [hy.1]) (by linarith [hy.2])).ne'
      rw [dirichletCos_eq_sin_div n hsin_ne]
      dsimp only [T]
      ring
    rw [heq_on.iteratedDeriv_eq r]
    have hB_smooth : ContDiffAt ℝ r (fun y => (Real.sin (y / 2))⁻¹) x := by
      have hsin_ne : Real.sin (x / 2) ≠ 0 :=
        (Real.sin_pos_of_pos_of_lt_pi (by linarith [hxIoo.1]) (by linarith [hxIoo.2])).ne'
      exact ((Real.contDiff_sin.comp (contDiff_id.div_const 2)).contDiffAt).inv hsin_ne
    have hA_smooth : ContDiffAt ℝ r (fun y => Real.sin (T * y) / 2) x :=
      ((Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).div_const 2).contDiffAt
    have hconst : iteratedDeriv r (fun _ : ℝ => (1 / 2 : ℝ)) x = 0 :=
      iteratedDeriv_const_of_pos (1 / 2) hr x
    have hadd : iteratedDeriv r (fun y => 1 / 2 + (Real.sin (y / 2))⁻¹ * (Real.sin (T * y) / 2)) x =
        iteratedDeriv r ((fun y => (Real.sin (y / 2))⁻¹) * (fun y => Real.sin (T * y) / 2)) x := by
      have h1 := iteratedDeriv_add (n := r) (x := x)
        (f := fun _ : ℝ => (1 / 2 : ℝ))
        (g := (fun y => (Real.sin (y / 2))⁻¹) * (fun y => Real.sin (T * y) / 2))
        contDiffAt_const (hB_smooth.mul hA_smooth)
      rw [hconst, zero_add] at h1
      exact h1
    rw [hadd, iteratedDeriv_mul hB_smooth hA_smooth]
    have hA_deriv : ∀ k : ℕ, iteratedDeriv k (fun y => Real.sin (T * y) / 2) x =
        T ^ k * sinDeriv k (T * x) / 2 := by
      intro k
      have : (fun y => Real.sin (T * y) / 2) = fun y => (1 / 2 : ℝ) * Real.sin (T * y) := by
        ext y; ring
      rw [this, iteratedDeriv_const_mul_field, iteratedDeriv_sin_mul T k x]
      ring
    rw [Finset.sum_range_succ']
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, iteratedDeriv_zero, Nat.sub_zero,
      hA_deriv r]
    have hmain_cancel :
        (∑ k ∈ Finset.range r, ↑(r.choose (k + 1)) *
            iteratedDeriv (k + 1) (fun y => (Real.sin (y / 2))⁻¹) x *
            iteratedDeriv (r - (k + 1)) (fun y => Real.sin (T * y) / 2) x) +
          (Real.sin (x / 2))⁻¹ * (T ^ r * sinDeriv r (T * x) / 2) -
        T ^ r * sinDeriv r (T * x) / (2 * Real.sin (x / 2)) =
        ∑ k ∈ Finset.range r, ↑(r.choose (k + 1)) *
            iteratedDeriv (k + 1) (fun y => (Real.sin (y / 2))⁻¹) x *
            iteratedDeriv (r - (k + 1)) (fun y => Real.sin (T * y) / 2) x := by
      ring
    rw [hmain_cancel]
    have hTx : L ≤ T * x := by
      calc L = (n : ℝ) * (L / (n : ℝ)) := by field_simp
        _ ≤ T * x := mul_le_mul hT_ge hx.1 (by positivity) hT_pos.le
    have hTx_ge1 : 1 ≤ T * x := by linarith
    calc |∑ k ∈ Finset.range r, ↑(r.choose (k + 1)) *
            iteratedDeriv (k + 1) (fun y => (Real.sin (y / 2))⁻¹) x *
            iteratedDeriv (r - (k + 1)) (fun y => Real.sin (T * y) / 2) x|
        ≤ ∑ k ∈ Finset.range r, |↑(r.choose (k + 1)) *
            iteratedDeriv (k + 1) (fun y => (Real.sin (y / 2))⁻¹) x *
            iteratedDeriv (r - (k + 1)) (fun y => Real.sin (T * y) / 2) x| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin (r + 1) => 1 ≤ i.val),
            ((r.choose i.val : ℝ) * K i / (2 * L)) * (T ^ r / x) := by
          have hbij : ∑ k ∈ Finset.range r, |↑(r.choose (k + 1)) *
              iteratedDeriv (k + 1) (fun y => (Real.sin (y / 2))⁻¹) x *
              iteratedDeriv (r - (k + 1)) (fun y => Real.sin (T * y) / 2) x| =
              ∑ i ∈ Finset.univ.filter (fun i : Fin (r + 1) => 1 ≤ i.val),
                |↑(r.choose i.val) *
                  iteratedDeriv i.val (fun y => (Real.sin (y / 2))⁻¹) x *
                  iteratedDeriv (r - i.val) (fun y => Real.sin (T * y) / 2) x| := by
            refine Finset.sum_bij (fun k hk => ⟨k + 1, by
                have := Finset.mem_range.mp hk; omega⟩) ?_ ?_ ?_ ?_
            · intro k _; simp
            · intro a _ b _ h; exact Nat.succ.inj (congrArg Fin.val h)
            · intro i hi
              have hi1 : 1 ≤ i.val := (Finset.mem_filter.mp hi).2
              exact ⟨i.val - 1, Finset.mem_range.mpr (by omega), Fin.ext (by dsimp; omega)⟩
            · intro k _; rfl
          rw [hbij]
          apply Finset.sum_le_sum
          intro i hi
          have hi1 : 1 ≤ i.val := (Finset.mem_filter.mp hi).2
          have hir : i.val ≤ r := by omega
          have hKi_pos : 0 < K i := hK_pos i
          rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), hA_deriv (r - i.val)]
          have hBi := hK_bound i x ⟨hx_pos, hx.2⟩
          have hAi : |T ^ (r - i.val) * sinDeriv (r - i.val) (T * x) / 2| ≤ T ^ (r - i.val) / 2 := by
            rw [abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2), abs_mul, abs_of_pos (pow_pos hT_pos _)]
            have := abs_sinDeriv_le_one (r - i.val) (T * x)
            have hTpow : 0 ≤ T ^ (r - i.val) := by positivity
            nlinarith
          have hpow_split : T ^ (r - i.val) / x ^ (i.val + 1) = (T ^ r / x) / (T * x) ^ i.val := by
            have hTr : T ^ (r - i.val) * T ^ i.val = T ^ r := by
              rw [← pow_add, Nat.sub_add_cancel hir]
            have hxi : x * x ^ i.val = x ^ (i.val + 1) := by rw [pow_succ']
            rw [mul_pow, div_div, div_eq_div_iff (pow_ne_zero _ hx_pos.ne') (by positivity)]
            calc T ^ (r - i.val) * (x * (T ^ i.val * x ^ i.val))
                = (T ^ (r - i.val) * T ^ i.val) * (x * x ^ i.val) := by ring
              _ = T ^ r * x ^ (i.val + 1) := by rw [hTr, hxi]
          have hTxi_ge : L ≤ (T * x) ^ i.val := by
            calc L = L ^ 1 := (pow_one L).symm
              _ ≤ (T * x) ^ 1 := by rw [pow_one, pow_one]; exact hTx
              _ ≤ (T * x) ^ i.val := pow_le_pow_right₀ hTx_ge1 hi1
          calc (r.choose i.val : ℝ) * |iteratedDeriv i.val (fun y => (Real.sin (y / 2))⁻¹) x| *
                |T ^ (r - i.val) * sinDeriv (r - i.val) (T * x) / 2|
              ≤ (r.choose i.val : ℝ) * (K i / x ^ (i.val + 1)) * (T ^ (r - i.val) / 2) := by
                gcongr
            _ = (r.choose i.val : ℝ) * K i / 2 * (T ^ (r - i.val) / x ^ (i.val + 1)) := by ring
            _ = (r.choose i.val : ℝ) * K i / 2 * ((T ^ r / x) / (T * x) ^ i.val) := by rw [hpow_split]
            _ ≤ (r.choose i.val : ℝ) * K i / 2 * ((T ^ r / x) / L) := by
                gcongr
            _ = ((r.choose i.val : ℝ) * K i / (2 * L)) * (T ^ r / x) := by ring
      _ = (S_rem / (2 * L)) * (T ^ r / x) := by
          rw [← Finset.sum_mul]
          congr 1
          dsimp only [S_rem]
          rw [Finset.sum_div]
      _ ≤ (δ / 32) * (T ^ r / x) := by
          have hS_nonneg : 0 ≤ S_rem :=
            Finset.sum_nonneg (fun i _ => mul_nonneg (Nat.cast_nonneg _) (hK_pos i).le)
          have hL_ge : (16 / δ) * S_rem ≤ L := by
            have := le_max_right (2 : ℝ) ((16 / δ) * S_rem + 2)
            linarith
          have hcoef : S_rem / (2 * L) ≤ δ / 32 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]
            have h1 := mul_le_mul_of_nonneg_left hL_ge hδ_pos.le
            have h2 : δ * ((16 / δ) * S_rem) = 16 * S_rem := by field_simp
            linarith
          exact mul_le_mul_of_nonneg_right hcoef (by positivity)
      _ = (δ / 32) * T ^ r / x := by ring
  refine ⟨L, hL2, ?_, ?_⟩
  · intro n hn x hx
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hx_pos : 0 < x := lt_of_lt_of_le (by positivity) hx.1
    have hrem := hrem_small n hn x hx
    have hsin_lb : x / π ≤ Real.sin (x / 2) := by
      have h1 := Real.mul_le_sin (x := x / 2) (by linarith) (by linarith [hx.2])
      have h2 : (2 / π) * (x / 2) = x / π := by field_simp
      linarith
    have hsin_pos : 0 < Real.sin (x / 2) := lt_of_lt_of_le (by positivity) hsin_lb
    have hmain : |((n : ℝ) + 1 / 2) ^ r * sinDeriv r (((n : ℝ) + 1 / 2) * x) /
        (2 * Real.sin (x / 2))| ≤ (π / 2) * ((n : ℝ) + 1 / 2) ^ r / x := by
      rw [abs_div, abs_of_pos (by positivity : 0 < 2 * Real.sin (x / 2)),
        abs_mul, abs_of_pos (by positivity : 0 < ((n : ℝ) + 1 / 2) ^ r)]
      calc ((n : ℝ) + 1 / 2) ^ r * |sinDeriv r (((n : ℝ) + 1 / 2) * x)| / (2 * Real.sin (x / 2))
          ≤ ((n : ℝ) + 1 / 2) ^ r * 1 / (2 * (x / π)) := by
            apply div_le_div₀ (by positivity)
              (mul_le_mul_of_nonneg_left (abs_sinDeriv_le_one _ _) (by positivity))
              (by positivity)
              (by linarith)
        _ = (π / 2) * ((n : ℝ) + 1 / 2) ^ r / x := by field_simp
    have htri := abs_sub_abs_le_abs_sub (iteratedDeriv r (dirichletCos n) x)
      (((n : ℝ) + 1 / 2) ^ r * sinDeriv r (((n : ℝ) + 1 / 2) * x) / (2 * Real.sin (x / 2)))
    have hpi4 : π < 4 := Real.pi_lt_four
    have hTpos : 0 < ((n : ℝ) + 1 / 2) ^ r / x := by positivity
    have hcoef : π / 2 + δ / 32 ≤ 3 := by linarith
    have hcomb : (π / 2) * ((n : ℝ) + 1 / 2) ^ r / x + (δ / 32) * ((n : ℝ) + 1 / 2) ^ r / x ≤
        3 * ((n : ℝ) + 1 / 2) ^ r / x := by
      have : (π / 2) * ((n : ℝ) + 1 / 2) ^ r / x + (δ / 32) * ((n : ℝ) + 1 / 2) ^ r / x =
          (π / 2 + δ / 32) * (((n : ℝ) + 1 / 2) ^ r / x) := by ring
      rw [this]
      calc (π / 2 + δ / 32) * (((n : ℝ) + 1 / 2) ^ r / x)
          ≤ 3 * (((n : ℝ) + 1 / 2) ^ r / x) := mul_le_mul_of_nonneg_right hcoef hTpos.le
        _ = 3 * ((n : ℝ) + 1 / 2) ^ r / x := by ring
    linarith
  · intro n hn a ha hapi
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    let T : ℝ := (n : ℝ) + 1 / 2
    have hT_pos : 0 < T := by positivity
    have hlen_pos : 0 < T * (a + δ / (n : ℝ)) - T * a := by
      have : T * (a + δ / (n : ℝ)) - T * a = T * δ / (n : ℝ) := by ring
      rw [this]; positivity
    have hlen_le1 : T * (a + δ / (n : ℝ)) - T * a ≤ 1 := by
      have h1 : T * (a + δ / (n : ℝ)) - T * a = (1 + 1 / (2 * (n : ℝ))) * δ := by
        dsimp only [T]; field_simp; ring
      rw [h1]
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have : 1 / (2 * (n : ℝ)) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith
      nlinarith
    obtain ⟨t, ht, hsin_ge⟩ := exists_abs_sinDeriv_ge_quarter_len r hlen_pos hlen_le1
    let x0 : ℝ := t / T
    have hx0_mem : x0 ∈ Icc a (a + δ / (n : ℝ)) := by
      constructor
      · rw [le_div_iff₀ hT_pos]; linarith [ht.1]
      · rw [div_le_iff₀ hT_pos]; linarith [ht.2]
    have hx0_Icc : x0 ∈ Icc (L / (n : ℝ)) π := ⟨le_trans ha hx0_mem.1, le_trans hx0_mem.2 hapi⟩
    have hx0_pos : 0 < x0 := lt_of_lt_of_le (by positivity) hx0_Icc.1
    have hTx0 : T * x0 = t := mul_div_cancel₀ t hT_pos.ne'
    have hsin_ge' : δ / 4 ≤ |sinDeriv r (T * x0)| := by
      rw [hTx0]
      have hlen_ge : δ ≤ T * (a + δ / (n : ℝ)) - T * a := by
        have h1 : T * (a + δ / (n : ℝ)) - T * a = δ + δ / (2 * (n : ℝ)) := by
          dsimp only [T]; field_simp; ring
        rw [h1]; linarith [show 0 ≤ δ / (2 * (n : ℝ)) by positivity]
      linarith
    have hsin_ub : Real.sin (x0 / 2) ≤ x0 / 2 := Real.sin_le (by linarith)
    have hsin_pos : 0 < Real.sin (x0 / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hx0_Icc.2, Real.pi_pos])
    have hmain_lb : (δ / 4) * T ^ r / x0 ≤
        |T ^ r * sinDeriv r (T * x0) / (2 * Real.sin (x0 / 2))| := by
      rw [abs_div, abs_of_pos (by positivity : 0 < 2 * Real.sin (x0 / 2)),
        abs_mul, abs_of_pos (by positivity : 0 < T ^ r)]
      calc (δ / 4) * T ^ r / x0
          = T ^ r * (δ / 4) / (2 * (x0 / 2)) := by ring
        _ ≤ T ^ r * |sinDeriv r (T * x0)| / (2 * Real.sin (x0 / 2)) := by
            apply div_le_div₀ (by positivity)
              (mul_le_mul_of_nonneg_left hsin_ge' (by positivity))
              (by positivity)
              (by linarith)
    have hrem := hrem_small n hn x0 hx0_Icc
    have htri := abs_sub_abs_le_abs_sub
      (T ^ r * sinDeriv r (T * x0) / (2 * Real.sin (x0 / 2)))
      (iteratedDeriv r (dirichletCos n) x0)
    rw [abs_sub_comm] at htri
    refine ⟨x0, hx0_mem, ?_⟩
    have hTpos : 0 ≤ T ^ r / x0 := by positivity
    have hdiff : (δ / 8) * T ^ r / x0 ≤ (δ / 4) * T ^ r / x0 - (δ / 32) * T ^ r / x0 := by
      have : (δ / 4) * T ^ r / x0 - (δ / 32) * T ^ r / x0 - (δ / 8) * T ^ r / x0 =
          (3 * δ / 32) * (T ^ r / x0) := by ring
      have : 0 ≤ (3 * δ / 32) * (T ^ r / x0) := by positivity
      linarith
    linarith

private lemma exists_short_interval_zeros_le_six :
    ∃ L ≥ 2, ∀ (n m : ℕ) (ε : Fin (m + 1) → Bool),
      1 ≤ n → m ≤ n →
      (2 : ℝ) * ((m : ℝ) + 1) ^ 6 < ((1 / 640 : ℝ) / (16 * π)) * (n : ℝ) ^ 5 →
      ∀ (a : ℝ), L / (n : ℝ) ≤ a → a + (1 / 640 : ℝ) / (n : ℝ) ≤ π →
      ∀ S : Finset ℝ,
        (↑S : Set ℝ) ⊆ Icc a (a + (1 / 640 : ℝ) / (n : ℝ)) →
        (∀ x ∈ S, dirichletCos n x - epsCos m ε x = 0) →
        S.card ≤ 6 := by
  let δ : ℝ := 1 / 640
  have hδ_pos : 0 < δ := by norm_num [δ]
  have hδ_le : δ ≤ 1 / 2 := by norm_num [δ]
  obtain ⟨L5, hL5_ge, _, hD5_lb⟩ := exists_dirichlet_deriv_bounds 5 (by omega) δ hδ_pos hδ_le
  obtain ⟨L7, hL7_ge, hD7_ub, _⟩ := exists_dirichlet_deriv_bounds 7 (by omega) δ hδ_pos hδ_le
  refine ⟨max L5 L7, le_trans hL5_ge (le_max_left _ _), fun n m ε hn hmn hgap a ha hapi S hS hzero => ?_⟩
  by_contra hgt
  push Not at hgt
  have hS7 : 7 ≤ S.card := by omega
  let f : ℝ → ℝ := fun x => dirichletCos n x - epsCos m ε x
  have hf7 : ContDiff ℝ 7 f := (contDiff_dirichletCos n 7).sub (contDiff_epsCos m ε 7)
  have hf_iter : ∀ k ≤ 5, ∃ T : Finset ℝ,
      (↑T : Set ℝ) ⊆ Icc a (a + δ / (n : ℝ)) ∧ 7 - k ≤ T.card ∧
      ∀ x ∈ T, iteratedDeriv k f x = 0 := by
    intro k hk
    induction k with
    | zero => exact ⟨S, hS, hS7, fun x hx => by simpa [f] using hzero x hx⟩
    | succ k ih =>
      obtain ⟨T, hTsub, hTcard, hTzero⟩ := ih (by omega)
      have hcard_ge : (7 - (k + 1)) + 1 ≤ T.card := by omega
      obtain ⟨T', hT'sub, hT'card⟩ := Finset.exists_subset_card_eq hcard_ge
      have hkdiff : Differentiable ℝ (iteratedDeriv k f) := by
        have hf_km : ContDiff ℝ (k + 1 : ℕ) f := hf7.of_le (by norm_cast; omega)
        exact (contDiff_iteratedDeriv_add k 1 hf_km).differentiable (by norm_cast)
      obtain ⟨U, hUsub, hUcard, hUzero⟩ := exists_finset_deriv_zeros_of_zeros hkdiff
        (Subset.trans (Finset.coe_subset.mpr hT'sub) hTsub) hT'card
        (fun x hx => hTzero x (hT'sub hx))
      exact ⟨U, hUsub, le_of_eq hUcard.symm, fun x hx => by
        rw [iteratedDeriv_succ]; exact hUzero x hx⟩
  obtain ⟨T5, hT5sub, hT5card, hT5zero⟩ := hf_iter 5 le_rfl
  have ha5 : L5 / (n : ℝ) ≤ a := le_trans (div_le_div_of_nonneg_right (le_max_left L5 L7) (by positivity)) ha
  have ha7 : L7 / (n : ℝ) ≤ a := le_trans (div_le_div_of_nonneg_right (le_max_right L5 L7) (by positivity)) ha
  obtain ⟨x0, hx0_mem, hx0_lb⟩ := hD5_lb n hn a ha5 hapi
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have ha_pos : 0 < a := lt_of_lt_of_le (by positivity) ha5
  have hx0_pos : 0 < x0 := lt_of_lt_of_le ha_pos hx0_mem.1
  have hx0_le_pi : x0 ≤ π := le_trans hx0_mem.2 hapi
  have hx0_le_2a : x0 ≤ 2 * a := by
    have hδ2 : δ ≤ 2 := by norm_num [δ]
    have h2 : δ / (n : ℝ) ≤ a := by
      calc δ / (n : ℝ) ≤ 2 / (n : ℝ) := by gcongr
        _ ≤ L5 / (n : ℝ) := by gcongr
        _ ≤ a := ha5
    linarith [hx0_mem.2]
  let T : ℝ := (n : ℝ) + 1 / 2
  have hT_pos : 0 < T := by positivity
  let M7 : ℝ := 6 * T ^ 7 / x0 + ((m : ℝ) + 1) ^ 8
  have hM7_nonneg : 0 ≤ M7 := by positivity
  have hf7_bound : ∀ y ∈ Icc a (a + δ / (n : ℝ)), |iteratedDeriv 2 (iteratedDeriv 5 f) y| ≤ M7 := by
    intro y hy
    rw [iteratedDeriv_comp_iteratedDeriv]
    have hyIcc : y ∈ Icc (L7 / (n : ℝ)) π := ⟨le_trans ha7 hy.1, le_trans hy.2 hapi⟩
    have hy_pos : 0 < y := lt_of_lt_of_le ha_pos hy.1
    have hD7 := hD7_ub n hn y hyIcc
    have hg7 := abs_iteratedDeriv_epsCos_le m ε 7 y
    have hsub : iteratedDeriv (2 + 5) f y =
        iteratedDeriv 7 (dirichletCos n) y - iteratedDeriv 7 (epsCos m ε) y := by
      exact iteratedDeriv_sub (contDiff_dirichletCos n 7).contDiffAt
        (contDiff_epsCos m ε 7).contDiffAt
    rw [hsub]
    have h3le6 : 3 * T ^ 7 / y ≤ 6 * T ^ 7 / x0 := by
      rw [div_le_div_iff₀ hy_pos hx0_pos]
      have : x0 ≤ 2 * y := le_trans hx0_le_2a (by linarith [hy.1])
      nlinarith [pow_pos hT_pos 7]
    calc |iteratedDeriv 7 (dirichletCos n) y - iteratedDeriv 7 (epsCos m ε) y|
        ≤ |iteratedDeriv 7 (dirichletCos n) y| + |iteratedDeriv 7 (epsCos m ε) y| := abs_sub _ _
      _ ≤ 3 * T ^ 7 / y + ((m : ℝ) + 1) ^ 8 := add_le_add hD7 hg7
      _ ≤ 6 * T ^ 7 / x0 + ((m : ℝ) + 1) ^ 8 := by linarith
  have hf5_cont : ContDiff ℝ 2 (iteratedDeriv 5 f) :=
    contDiff_iteratedDeriv_add 5 2 hf7
  have hf5_x0 : |iteratedDeriv 5 f x0| ≤ (δ / (n : ℝ)) ^ 2 * M7 := by
    have := abs_le_of_zeros_in_Icc hf5_cont hM7_nonneg hf7_bound hT5sub hT5card hT5zero x0 hx0_mem
    simpa [add_sub_cancel_left] using this
  have hf5_sub : iteratedDeriv 5 f x0 =
      iteratedDeriv 5 (dirichletCos n) x0 - iteratedDeriv 5 (epsCos m ε) x0 :=
    iteratedDeriv_sub (contDiff_dirichletCos n 5).contDiffAt (contDiff_epsCos m ε 5).contDiffAt
  have hg5 : |iteratedDeriv 5 (epsCos m ε) x0| ≤ ((m : ℝ) + 1) ^ 6 :=
    abs_iteratedDeriv_epsCos_le m ε 5 x0
  have htri : |iteratedDeriv 5 (dirichletCos n) x0| - |iteratedDeriv 5 (epsCos m ε) x0| ≤
      |iteratedDeriv 5 f x0| := by
    rw [hf5_sub]
    exact abs_sub_abs_le_abs_sub _ _
  have hT_le_2n : T ≤ 2 * (n : ℝ) := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    dsimp only [T]; linarith
  have hterm1 : (δ / (n : ℝ)) ^ 2 * (6 * T ^ 7 / x0) ≤ (δ / 16) * T ^ 5 / x0 := by
    have hTsq : T ^ 2 ≤ 4 * (n : ℝ) ^ 2 := by nlinarith
    have hcoef : 24 * δ ^ 2 ≤ δ / 16 := by norm_num [δ]
    calc (δ / (n : ℝ)) ^ 2 * (6 * T ^ 7 / x0)
        = 6 * δ ^ 2 * (T ^ 2 / (n : ℝ) ^ 2) * (T ^ 5 / x0) := by ring
      _ ≤ 6 * δ ^ 2 * 4 * (T ^ 5 / x0) := by
          have hrat : T ^ 2 / (n : ℝ) ^ 2 ≤ 4 := by rw [div_le_iff₀ (by positivity)]; linarith
          have h6d : 0 ≤ 6 * δ ^ 2 := by positivity
          have hT5 : 0 ≤ T ^ 5 / x0 := by positivity
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrat h6d) hT5
      _ = 24 * δ ^ 2 * (T ^ 5 / x0) := by ring
      _ ≤ (δ / 16) * (T ^ 5 / x0) := mul_le_mul_of_nonneg_right hcoef (by positivity)
      _ = (δ / 16) * T ^ 5 / x0 := by ring
  have hterm2 : (δ / (n : ℝ)) ^ 2 * ((m : ℝ) + 1) ^ 8 ≤ ((m : ℝ) + 1) ^ 6 := by
    have hm1 : (m : ℝ) + 1 ≤ 2 * (n : ℝ) := by
      have : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have hsq : ((m : ℝ) + 1) ^ 2 ≤ 4 * (n : ℝ) ^ 2 := by nlinarith
    have hrat : (δ / (n : ℝ)) ^ 2 * ((m : ℝ) + 1) ^ 2 ≤ 1 := by
      have : (δ / (n : ℝ)) ^ 2 * ((m : ℝ) + 1) ^ 2 = δ ^ 2 * (((m : ℝ) + 1) ^ 2 / (n : ℝ) ^ 2) := by
        ring
      rw [this]
      have h1 : ((m : ℝ) + 1) ^ 2 / (n : ℝ) ^ 2 ≤ 4 := by
        rw [div_le_iff₀ (by positivity)]; linarith
      have h2 : δ ^ 2 * 4 ≤ 1 := by norm_num [δ]
      have h3 : 0 ≤ δ ^ 2 := by positivity
      calc δ ^ 2 * (((m : ℝ) + 1) ^ 2 / (n : ℝ) ^ 2)
          ≤ δ ^ 2 * 4 := mul_le_mul_of_nonneg_left h1 h3
        _ ≤ 1 := h2
    have hsplit : (δ / (n : ℝ)) ^ 2 * ((m : ℝ) + 1) ^ 8 =
        ((δ / (n : ℝ)) ^ 2 * ((m : ℝ) + 1) ^ 2) * ((m : ℝ) + 1) ^ 6 := by ring
    rw [hsplit]
    calc ((δ / (n : ℝ)) ^ 2 * ((m : ℝ) + 1) ^ 2) * ((m : ℝ) + 1) ^ 6
        ≤ 1 * ((m : ℝ) + 1) ^ 6 := mul_le_mul_of_nonneg_right hrat (by positivity)
      _ = ((m : ℝ) + 1) ^ 6 := one_mul _
  have hmain_lb : (δ / (16 * π)) * (n : ℝ) ^ 5 ≤ (δ / 16) * T ^ 5 / x0 := by
    have hn5 : (n : ℝ) ^ 5 ≤ T ^ 5 := pow_le_pow_left₀ hn_pos.le (by dsimp only [T]; linarith) 5
    have h1 : (δ / (16 * π)) * (n : ℝ) ^ 5 = (δ / 16) * (n : ℝ) ^ 5 / π := by ring
    rw [h1]
    exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hn5 (by positivity)) hx0_pos hx0_le_pi
  have hM7_exp : (δ / (n : ℝ)) ^ 2 * M7 =
      (δ / (n : ℝ)) ^ 2 * (6 * T ^ 7 / x0) + (δ / (n : ℝ)) ^ 2 * ((m : ℝ) + 1) ^ 8 := by
    dsimp only [M7]; ring
  have hfinal : (δ / 16) * T ^ 5 / x0 ≤ 2 * ((m : ℝ) + 1) ^ 6 := by
    have hhalf : (δ / 8) * T ^ 5 / x0 - (δ / 16) * T ^ 5 / x0 = (δ / 16) * T ^ 5 / x0 := by ring
    linarith only [hx0_lb, hg5, htri, hf5_x0, hM7_exp, hterm1, hterm2, hhalf]
  linarith only [hmain_lb, hfinal, hgap]

/-! ### Module 2: Near-Zero Bound via Maximum Modulus Principle -/

private lemma complex_factor_zeros {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    (S : Finset ℝ) (hzero : ∀ x ∈ S, F (x : ℂ) = 0) :
    ∃ G : ℂ → ℂ, Differentiable ℂ G ∧
      ∀ z : ℂ, F z = (∏ x ∈ S, (z - (x : ℂ))) * G z := by
  classical
  induction S using Finset.induction with
  | empty =>
    exact ⟨F, hF, fun z => by simp⟩
  | @insert a s ha ih =>
    obtain ⟨G0, hG0diff, hG0eq⟩ := ih (fun x hx => hzero x (Finset.mem_insert_of_mem hx))
    have hG0a : G0 (a : ℂ) = 0 := by
      have hFa := hzero a (Finset.mem_insert_self a s)
      rw [hG0eq (a : ℂ)] at hFa
      have hprod : (∏ x ∈ s, ((a : ℂ) - (x : ℂ))) ≠ 0 := by
        rw [Finset.prod_ne_zero_iff]
        intro x hx
        have hne : a ≠ x := fun h => ha (h ▸ hx)
        exact sub_ne_zero.mpr (by exact_mod_cast hne)
      exact (mul_eq_zero.mp hFa).resolve_left hprod
    have hdslope_diff : Differentiable ℂ (dslope G0 (a : ℂ)) :=
      differentiableOn_univ.mp
        ((Complex.differentiableOn_dslope (isOpen_univ.mem_nhds (mem_univ _))).mpr
          hG0diff.differentiableOn)
    refine ⟨dslope G0 (a : ℂ), hdslope_diff, fun z => ?_⟩
    rw [Finset.prod_insert ha, hG0eq z]
    have hds := sub_smul_dslope G0 (a : ℂ) z
    simp only [smul_eq_mul, hG0a, sub_zero] at hds
    rw [← hds]
    ring

private lemma norm_complex_cos_le_exp (z : ℂ) : ‖Complex.cos z‖ ≤ Real.exp ‖z‖ := by
  rw [Complex.cos]
  have h1 : ‖Complex.exp (z * Complex.I)‖ ≤ Real.exp ‖z‖ := by
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    have : (z * Complex.I).re = -z.im := by simp
    rw [this]
    exact le_trans (neg_le_abs _) (Complex.abs_im_le_norm z)
  have h2 : ‖Complex.exp (-z * Complex.I)‖ ≤ Real.exp ‖z‖ := by
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    have : (-z * Complex.I).re = z.im := by simp
    rw [this]
    exact le_trans (le_abs_self _) (Complex.abs_im_le_norm z)
  calc ‖(Complex.exp (z * Complex.I) + Complex.exp (-z * Complex.I)) / 2‖
      = ‖Complex.exp (z * Complex.I) + Complex.exp (-z * Complex.I)‖ / 2 := by simp
    _ ≤ (‖Complex.exp (z * Complex.I)‖ + ‖Complex.exp (-z * Complex.I)‖) / 2 := by
        gcongr; exact norm_add_le _ _
    _ ≤ (Real.exp ‖z‖ + Real.exp ‖z‖) / 2 := by linarith
    _ = Real.exp ‖z‖ := by ring

private lemma near_zero_roots_bound {A : Finset ℕ} {n : ℕ} {L : ℝ}
    (hA_ne : A.Nonempty) (hA_sub : ∀ a ∈ A, a ≤ n) (hn : 1 ≤ n) (hL : 0 < L)
    (S : Finset ℝ) (hS_sub : (↑S : Set ℝ) ⊆ Icc 0 (L / (n : ℝ)))
    (hS_zero : ∀ x ∈ S, ∑ a ∈ A, Real.cos ((a : ℝ) * x) = 0) :
    (2 : ℝ) ^ S.card ≤ Real.exp (3 * L) := by
  let F : ℂ → ℂ := fun z => ∑ a ∈ A, Complex.cos ((a : ℂ) * z)
  have hFdiff : Differentiable ℂ F := by
    apply Differentiable.fun_sum
    intro a _
    exact Complex.differentiable_cos.comp (differentiable_id.const_mul _)
  have hFzero : ∀ x ∈ S, F (x : ℂ) = 0 := by
    intro x hx
    have h1 : F (x : ℂ) = ((∑ a ∈ A, Real.cos ((a : ℝ) * x) : ℝ) : ℂ) := by
      simp [F, Complex.ofReal_cos]
    rw [h1, hS_zero x hx, Complex.ofReal_zero]
  obtain ⟨G, hGdiff, hGeq⟩ := complex_factor_zeros hFdiff S hFzero
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  let R : ℝ := 3 * L / (n : ℝ)
  have hR_pos : 0 < R := by positivity
  have hG_sphere : ∀ z ∈ Metric.sphere (0 : ℂ) R,
      ‖G z‖ ≤ (A.card : ℝ) * Real.exp (3 * L) / (2 * L / (n : ℝ)) ^ S.card := by
    intro z hz
    rw [Metric.mem_sphere, dist_zero_right] at hz
    have hprod_lb : (2 * L / (n : ℝ)) ^ S.card ≤ ‖∏ x ∈ S, (z - (x : ℂ))‖ := by
      rw [norm_prod]
      calc (2 * L / (n : ℝ)) ^ S.card
          = ∏ _x ∈ S, (2 * L / (n : ℝ)) := (Finset.prod_const _).symm
        _ ≤ ∏ x ∈ S, ‖z - (x : ℂ)‖ := by
            apply finset_prod_le_prod_of_nonneg
            · intro _ _; positivity
            · intro x hx
              have hxIcc := hS_sub hx
              have hxn : ‖(x : ℂ)‖ ≤ L / (n : ℝ) := by
                rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hxIcc.1]
                exact hxIcc.2
              have hrev := norm_sub_norm_le z (x : ℂ)
              rw [hz] at hrev
              have : R - L / (n : ℝ) = 2 * L / (n : ℝ) := by simp [R]; ring
              linarith
    have hFz_ub : ‖F z‖ ≤ (A.card : ℝ) * Real.exp (3 * L) := by
      calc ‖F z‖ ≤ ∑ a ∈ A, ‖Complex.cos ((a : ℂ) * z)‖ := norm_sum_le _ _
        _ ≤ ∑ _a ∈ A, Real.exp (3 * L) := by
            apply Finset.sum_le_sum
            intro a ha
            calc ‖Complex.cos ((a : ℂ) * z)‖
                ≤ Real.exp ‖(a : ℂ) * z‖ := norm_complex_cos_le_exp _
              _ ≤ Real.exp (3 * L) := by
                  apply Real.exp_le_exp.mpr
                  rw [norm_mul, Complex.norm_natCast, hz]
                  have ha' : (a : ℝ) ≤ (n : ℝ) := by exact_mod_cast hA_sub a ha
                  calc (a : ℝ) * (3 * L / (n : ℝ))
                      ≤ (n : ℝ) * (3 * L / (n : ℝ)) := by gcongr
                    _ = 3 * L := by field_simp
        _ = (A.card : ℝ) * Real.exp (3 * L) := by simp
    have hden_pos : 0 < (2 * L / (n : ℝ)) ^ S.card := by positivity
    rw [le_div_iff₀ hden_pos]
    calc ‖G z‖ * (2 * L / (n : ℝ)) ^ S.card
        ≤ ‖G z‖ * ‖∏ x ∈ S, (z - (x : ℂ))‖ := by gcongr
      _ = ‖(∏ x ∈ S, (z - (x : ℂ))) * G z‖ := by rw [mul_comm, norm_mul]
      _ = ‖F z‖ := by rw [← hGeq z]
      _ ≤ (A.card : ℝ) * Real.exp (3 * L) := hFz_ub
  have hG0 : ‖G 0‖ ≤ (A.card : ℝ) * Real.exp (3 * L) / (2 * L / (n : ℝ)) ^ S.card := by
    have h0mem : (0 : ℂ) ∈ closure (Metric.closedBall (0 : ℂ) R) :=
      subset_closure (Metric.mem_closedBall_self hR_pos.le)
    exact Complex.norm_le_of_forall_mem_frontier_norm_le
      (Metric.isBounded_closedBall)
      hGdiff.diffContOnCl
      (fun z hz => hG_sphere z (Metric.frontier_closedBall_subset_sphere hz))
      h0mem
  have hF0 : ‖F 0‖ = (A.card : ℝ) := by
    have : F 0 = (A.card : ℂ) := by simp [F]
    rw [this, Complex.norm_natCast]
  have hprod0 : ‖∏ x ∈ S, ((0 : ℂ) - (x : ℂ))‖ ≤ (L / (n : ℝ)) ^ S.card := by
    rw [norm_prod]
    calc ∏ x ∈ S, ‖(0 : ℂ) - (x : ℂ)‖
        ≤ ∏ _x ∈ S, (L / (n : ℝ)) := by
          apply finset_prod_le_prod_of_nonneg
          · intro _ _; exact norm_nonneg _
          · intro x hx
            have hxIcc := hS_sub hx
            simp [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hxIcc.1, hxIcc.2]
      _ = (L / (n : ℝ)) ^ S.card := Finset.prod_const _
  have hAcard_pos : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast hA_ne.card_pos
  have hstep : (A.card : ℝ) ≤ (L / (n : ℝ)) ^ S.card *
      ((A.card : ℝ) * Real.exp (3 * L) / (2 * L / (n : ℝ)) ^ S.card) := by
    calc (A.card : ℝ) = ‖F 0‖ := hF0.symm
      _ = ‖∏ x ∈ S, ((0 : ℂ) - (x : ℂ))‖ * ‖G 0‖ := by rw [hGeq 0, norm_mul]
      _ ≤ (L / (n : ℝ)) ^ S.card *
            ((A.card : ℝ) * Real.exp (3 * L) / (2 * L / (n : ℝ)) ^ S.card) :=
          mul_le_mul hprod0 hG0 (norm_nonneg _) (by positivity)
  have hratio : (2 * L / (n : ℝ)) ^ S.card = (2 : ℝ) ^ S.card * (L / (n : ℝ)) ^ S.card := by
    rw [← mul_pow]; congr 1; ring
  have hLn_pos : 0 < (L / (n : ℝ)) ^ S.card := by positivity
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ S.card := by positivity
  rw [hratio] at hstep
  have hstep2 : (A.card : ℝ) * (2 : ℝ) ^ S.card ≤ (A.card : ℝ) * Real.exp (3 * L) := by
    have := mul_le_mul_of_nonneg_right hstep (mul_pos h2pos hLn_pos).le
    have hsimp : (L / (n : ℝ)) ^ S.card *
        ((A.card : ℝ) * Real.exp (3 * L) / ((2 : ℝ) ^ S.card * (L / (n : ℝ)) ^ S.card)) *
        ((2 : ℝ) ^ S.card * (L / (n : ℝ)) ^ S.card) =
        (A.card : ℝ) * Real.exp (3 * L) * (L / (n : ℝ)) ^ S.card := by
      field_simp
    rw [hsimp] at this
    nlinarith
  nlinarith

/-! ### Module 3: Covering `E(g)` and Bounding Zeros on `[L / n, π]` -/

private def dangerSet (m : ℕ) (ε : Fin (m + 1) → Bool) : Set ℝ :=
  {x ∈ Ioc (0 : ℝ) π | |epsCos m ε x - 1 / 2| ≤ 1 / (2 * Real.sin (x / 2))}

private lemma measurableSet_dangerSet (m : ℕ) (ε : Fin (m + 1) → Bool) :
    MeasurableSet (dangerSet m ε) := by
  change MeasurableSet (Ioc (0 : ℝ) π ∩ {x : ℝ | |epsCos m ε x - 1 / 2| ≤ 1 / (2 * Real.sin (x / 2))})
  refine MeasurableSet.inter (measurableSet_Ioc (a := (0 : ℝ)) (b := π)) ?_
  have h1 : Measurable (fun x : ℝ => |epsCos m ε x - 1 / 2|) :=
    ((contDiff_epsCos m ε 0).continuous.sub continuous_const).abs.measurable
  have h2 : Measurable (fun x : ℝ => 1 / (2 * Real.sin (x / 2))) :=
    measurable_const.div (measurable_const.mul (Real.continuous_sin.comp (continuous_id.div_const 2)).measurable)
  exact measurableSet_le h1 h2

private lemma zero_mem_dangerSet {n m : ℕ} {ε : Fin (m + 1) → Bool} {x : ℝ}
    (hx : x ∈ Ioc (0 : ℝ) π) (hzero : dirichletCos n x - epsCos m ε x = 0) :
    x ∈ dangerSet m ε := by
  refine ⟨hx, ?_⟩
  have hsin_pos : 0 < Real.sin (x / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [hx.1]) (by linarith [hx.2, Real.pi_pos])
  have hD := dirichletCos_eq_sin_div n hsin_pos.ne'
  have hge : epsCos m ε x - 1 / 2 =
      Real.sin (((n : ℝ) + 1 / 2) * x) / (2 * Real.sin (x / 2)) := by
    linarith
  rw [hge, abs_div, abs_of_pos (by positivity : 0 < 2 * Real.sin (x / 2))]
  exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (by positivity)

private noncomputable def oddSinPoly : ℕ → Polynomial ℝ
  | 0 => Polynomial.X
  | 1 => (3 : ℝ) • Polynomial.X - (4 : ℝ) • Polynomial.X ^ 3
  | k + 2 => (2 : ℝ) • (1 - (2 : ℝ) • Polynomial.X ^ 2) * oddSinPoly (k + 1) - oddSinPoly k

private lemma oddSinPoly_eval (k : ℕ) (y : ℝ) :
    (oddSinPoly k).eval (Real.sin y) = Real.sin (((2 * k + 1 : ℕ) : ℝ) * y) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 => simp [oddSinPoly]
    | 1 =>
      simp only [oddSinPoly, Polynomial.eval_sub, Polynomial.eval_smul, Polynomial.eval_pow,
        Polynomial.eval_X, smul_eq_mul]
      have h3 : (((2 * 1 + 1 : ℕ) : ℝ) * y) = 3 * y := by norm_num
      rw [h3, Real.sin_three_mul]
    | k + 2 =>
      simp only [oddSinPoly, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_smul,
        Polynomial.eval_one, Polynomial.eval_pow, Polynomial.eval_X, smul_eq_mul]
      rw [ih (k + 1) (by omega), ih k (by omega)]
      have hcos2 : 1 - 2 * Real.sin y ^ 2 = Real.cos (2 * y) := by
        rw [Real.cos_two_mul]
        linarith [Real.sin_sq_add_cos_sq y]
      rw [hcos2]
      have ha : (((2 * (k + 2) + 1 : ℕ) : ℝ) * y) = ((2 * (k + 1) + 1 : ℕ) : ℝ) * y + 2 * y := by
        push_cast; ring
      have hb : (((2 * k + 1 : ℕ) : ℝ) * y) = ((2 * (k + 1) + 1 : ℕ) : ℝ) * y - 2 * y := by
        push_cast; ring
      rw [ha, hb, Real.sin_add, Real.sin_sub]
      ring

private lemma oddSinPoly_natDegree_le (k : ℕ) : (oddSinPoly k).natDegree ≤ 2 * k + 1 := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 => simp [oddSinPoly]
    | 1 =>
      unfold oddSinPoly
      calc ((3 : ℝ) • (Polynomial.X : Polynomial ℝ) - (4 : ℝ) • Polynomial.X ^ 3).natDegree
          ≤ max ((3 : ℝ) • (Polynomial.X : Polynomial ℝ)).natDegree
              ((4 : ℝ) • (Polynomial.X : Polynomial ℝ) ^ 3).natDegree :=
            Polynomial.natDegree_sub_le _ _
        _ ≤ 3 := by
            apply max_le
            · exact le_trans (Polynomial.natDegree_smul_le _ _) (by simp)
            · exact le_trans (Polynomial.natDegree_smul_le _ _) (by simp)
    | k + 2 =>
      unfold oddSinPoly
      have h1 : ((2 : ℝ) • ((1 : Polynomial ℝ) - (2 : ℝ) • Polynomial.X ^ 2)).natDegree ≤ 2 := by
        apply le_trans (Polynomial.natDegree_smul_le _ _)
        apply le_trans (Polynomial.natDegree_sub_le _ _)
        apply max_le (by simp)
        exact le_trans (Polynomial.natDegree_smul_le _ _) (by simp)
      have h2 := ih (k + 1) (by omega)
      have h3 := ih k (by omega)
      calc ((2 : ℝ) • ((1 : Polynomial ℝ) - (2 : ℝ) • Polynomial.X ^ 2) * oddSinPoly (k + 1) -
            oddSinPoly k).natDegree
          ≤ max ((2 : ℝ) • ((1 : Polynomial ℝ) - (2 : ℝ) • Polynomial.X ^ 2) *
              oddSinPoly (k + 1)).natDegree
              (oddSinPoly k).natDegree := Polynomial.natDegree_sub_le _ _
        _ ≤ 2 * (k + 2) + 1 := by
            apply max_le
            · exact le_trans (Polynomial.natDegree_mul_le) (by omega)
            · omega

private lemma oddSinPoly_eval_zero (k : ℕ) : (oddSinPoly k).eval 0 = 0 := by
  have := oddSinPoly_eval k 0
  simpa using this

private lemma boundary_zeros_card_le (m : ℕ) (ε : Fin (m + 1) → Bool) (s : ℝ) (hs : s ≠ 0) :
    ∃ Z : Finset ℝ, Z.card ≤ 2 * m + 1 ∧
      ∀ x ∈ Icc (0 : ℝ) π, 2 * Real.sin (x / 2) * (epsCos m ε x - 1 / 2) - s = 0 → x ∈ Z := by
  let termPoly : Fin (m + 1) → Polynomial ℝ := fun k =>
    if ε k then
      if k.val = 0 then (2 : ℝ) • oddSinPoly 0
      else oddSinPoly k.val - oddSinPoly (k.val - 1)
    else 0
  let Q : Polynomial ℝ := (∑ k : Fin (m + 1), termPoly k) - oddSinPoly 0 - Polynomial.C s
  have hQ_eval : ∀ x : ℝ,
      Q.eval (Real.sin (x / 2)) = 2 * Real.sin (x / 2) * (epsCos m ε x - 1 / 2) - s := by
    intro x
    let y : ℝ := x / 2
    have hsum : (∑ k : Fin (m + 1), termPoly k).eval (Real.sin y) =
        2 * Real.sin y * epsCos m ε x := by
      have heval_sum : (∑ k : Fin (m + 1), termPoly k).eval (Real.sin y) =
          ∑ k : Fin (m + 1), (termPoly k).eval (Real.sin y) :=
        map_sum (Polynomial.evalRingHom (Real.sin y)) _ _
      rw [heval_sum, epsCos, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      by_cases hε : ε k = true
      · simp only [termPoly, hε, ↓reduceIte]
        by_cases hk0 : k.val = 0
        · simp only [hk0, ↓reduceIte, Polynomial.eval_smul, smul_eq_mul, oddSinPoly_eval]
          simp [y]
        · simp only [hk0, ↓reduceIte, Polynomial.eval_sub, oddSinPoly_eval]
          have h1 : (((2 * k.val + 1 : ℕ) : ℝ) * y) = (k.val : ℝ) * x + y := by
            dsimp only [y]; push_cast; ring
          have h2 : (((2 * (k.val - 1) + 1 : ℕ) : ℝ) * y) = (k.val : ℝ) * x - y := by
            have hk1 : 1 ≤ k.val := Nat.pos_of_ne_zero hk0
            have hcast : ((k.val - 1 : ℕ) : ℝ) = (k.val : ℝ) - 1 := by
              simpa using (Nat.cast_sub hk1 : ((k.val - 1 : ℕ) : ℝ) = (k.val : ℝ) - (1 : ℕ))
            dsimp only [y]; push_cast; rw [hcast]; ring
          rw [h1, h2, Real.sin_add, Real.sin_sub]
          ring
      · simp [termPoly, hε]
    simp only [Q, Polynomial.eval_sub, Polynomial.eval_C, oddSinPoly_eval]
    rw [hsum]
    have h0 : (((2 * 0 + 1 : ℕ) : ℝ) * (x / 2)) = x / 2 := by norm_num
    rw [h0]
    ring
  have hQ_ne : Q ≠ 0 := by
    intro h0
    have hev : Q.eval 0 = 0 := by rw [h0]; simp
    have hsum0 : (∑ k : Fin (m + 1), termPoly k).eval 0 = 0 := by
      have heval_sum : (∑ k : Fin (m + 1), termPoly k).eval 0 =
          ∑ k : Fin (m + 1), (termPoly k).eval 0 :=
        map_sum (Polynomial.evalRingHom (0 : ℝ)) _ _
      rw [heval_sum]
      apply Finset.sum_eq_zero
      intro k _
      by_cases hε : ε k = true
      · by_cases hk0 : k.val = 0
        · simp only [termPoly, hε, hk0, ↓reduceIte, Polynomial.eval_smul, smul_eq_mul,
            oddSinPoly_eval_zero, mul_zero]
        · simp only [termPoly, hε, hk0, ↓reduceIte, Polynomial.eval_sub, oddSinPoly_eval_zero,
            sub_zero]
      · simp [termPoly, hε]
    simp only [Q, Polynomial.eval_sub, Polynomial.eval_C, hsum0, oddSinPoly_eval_zero] at hev
    exact hs (by linarith)
  have hQ_deg : Q.natDegree ≤ 2 * m + 1 := by
    have hsum_deg : (∑ k : Fin (m + 1), termPoly k).natDegree ≤ 2 * m + 1 := by
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ (fun k _ => ?_)
      by_cases hε : ε k = true
      · by_cases hk0 : k.val = 0
        · simp only [termPoly, hε, hk0, ↓reduceIte]
          exact le_trans (Polynomial.natDegree_smul_le _ _)
            (le_trans (oddSinPoly_natDegree_le 0) (by omega))
        · simp only [termPoly, hε, hk0, ↓reduceIte]
          refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_)
          · exact le_trans (oddSinPoly_natDegree_le k.val) (by have := k.isLt; omega)
          · exact le_trans (oddSinPoly_natDegree_le (k.val - 1)) (by have := k.isLt; omega)
      · simp [termPoly, hε]
    dsimp only [Q]
    refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ (by simp))
    refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le hsum_deg ?_)
    exact le_trans (oddSinPoly_natDegree_le 0) (by omega)
  let Z : Finset ℝ := Q.roots.toFinset.image (fun t => 2 * Real.arcsin t)
  refine ⟨Z, ?_, ?_⟩
  · calc Z.card ≤ Q.roots.toFinset.card := Finset.card_image_le
      _ ≤ Q.roots.card := Multiset.toFinset_card_le _
      _ ≤ Q.natDegree := Polynomial.card_roots' Q
      _ ≤ 2 * m + 1 := hQ_deg
  · intro x hx hzero
    refine Finset.mem_image.mpr ⟨Real.sin (x / 2), ?_, ?_⟩
    · rw [Multiset.mem_toFinset, Polynomial.mem_roots hQ_ne, Polynomial.IsRoot.def, hQ_eval x]
      exact hzero
    · rw [Real.arcsin_sin (by linarith [hx.1, Real.pi_pos]) (by linarith [hx.2])]
      ring

private lemma zeros_on_far_interval_bound {L : ℝ} (hL : 2 ≤ L)
    (hshort : ∀ (n m : ℕ) (ε : Fin (m + 1) → Bool),
      1 ≤ n → m ≤ n →
      (2 : ℝ) * ((m : ℝ) + 1) ^ 6 < ((1 / 640 : ℝ) / (16 * π)) * (n : ℝ) ^ 5 →
      ∀ (a : ℝ), L / (n : ℝ) ≤ a → a + (1 / 640 : ℝ) / (n : ℝ) ≤ π →
      ∀ S : Finset ℝ,
        (↑S : Set ℝ) ⊆ Icc a (a + (1 / 640 : ℝ) / (n : ℝ)) →
        (∀ x ∈ S, dirichletCos n x - epsCos m ε x = 0) →
        S.card ≤ 6)
    {n m : ℕ} (ε : Fin (m + 1) → Bool)
    (hn : 1 ≤ n) (hmn : m ≤ n)
    (hgap : (2 : ℝ) * ((m : ℝ) + 1) ^ 6 < ((1 / 640 : ℝ) / (16 * π)) * (n : ℝ) ^ 5)
    (hLpi : L / (n : ℝ) + (1 / 640 : ℝ) / (n : ℝ) ≤ π)
    (S : Finset ℝ) (hS_sub : (↑S : Set ℝ) ⊆ Icc (L / (n : ℝ)) π)
    (hS_zero : ∀ x ∈ S, dirichletCos n x - epsCos m ε x = 0) :
    (S.card : ℝ) ≤
      (4 * (m : ℝ) + 4) +
        6 * (640 * (n : ℝ) * (volume (dangerSet m ε)).toReal + (4 * (m : ℝ) + 3)) := by
  classical
  let δ : ℝ := 1 / 640
  have hδ_pos : 0 < δ := by norm_num [δ]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  obtain ⟨Zp, hZp_card, hZp_mem⟩ := boundary_zeros_card_le m ε 1 one_ne_zero
  obtain ⟨Zm, hZm_card, hZm_mem⟩ := boundary_zeros_card_le m ε (-1) (by norm_num)
  let P : Finset ℝ :=
    ((Zp ∪ Zm).filter (fun x => L / (n : ℝ) ≤ x ∧ x ≤ π)) ∪ {L / (n : ℝ), π}
  have hP_card : P.card ≤ 4 * m + 4 := by
    calc P.card ≤ ((Zp ∪ Zm).filter (fun x => L / (n : ℝ) ≤ x ∧ x ≤ π)).card +
            ({L / (n : ℝ), π} : Finset ℝ).card := Finset.card_union_le _ _
      _ ≤ (Zp ∪ Zm).card + 2 := add_le_add (Finset.card_filter_le _ _) Finset.card_le_two
      _ ≤ Zp.card + Zm.card + 2 := by linarith [Finset.card_union_le Zp Zm]
      _ ≤ 4 * m + 4 := by omega
  have hLn_mem : L / (n : ℝ) ∈ P := by simp [P]
  have hpi_mem : π ∈ P := by simp [P]
  have hLn_lt_pi : L / (n : ℝ) < π := by linarith [show 0 < δ / (n : ℝ) by positivity]
  have hP_ge2 : 2 ≤ P.card := by
    have hsub : ({L / (n : ℝ), π} : Finset ℝ) ⊆ P := by
      intro x hx; simp only [P, Finset.mem_union]; exact Or.inr hx
    have h2 : ({L / (n : ℝ), π} : Finset ℝ).card = 2 :=
      Finset.card_pair hLn_lt_pi.ne
    linarith [Finset.card_le_card hsub]
  let pts := P.sort (· ≤ ·)
  have hpts_len : pts.length = P.card := P.length_sort (· ≤ ·)
  have hpts_sorted : pts.Pairwise (· < ·) :=
    (List.Pairwise.and (P.pairwise_sort (· ≤ ·)) (P.sort_nodup (· ≤ ·))).imp
      (fun h => lt_of_le_of_ne h.1 h.2)
  have hpts_mem : ∀ i (hi : i < pts.length), pts[i] ∈ P := fun i hi =>
    (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hi)
  have hpts_Icc : ∀ i (hi : i < pts.length), pts[i] ∈ Icc (L / (n : ℝ)) π := by
    intro i hi
    have hmem := hpts_mem i hi
    simp only [P, Finset.mem_union, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with ⟨_, h1, h2⟩ | h | h
    · exact ⟨h1, h2⟩
    · rw [h]; exact ⟨le_rfl, hLn_lt_pi.le⟩
    · rw [h]; exact ⟨hLn_lt_pi.le, le_rfl⟩
  let K : ℕ := pts.length - 1
  have hK_le : K ≤ 4 * m + 3 := by omega
  have hpts_0 : pts[0]'(by omega) = L / (n : ℝ) := by
    have h1 := (hpts_Icc 0 (by omega)).1
    have hmem : L / (n : ℝ) ∈ pts := (Finset.mem_sort (· ≤ ·)).mpr hLn_mem
    obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp hmem
    by_cases hj0 : j = 0
    · subst hj0; exact hjeq
    · have hlt : pts[0]'(by omega) < pts[j]'hj := by
        rw [List.pairwise_iff_getElem] at hpts_sorted
        exact hpts_sorted 0 j (by omega) hj (by omega)
      linarith
  have hpts_K : pts[K]'(by omega) = π := by
    have h2 := (hpts_Icc K (by omega)).2
    have hmem : π ∈ pts := (Finset.mem_sort (· ≤ ·)).mpr hpi_mem
    obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp hmem
    by_cases hjK : j = K
    · subst hjK; exact hjeq
    · have hlt : pts[j]'hj < pts[K]'(by omega) := by
        rw [List.pairwise_iff_getElem] at hpts_sorted
        exact hpts_sorted j K hj (by omega) (by omega)
      linarith
  -- Partition S into (S ∩ P) and (S ∩ Ioo pts[j] pts[j+1]) for j : Fin K
  let Ij : Fin K → Set ℝ := fun j => Ioo (pts[j.val]'(by omega)) (pts[j.val + 1]'(by omega))
  have hS_cover : ∀ x ∈ S, x ∈ P ∨ ∃ j : Fin K, x ∈ Ij j := by
    intro x hx
    by_cases hxP : x ∈ P
    · exact Or.inl hxP
    · right
      have hxIcc := hS_sub hx
      have hx_gt : pts[0]'(by omega) < x := by
        rw [hpts_0]; exact lt_of_le_of_ne hxIcc.1 (fun h => hxP (h ▸ hLn_mem))
      have hx_lt : x < pts[K]'(by omega) := by
        rw [hpts_K]; exact lt_of_le_of_ne hxIcc.2 (fun h => hxP (h.symm ▸ hpi_mem))
      -- Find largest index j < K with pts[j] < x
      let idxSet := (Finset.range pts.length).filter (fun i =>
        if hi : i < pts.length then pts[i]'hi < x else false)
      have h0mem : 0 ∈ idxSet := by
        simp [idxSet, show 0 < pts.length by omega, hx_gt]
      let jmax := idxSet.max' ⟨0, h0mem⟩
      have hjmax_mem : jmax ∈ idxSet := Finset.max'_mem idxSet ⟨0, h0mem⟩
      have hjmax_lt_len : jmax < pts.length := Finset.mem_range.mp (Finset.mem_filter.mp hjmax_mem).1
      have hjmax_pt_lt : pts[jmax]'hjmax_lt_len < x := by
        have := (Finset.mem_filter.mp hjmax_mem).2
        simpa [hjmax_lt_len] using this
      have hjmax_lt_K : jmax < K := by
        by_contra hge
        have heq : jmax = K := by omega
        have hpteq : pts[jmax]'hjmax_lt_len = pts[K]'(by omega) := by congr 1
        linarith
      have hnext_gt : x < pts[jmax + 1]'(by omega) := by
        have hnotmem : jmax + 1 ∉ idxSet := fun hm => by
          have := Finset.le_max' idxSet (jmax + 1) hm
          omega
        have hnotlt : ¬(pts[jmax + 1]'(by omega) < x) := by
          intro hlt
          apply hnotmem
          simp [idxSet, show jmax + 1 < pts.length by omega, hlt]
        have hne : x ≠ pts[jmax + 1]'(by omega) := fun h =>
          hxP (h ▸ hpts_mem (jmax + 1) (by omega))
        exact lt_of_le_of_ne (not_lt.mp hnotlt) hne
      exact ⟨⟨jmax, hjmax_lt_K⟩, ⟨hjmax_pt_lt, hnext_gt⟩⟩
  -- For each j : Fin K, either Ij j ⊆ dangerSet m ε or Disjoint (Ij j) (dangerSet m ε)
  have hdichot : ∀ j : Fin K, Ij j ⊆ dangerSet m ε ∨ Disjoint (Ij j) (dangerSet m ε) := by
    intro j
    let hval : ℝ → ℝ := fun x => 2 * Real.sin (x / 2) * (epsCos m ε x - 1 / 2)
    have hcont : Continuous hval :=
      (continuous_const.mul (Real.continuous_sin.comp (continuous_id.div_const 2))).mul
        ((contDiff_epsCos m ε 0).continuous.sub continuous_const)
    have hno_pm : ∀ x ∈ Ij j, hval x ≠ 1 ∧ hval x ≠ -1 := by
      intro x hx
      have hxIcc : x ∈ Icc (L / (n : ℝ)) π :=
        ⟨le_trans (hpts_Icc j.val (by omega)).1 hx.1.le,
          le_trans hx.2.le (hpts_Icc (j.val + 1) (by omega)).2⟩
      have hxIcc0 : x ∈ Icc (0 : ℝ) π := ⟨le_trans (by positivity) hxIcc.1, hxIcc.2⟩
      have hxnotP : x ∉ P := by
        intro hxP
        have hmem : x ∈ pts := (Finset.mem_sort (· ≤ ·)).mpr hxP
        obtain ⟨i, hi, hieq⟩ := List.mem_iff_getElem.mp hmem
        rw [List.pairwise_iff_getElem] at hpts_sorted
        by_cases hij : i ≤ j.val
        · have : pts[i]'hi ≤ pts[j.val]'(by omega) := by
            by_cases heq : i = j.val
            · simp [heq]
            · exact (hpts_sorted i j.val hi (by omega) (by omega)).le
          linarith [hx.1]
        · have : pts[j.val + 1]'(by omega) ≤ pts[i]'hi := by
            by_cases heq : j.val + 1 = i
            · simp [heq]
            · exact (hpts_sorted (j.val + 1) i (by omega) hi (by omega)).le
          linarith [hx.2]
      constructor
      · intro h1
        have hzp : x ∈ Zp := hZp_mem x hxIcc0 (by dsimp only [hval] at h1; linarith)
        apply hxnotP
        simp only [P, Finset.mem_union, Finset.mem_filter]
        exact Or.inl ⟨Or.inl hzp, hxIcc.1, hxIcc.2⟩
      · intro hm1
        have hzm : x ∈ Zm := hZm_mem x hxIcc0 (by dsimp only [hval] at hm1; linarith)
        apply hxnotP
        simp only [P, Finset.mem_union, Finset.mem_filter]
        exact Or.inl ⟨Or.inr hzm, hxIcc.1, hxIcc.2⟩
    have hmem_iff : ∀ x ∈ Ij j, x ∈ dangerSet m ε ↔ |hval x| ≤ 1 := by
      intro x hx
      have hxIcc : x ∈ Icc (L / (n : ℝ)) π :=
        ⟨le_trans (hpts_Icc j.val (by omega)).1 hx.1.le,
          le_trans hx.2.le (hpts_Icc (j.val + 1) (by omega)).2⟩
      have hx_pos : 0 < x := lt_of_lt_of_le (by positivity) hxIcc.1
      have hsin_pos : 0 < Real.sin (x / 2) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hxIcc.2, Real.pi_pos])
      have h2sin_pos : 0 < 2 * Real.sin (x / 2) := by positivity
      simp only [dangerSet, Set.mem_ofPred_eq, Set.mem_Ioc, hx_pos, hxIcc.2, and_self, true_and,
        hval, abs_mul, abs_of_pos h2sin_pos]
      exact ⟨fun h => (le_div_iff₀' h2sin_pos).mp h, fun h => (le_div_iff₀' h2sin_pos).mpr h⟩
    by_cases hex : ∃ x0 ∈ Ij j, x0 ∈ dangerSet m ε
    · left
      rcases hex with ⟨x0, hx0, hx0d⟩
      intro x hx
      rw [hmem_iff x hx]
      have hx0_le : |hval x0| ≤ 1 := (hmem_iff x0 hx0).mp hx0d
      by_contra hgt
      push Not at hgt
      have h1 : |hval x0| < 1 := lt_of_le_of_ne hx0_le (fun heq => by
        rcases eq_or_eq_neg_of_abs_eq heq with h | h
        · exact (hno_pm x0 hx0).1 h
        · exact (hno_pm x0 hx0).2 h)
      have hconn : IsConnected ((fun y => |hval y|) '' Ij j) :=
        isConnected_Ioo (by
          rw [List.pairwise_iff_getElem] at hpts_sorted
          exact hpts_sorted j.val (j.val + 1) (by omega) (by omega) (by omega))
        |>.image _ hcont.abs.continuousOn
      have h1_mem : (1 : ℝ) ∈ (fun y => |hval y|) '' Ij j :=
        hconn.Icc_subset ⟨x0, hx0, rfl⟩ ⟨x, hx, rfl⟩ ⟨h1.le, hgt.le⟩
      rcases h1_mem with ⟨y, hy, hy1⟩
      rcases eq_or_eq_neg_of_abs_eq hy1 with h | h
      · exact (hno_pm y hy).1 h
      · exact (hno_pm y hy).2 h
    · right
      push Not at hex
      exact Set.disjoint_left.mpr hex
  -- Bound S ∩ Ij j for each good j (where Ij j ⊆ dangerSet m ε)
  let good : Finset (Fin K) := Finset.univ.filter (fun j => Ij j ⊆ dangerSet m ε)
  have hS_decomp : (S.card : ℝ) ≤ (P.card : ℝ) +
      ∑ j ∈ good, ((S.filter (fun x => x ∈ Ij j)).card : ℝ) := by
    have hcard_nat : S.card ≤ P.card + ∑ j ∈ good, (S.filter (fun x => x ∈ Ij j)).card := by
      have hsub : S ⊆ P ∪ good.biUnion (fun j => S.filter (fun x => x ∈ Ij j)) := by
        intro x hx
        rcases hS_cover x hx with hxP | ⟨j, hxj⟩
        · exact Finset.mem_union_left _ hxP
        · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j, ?_, ?_⟩)
          · rw [Finset.mem_filter]
            refine ⟨Finset.mem_univ j, ?_⟩
            rcases hdichot j with hsub | hdisj
            · exact hsub
            · exfalso
              have hxIcc := hS_sub hx
              have hx_pos : 0 < x := lt_of_lt_of_le (by positivity) hxIcc.1
              have hxd : x ∈ dangerSet m ε :=
                zero_mem_dangerSet ⟨hx_pos, hxIcc.2⟩ (hS_zero x hx)
              exact Set.disjoint_left.mp hdisj hxj hxd
          · exact Finset.mem_filter.mpr ⟨hx, hxj⟩
      calc S.card ≤ (P ∪ good.biUnion (fun j => S.filter (fun x => x ∈ Ij j))).card :=
            Finset.card_le_card hsub
        _ ≤ P.card + (good.biUnion (fun j => S.filter (fun x => x ∈ Ij j))).card :=
            Finset.card_union_le _ _
        _ ≤ P.card + ∑ j ∈ good, (S.filter (fun x => x ∈ Ij j)).card :=
            Nat.add_le_add_left Finset.card_biUnion_le P.card
    exact_mod_cast hcard_nat
  -- Bound each good interval using hshort
  have hgood_bound : ∀ j ∈ good, ((S.filter (fun x => x ∈ Ij j)).card : ℝ) ≤
      6 * ((pts[j.val + 1]'(by omega) - pts[j.val]'(by omega)) * (640 * (n : ℝ)) + 1) := by
    intro j _
    let p := pts[j.val]'(by omega)
    let q := pts[j.val + 1]'(by omega)
    have hpq : p < q := by
      rw [List.pairwise_iff_getElem] at hpts_sorted
      exact hpts_sorted j.val (j.val + 1) (by omega) (by omega) (by omega)
    have hp_ge : L / (n : ℝ) ≤ p := (hpts_Icc j.val (by omega)).1
    have hq_le : q ≤ π := (hpts_Icc (j.val + 1) (by omega)).2
    let step : ℝ := δ / (n : ℝ)
    have hstep_pos : 0 < step := by positivity
    let r_cnt : ℕ := ⌊(q - p) / step⌋₊ + 1
    let a_fn : ℕ → ℝ := fun r => min (p + (r : ℝ) * step) (π - step)
    have hcover : S.filter (fun x => x ∈ Ij j) ⊆
        (Finset.range r_cnt).biUnion (fun r =>
          (S.filter (fun x => x ∈ Ij j)).filter (fun x => x ∈ Icc (a_fn r) (a_fn r + step))) := by
      intro x hx
      have hxj : x ∈ Ioo p q := (Finset.mem_filter.mp hx).2
      let r : ℕ := ⌊(x - p) / step⌋₊
      have hr_lt : r < r_cnt := by
        have h1 : (x - p) / step ≤ (q - p) / step :=
          div_le_div_of_nonneg_right (by linarith [hxj.2]) hstep_pos.le
        have h2 : r ≤ ⌊(q - p) / step⌋₊ := Nat.floor_mono h1
        omega
      refine Finset.mem_biUnion.mpr ⟨r, Finset.mem_range.mpr hr_lt, ?_⟩
      refine Finset.mem_filter.mpr ⟨hx, ?_⟩
      have hxp_nonneg : 0 ≤ (x - p) / step := div_nonneg (by linarith [hxj.1]) hstep_pos.le
      have hr_le : (r : ℝ) ≤ (x - p) / step := Nat.floor_le hxp_nonneg
      have hr_gt : (x - p) / step < (r : ℝ) + 1 := Nat.lt_floor_add_one _
      have h1 : p + (r : ℝ) * step ≤ x := by
        have := (le_div_iff₀ hstep_pos).mp hr_le; linarith
      have h2 : x ≤ p + (r : ℝ) * step + step := by
        have := (div_lt_iff₀ hstep_pos).mp hr_gt; linarith
      constructor
      · exact le_trans (min_le_left _ _) h1
      · dsimp only [a_fn]
        by_cases hmin : p + (r : ℝ) * step ≤ π - step
        · rw [min_eq_left hmin]; exact h2
        · rw [min_eq_right (le_of_not_ge hmin)]
          linarith [hxj.2, hq_le]
    have hcard_le : (S.filter (fun x => x ∈ Ij j)).card ≤ 6 * r_cnt := by
      calc (S.filter (fun x => x ∈ Ij j)).card
          ≤ ((Finset.range r_cnt).biUnion (fun r =>
              (S.filter (fun x => x ∈ Ij j)).filter (fun x => x ∈ Icc (a_fn r) (a_fn r + step)))).card :=
            Finset.card_le_card hcover
        _ ≤ ∑ r ∈ Finset.range r_cnt,
              ((S.filter (fun x => x ∈ Ij j)).filter (fun x => x ∈ Icc (a_fn r) (a_fn r + step))).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _r ∈ Finset.range r_cnt, 6 := by
            apply Finset.sum_le_sum
            intro r _
            have ha_ge : L / (n : ℝ) ≤ a_fn r := by
              apply le_min
              · linarith [show 0 ≤ (r : ℝ) * step by positivity]
              · linarith
            have ha_pi : a_fn r + δ / (n : ℝ) ≤ π := by
              have : a_fn r ≤ π - step := min_le_right _ _
              dsimp only [step] at this; linarith
            exact hshort n m ε hn hmn hgap (a_fn r) ha_ge ha_pi _
              (fun x hx => by
                have := (Finset.mem_filter.mp hx).2
                simpa [step, δ] using this)
              (fun x hx => hS_zero x (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1)
        _ = 6 * r_cnt := by simp [mul_comm]
    have hr_real : (r_cnt : ℝ) ≤ (q - p) * (640 * (n : ℝ)) + 1 := by
      have h1 : (⌊(q - p) / step⌋₊ : ℝ) ≤ (q - p) / step :=
        Nat.floor_le (div_nonneg (by linarith) hstep_pos.le)
      have h2 : (q - p) / step = (q - p) * (640 * (n : ℝ)) := by
        dsimp only [step, δ]; field_simp
      dsimp only [r_cnt]
      push_cast
      linarith
    have hcard_real : ((S.filter (fun x => x ∈ Ij j)).card : ℝ) ≤ 6 * (r_cnt : ℝ) := by
      exact_mod_cast hcard_le
    linarith
  -- Sum of lengths of good open intervals ≤ (volume (dangerSet m ε)).toReal
  have hsum_len : ∑ j ∈ good, (pts[j.val + 1]'(by omega) - pts[j.val]'(by omega)) ≤
      (volume (dangerSet m ε)).toReal := by
    have hdisj : (good : Set (Fin K)).PairwiseDisjoint Ij := by
      intro i _ j _ hij
      dsimp only [Function.onFun]
      rw [Set.disjoint_left]
      intro x hxi hxj
      rw [List.pairwise_iff_getElem] at hpts_sorted
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hlt
      · have hle : pts[i.val + 1]'(by omega) ≤ pts[j.val]'(by omega) := by
          by_cases heq : i.val + 1 = j.val
          · simp [heq]
          · exact (hpts_sorted (i.val + 1) j.val (by omega) (by omega) (by omega)).le
        linarith [hxi.2, hxj.1]
      · have hle : pts[j.val + 1]'(by omega) ≤ pts[i.val]'(by omega) := by
          by_cases heq : j.val + 1 = i.val
          · simp [heq]
          · exact (hpts_sorted (j.val + 1) i.val (by omega) (by omega) (by omega)).le
        linarith [hxi.1, hxj.2]
    have hunion_sub : (⋃ j ∈ good, Ij j) ⊆ dangerSet m ε := by
      intro x hx
      rcases Set.mem_iUnion₂.mp hx with ⟨j, hj, hxj⟩
      exact (Finset.mem_filter.mp hj).2 hxj
    have hvol_le : ∑ j ∈ good, volume (Ij j) ≤ volume (dangerSet m ε) := by
      rw [← measure_biUnion_finset hdisj (fun _ _ => measurableSet_Ioo)]
      exact measure_mono hunion_sub
    have hfin : volume (dangerSet m ε) ≠ ⊤ := by
      have hsub : dangerSet m ε ⊆ Ioc (0 : ℝ) π := fun x hx => hx.1
      exact ne_top_of_le_ne_top (by simp [Real.volume_Ioc]) (measure_mono hsub)
    have htoReal : (∑ j ∈ good, volume (Ij j)).toReal ≤ (volume (dangerSet m ε)).toReal :=
      ENNReal.toReal_mono hfin hvol_le
    rw [ENNReal.toReal_sum (fun j _ => by simp [Ij, Real.volume_Ioo])] at htoReal
    have hterm : ∀ j ∈ good, (volume (Ij j)).toReal =
        pts[j.val + 1]'(by omega) - pts[j.val]'(by omega) := by
      intro j _
      rw [Real.volume_Ioo, ENNReal.toReal_ofReal]
      rw [List.pairwise_iff_getElem] at hpts_sorted
      linarith [hpts_sorted j.val (j.val + 1) (by omega) (by omega) (by omega)]
    rw [Finset.sum_congr rfl hterm] at htoReal
    exact htoReal
  have hgood_card : (good.card : ℝ) ≤ 4 * (m : ℝ) + 3 := by
    have h1 : good.card ≤ K := by
      calc good.card ≤ (Finset.univ : Finset (Fin K)).card := Finset.card_le_univ _
        _ = K := by simp
    exact_mod_cast le_trans h1 hK_le
  have hsum_bound : ∑ j ∈ good, ((S.filter (fun x => x ∈ Ij j)).card : ℝ) ≤
      6 * (640 * (n : ℝ) * (volume (dangerSet m ε)).toReal + (4 * (m : ℝ) + 3)) := by
    calc ∑ j ∈ good, ((S.filter (fun x => x ∈ Ij j)).card : ℝ)
        ≤ ∑ j ∈ good, 6 * ((pts[j.val + 1]'(by omega) - pts[j.val]'(by omega)) *
            (640 * (n : ℝ)) + 1) := Finset.sum_le_sum hgood_bound
      _ = 6 * ((∑ j ∈ good, (pts[j.val + 1]'(by omega) - pts[j.val]'(by omega))) *
            (640 * (n : ℝ)) + (good.card : ℝ)) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul]
          simp
      _ ≤ 6 * ((volume (dangerSet m ε)).toReal * (640 * (n : ℝ)) + (4 * (m : ℝ) + 3)) := by
          gcongr
      _ = 6 * (640 * (n : ℝ) * (volume (dangerSet m ε)).toReal + (4 * (m : ℝ) + 3)) := by ring
  have hP_real : (P.card : ℝ) ≤ 4 * (m : ℝ) + 4 := by exact_mod_cast hP_card
  linarith

/-! ### Module 4: Fejér-Kernel Esseen Bound for `∃ ε, |E(g_ε)| ≤ C (log m) / √m` -/

private lemma fejer_kernel_integral (u : ℝ) :
    (if |u| ≤ 1 then (1 : ℝ) else 0) ≤
      2 * ∫ t in (-2 : ℝ)..2, (1 - |t| / 2) * Real.cos (t * u) := by
  have heven : ∫ t in (-2 : ℝ)..2, (1 - |t| / 2) * Real.cos (t * u) =
      2 * ∫ t in (0 : ℝ)..2, (1 - t / 2) * Real.cos (t * u) := by
    have hsplit : ∫ t in (-2 : ℝ)..2, (1 - |t| / 2) * Real.cos (t * u) =
        (∫ t in (-2 : ℝ)..0, (1 - |t| / 2) * Real.cos (t * u)) +
        (∫ t in (0 : ℝ)..2, (1 - |t| / 2) * Real.cos (t * u)) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (((continuous_const.sub (continuous_abs.div_const 2)).mul
          (Real.continuous_cos.comp (continuous_id.mul continuous_const))).intervalIntegrable (-2) 0)
        (((continuous_const.sub (continuous_abs.div_const 2)).mul
          (Real.continuous_cos.comp (continuous_id.mul continuous_const))).intervalIntegrable 0 2)).symm
    have hpos : ∫ t in (0 : ℝ)..2, (1 - |t| / 2) * Real.cos (t * u) =
        ∫ t in (0 : ℝ)..2, (1 - t / 2) * Real.cos (t * u) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 2)] at ht
      dsimp only
      rw [abs_of_nonneg ht.1]
    have hneg : ∫ t in (-2 : ℝ)..0, (1 - |t| / 2) * Real.cos (t * u) =
        ∫ t in (0 : ℝ)..2, (1 - t / 2) * Real.cos (t * u) := by
      have hsub := intervalIntegral.integral_comp_neg
        (f := fun t : ℝ => (1 - |t| / 2) * Real.cos (t * u)) (a := (0 : ℝ)) (b := 2)
      simp only [neg_zero] at hsub
      have heq : (fun x : ℝ => (1 - |-x| / 2) * Real.cos (-x * u)) =
          fun x : ℝ => (1 - |x| / 2) * Real.cos (x * u) := by
        ext x; rw [abs_neg, neg_mul, Real.cos_neg]
      rw [heq, hpos] at hsub
      exact hsub.symm
    rw [hsplit, hneg, hpos]; ring
  rw [heven]
  by_cases hu : u = 0
  · subst hu
    have hval : ∫ t in (0 : ℝ)..2, (1 - t / 2) * Real.cos (t * 0) = 1 := by
      simp only [mul_zero, Real.cos_zero, mul_one]
      have hF : ∀ t ∈ Set.uIcc (0 : ℝ) 2,
          HasDerivAt (fun s : ℝ => s - s ^ 2 / 4) (1 - t / 2) t := by
        intro t _
        have h1 : HasDerivAt (fun s : ℝ => s ^ 2 / 4) (2 * t ^ 1 / 4) t :=
          ((hasDerivAt_pow 2 t).div_const 4)
        convert (hasDerivAt_id' t).sub h1 using 1; ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
        ((continuous_const.sub (continuous_id.div_const 2)).intervalIntegrable 0 2)]
      norm_num
    rw [hval]
    norm_num
  · have hval : ∫ t in (0 : ℝ)..2, (1 - t / 2) * Real.cos (t * u) = (Real.sin u / u) ^ 2 := by
      let F : ℝ → ℝ := fun t => (1 - t / 2) * Real.sin (t * u) / u - Real.cos (t * u) / (2 * u ^ 2)
      have hF : ∀ t ∈ Set.uIcc (0 : ℝ) 2,
          HasDerivAt F ((1 - t / 2) * Real.cos (t * u)) t := by
        intro t _
        have hlin : HasDerivAt (fun s : ℝ => s * u) u t := by
          simpa using (hasDerivAt_id' t).mul_const u
        have h1 : HasDerivAt (fun s : ℝ => 1 - s / 2) (-(1 / 2)) t := by
          have := (hasDerivAt_const (𝕜 := ℝ) t (1 : ℝ)).sub ((hasDerivAt_id' t).div_const 2)
          convert this using 1; ring
        have h2 : HasDerivAt (fun s : ℝ => Real.sin (s * u)) (Real.cos (t * u) * u) t :=
          hlin.sin
        have h3 : HasDerivAt (fun s : ℝ => Real.cos (s * u)) (-Real.sin (t * u) * u) t :=
          hlin.cos
        have hprod := (h1.mul h2).div_const u
        have hcos := h3.div_const (2 * u ^ 2)
        convert hprod.sub hcos using 1
        field_simp [hu]
        ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
        (((continuous_const.sub (continuous_id.div_const 2)).mul
          (Real.continuous_cos.comp (continuous_id.mul continuous_const))).intervalIntegrable 0 2)]
      dsimp only [F]
      simp only [zero_div, sub_zero, zero_mul, Real.sin_zero, Real.cos_zero]
      have hcos2 : 1 - Real.cos (2 * u) = 2 * Real.sin u ^ 2 := by
        rw [Real.cos_two_mul]
        linarith [Real.sin_sq_add_cos_sq u]
      have h1 : (1 - 2 / 2) * Real.sin (2 * u) / u - Real.cos (2 * u) / (2 * u ^ 2) -
          (1 * 0 / u - 1 / (2 * u ^ 2)) = (1 - Real.cos (2 * u)) / (2 * u ^ 2) := by ring
      rw [h1, hcos2]
      field_simp [hu]
    rw [hval]
    split_ifs with hle
    · have hsin_lb : |u| / 2 ≤ |Real.sin u| := by
        have hpi4 : π < 4 := Real.pi_lt_four
        have habs_le_pi2 : |u| ≤ π / 2 := by linarith [Real.pi_gt_three]
        have h1 := Real.mul_le_sin (abs_nonneg u) habs_le_pi2
        have h2 : |Real.sin u| = Real.sin |u| := by
          rcases le_total 0 u with h | h
          · rw [abs_of_nonneg h,
              abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h (by linarith [le_abs_self u, Real.pi_gt_three]))]
          · rw [abs_of_nonpos h, ← abs_neg (Real.sin u), ← Real.sin_neg u,
              abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [neg_le_abs u, Real.pi_gt_three]))]
        rw [h2]
        have h3 : |u| / 2 ≤ (2 / π) * |u| := by
          have : (1 / 2 : ℝ) ≤ 2 / π := by
            rw [div_le_div_iff₀ (by norm_num) Real.pi_pos]; linarith
          have := mul_le_mul_of_nonneg_right this (abs_nonneg u)
          linarith
        linarith
      have hdiv : (1 / 2 : ℝ) ≤ |Real.sin u / u| := by
        rw [abs_div, le_div_iff₀ (abs_pos.mpr hu)]
        linarith
      have hsq : (1 / 4 : ℝ) ≤ (Real.sin u / u) ^ 2 := by
        have h1 : (1 / 2 : ℝ) ^ 2 ≤ |Real.sin u / u| ^ 2 :=
          pow_le_pow_left₀ (by norm_num) hdiv 2
        rw [sq_abs] at h1
        linarith
      linarith
    · positivity

private lemma rademacher_cos_sum (m : ℕ) (c : ℝ) (b : Fin m → ℝ) :
    ∑ ε : Fin m → Bool,
      Real.cos (c + ∑ k : Fin m, if ε k then b k else -b k) =
    (2 : ℝ) ^ m * Real.cos c * ∏ k : Fin m, Real.cos (b k) := by
  induction m generalizing c with
  | zero =>
    simp
  | succ m ih =>
    let e : (Fin (m + 1) → Bool) ≃ (Fin m → Bool) × Bool :=
      { toFun := fun ε => (fun k => ε k.castSucc, ε (Fin.last m))
        invFun := fun p => Fin.snoc p.1 p.2
        left_inv := fun ε => by
          ext i
          refine Fin.lastCases ?_ (fun j => ?_) i
          · simp
          · simp
        right_inv := fun p => by
          ext
          · simp
          · simp }
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
    have hsplit : ∀ ε' : Fin m → Bool,
        ∑ s : Bool, Real.cos (c + ∑ k : Fin (m + 1), if Fin.snoc (α := fun _ => Bool) ε' s k = true then b k else -b k) =
        Real.cos ((c + b (Fin.last m)) + ∑ k : Fin m, if ε' k then b k.castSucc else -b k.castSucc) +
        Real.cos ((c - b (Fin.last m)) + ∑ k : Fin m, if ε' k then b k.castSucc else -b k.castSucc) := by
      intro ε'
      rw [Fintype.sum_bool]
      congr 1
      · rw [Fin.sum_univ_castSucc]
        simp only [Fin.snoc_castSucc, Fin.snoc_last, ↓reduceIte]
        ring_nf
      · rw [Fin.sum_univ_castSucc]
        simp only [Fin.snoc_castSucc, Fin.snoc_last, Bool.false_eq_true, ↓reduceIte]
        ring_nf
    simp_rw [e, Equiv.coe_fn_symm_mk, hsplit]
    rw [Finset.sum_add_distrib, ih (c + b (Fin.last m)) (fun k => b k.castSucc),
      ih (c - b (Fin.last m)) (fun k => b k.castSucc)]
    rw [Fin.prod_univ_castSucc, pow_succ, Real.cos_add, Real.cos_sub]
    ring

private lemma abs_cos_le_exp_neg_sq_div_four {y : ℝ} (hy : |y| ≤ 1) :
    |Real.cos y| ≤ Real.exp (-(y ^ 2 / 4)) := by
  have hcos_nonneg : 0 ≤ Real.cos y := by
    apply Real.cos_nonneg_of_mem_Icc
    have hpi : (3 : ℝ) < π := Real.pi_gt_three
    rcases abs_le.mp hy with ⟨h1, h2⟩
    constructor <;> linarith
  rw [abs_of_nonneg hcos_nonneg]
  have h1 : Real.cos y ≤ 1 - y ^ 2 / 4 := by
    have heven : Real.cos y = Real.cos |y| := by
      rcases le_total 0 y with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_nonpos h, Real.cos_neg]
    rw [heven, ← sq_abs y]
    let φ : ℝ → ℝ := fun t => 1 - t ^ 2 / 4 - Real.cos t
    have hmono : MonotoneOn φ (Icc 0 1) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      · exact ((continuous_const.sub ((continuous_pow 2).div_const 4)).sub Real.continuous_cos).continuousOn
      · exact (((differentiable_const _).sub ((differentiable_pow 2).div_const 4)).sub
          Real.differentiable_cos).differentiableOn
      · intro t ht
        rw [interior_Icc] at ht
        have hd : HasDerivAt φ (Real.sin t - t / 2) t := by
          have h1 := ((hasDerivAt_const (𝕜 := ℝ) t (1 : ℝ)).sub
            ((hasDerivAt_pow 2 t).div_const 4)).sub (Real.hasDerivAt_cos t)
          convert h1 using 1; ring
        rw [hd.deriv]
        have hsin := Real.mul_le_sin (le_of_lt ht.1) (by linarith [ht.2, Real.pi_gt_three])
        have hcoef : t / 2 ≤ (2 / π) * t := by
          have : (1 / 2 : ℝ) ≤ 2 / π := by
            rw [div_le_div_iff₀ (by norm_num) Real.pi_pos]; linarith [Real.pi_lt_four]
          have := mul_le_mul_of_nonneg_right this (le_of_lt ht.1)
          linarith
        linarith
    have h0le := hmono (show (0 : ℝ) ∈ Icc 0 1 by norm_num) ⟨abs_nonneg y, hy⟩ (abs_nonneg y)
    dsimp only [φ] at h0le
    rw [zero_pow (by norm_num), zero_div, sub_zero, Real.cos_zero, sub_self] at h0le
    linarith
  have hexp := Real.add_one_le_exp (-(y ^ 2 / 4))
  linarith

private lemma sum_cos_sq_ge {m : ℕ} (hm : 8 ≤ m) {x : ℝ}
    (hx1 : 2 * π / (m : ℝ) ≤ x) (hx2 : x ≤ π - 2 * π / (m : ℝ)) :
    (m : ℝ) / 4 ≤ ∑ k : Fin (m + 1), Real.cos ((k.val : ℝ) * x) ^ 2 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hsum_eq : ∑ k : Fin (m + 1), Real.cos ((k.val : ℝ) * x) ^ 2 =
      ((m : ℝ) + 1) / 2 + (1 / 2) * dirichletCos m (2 * x) := by
    rw [dirichletCos, Fin.sum_univ_eq_sum_range (fun k => Real.cos ((k : ℝ) * x) ^ 2)]
    have hcos_sq : ∀ k : ℕ, Real.cos ((k : ℝ) * x) ^ 2 = (1 + Real.cos ((k : ℝ) * (2 * x))) / 2 := by
      intro k
      have h2 : (k : ℝ) * (2 * x) = 2 * ((k : ℝ) * x) := by ring
      rw [h2, Real.cos_two_mul]
      ring
    simp_rw [hcos_sq]
    rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      mul_one]
    push_cast
    ring
  have hsin_lb : 4 / (m : ℝ) ≤ Real.sin x := by
    by_cases hx : x ≤ π / 2
    · have h1 := Real.mul_le_sin (by linarith [show 0 ≤ 2 * π / (m : ℝ) by positivity]) hx
      have h2 : (2 / π) * (2 * π / (m : ℝ)) = 4 / (m : ℝ) := by field_simp; ring
      have h3 : (2 / π) * (2 * π / (m : ℝ)) ≤ (2 / π) * x :=
        mul_le_mul_of_nonneg_left hx1 (by positivity)
      linarith
    · have h1 := Real.mul_le_sin (by linarith [show 0 ≤ 2 * π / (m : ℝ) by positivity])
        (by linarith : π - x ≤ π / 2)
      rw [Real.sin_pi_sub] at h1
      have h2 : (2 / π) * (2 * π / (m : ℝ)) = 4 / (m : ℝ) := by field_simp; ring
      have h3 : (2 / π) * (2 * π / (m : ℝ)) ≤ (2 / π) * (π - x) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      linarith
  have hsin_pos : 0 < Real.sin x := lt_of_lt_of_le (by positivity) hsin_lb
  have hD := dirichletCos_eq_sin_div m (x := 2 * x) (by simpa using hsin_pos.ne')
  simp only [mul_div_cancel_left₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)] at hD
  have hdiv_ub : |Real.sin (((m : ℝ) + 1 / 2) * (2 * x)) / (2 * Real.sin x)| ≤ (m : ℝ) / 8 := by
    rw [abs_div, abs_of_pos (by positivity : 0 < 2 * Real.sin x)]
    calc |Real.sin (((m : ℝ) + 1 / 2) * (2 * x))| / (2 * Real.sin x)
        ≤ 1 / (2 * (4 / (m : ℝ))) := by
          apply div_le_div₀ (by norm_num) (Real.abs_sin_le_one _) (by positivity) (by linarith)
      _ = (m : ℝ) / 8 := by field_simp; ring
  have hD_lb : 1 / 2 - (m : ℝ) / 8 ≤ dirichletCos m (2 * x) := by
    have := (abs_le.mp hdiv_ub).1
    linarith
  linarith

private lemma exists_good_eps_measure {m : ℕ} (hm : 8 ≤ m) :
    ∃ ε : Fin (m + 1) → Bool,
      (volume (dangerSet m ε)).toReal ≤ 110 * Real.log (m : ℝ) / Real.sqrt (m : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hm8 : (8 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  -- Pointwise probability bound for x ∈ [2π/m, π - 2π/m]
  have hpt : ∀ x ∈ Icc (2 * π / (m : ℝ)) (π - 2 * π / (m : ℝ)),
      (∑ ε : Fin (m + 1) → Bool, (dangerSet m ε).indicator (fun _ => (1 : ℝ)) x) /
        (2 : ℝ) ^ (m + 1) ≤
      16 * π * Real.sqrt π / (x * Real.sqrt (m : ℝ)) := by
    intro x hx
    have hx_pos : 0 < x := lt_of_lt_of_le (by positivity) hx.1
    have hx_lt_pi : x < π := lt_of_le_of_lt hx.2 (by linarith [show 0 < 2 * π / (m : ℝ) by positivity])
    have hsin_pos : 0 < Real.sin (x / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
    let s : ℝ := 1 / (2 * Real.sin (x / 2))
    have hs_ge : 1 / 2 ≤ s := by
      dsimp only [s]
      rw [div_le_div_iff₀ two_pos (by positivity)]
      linarith [Real.sin_le_one (x / 2)]
    let R : ℝ := max s 1
    have hR_ge1 : 1 ≤ R := le_max_right _ _
    have hR_pos : 0 < R := by linarith
    have hs_le_R : s ≤ R := le_max_left _ _
    have hR_le_2s : R ≤ 2 * s := max_le (by linarith) (by linarith)
    let μ : ℝ := (1 / 2) * dirichletCos m x - 1 / 2
    have heps_decomp : ∀ ε : Fin (m + 1) → Bool,
        epsCos m ε x - 1 / 2 =
          μ + ∑ k : Fin (m + 1), if ε k then Real.cos ((k.val : ℝ) * x) / 2
            else -(Real.cos ((k.val : ℝ) * x) / 2) := by
      intro ε
      dsimp only [μ, epsCos, dirichletCos]
      rw [← Fin.sum_univ_eq_sum_range (fun k => Real.cos ((k : ℝ) * x)), Finset.mul_sum]
      have h1 : ∀ k : Fin (m + 1),
          (if ε k then Real.cos ((k.val : ℝ) * x) else 0) =
          1 / 2 * Real.cos ((k.val : ℝ) * x) +
            (if ε k then Real.cos ((k.val : ℝ) * x) / 2 else -(Real.cos ((k.val : ℝ) * x) / 2)) := by
        intro k; cases ε k <;> simp <;> ring
      have h2 := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin (m + 1)))) rfl
        (fun k _ => h1 k)
      rw [h2, Finset.sum_add_distrib]
      ring
    have hind_le : ∀ ε : Fin (m + 1) → Bool,
        (dangerSet m ε).indicator (fun _ => (1 : ℝ)) x ≤
        2 * ∫ t in (-2 : ℝ)..2,
          (1 - |t| / 2) * Real.cos (t * ((epsCos m ε x - 1 / 2) / R)) := by
      intro ε
      have hfk := fejer_kernel_integral ((epsCos m ε x - 1 / 2) / R)
      by_cases hmem : x ∈ dangerSet m ε
      · rw [Set.indicator_of_mem hmem]
        have hle : |(epsCos m ε x - 1 / 2) / R| ≤ 1 := by
          rw [abs_div, abs_of_pos hR_pos, div_le_one hR_pos]
          exact le_trans hmem.2 hs_le_R
        simp only [hle, ↓reduceIte] at hfk
        exact hfk
      · rw [Set.indicator_of_notMem hmem]
        by_cases hle : |(epsCos m ε x - 1 / 2) / R| ≤ 1
        · simp only [hle, ↓reduceIte] at hfk; linarith
        · simp only [hle, ↓reduceIte] at hfk; exact hfk
    have hsum_le : ∑ ε : Fin (m + 1) → Bool, (dangerSet m ε).indicator (fun _ => (1 : ℝ)) x ≤
        2 * ∫ t in (-2 : ℝ)..2,
          (1 - |t| / 2) * ∑ ε : Fin (m + 1) → Bool,
            Real.cos (t * ((epsCos m ε x - 1 / 2) / R)) := by
      calc ∑ ε : Fin (m + 1) → Bool, (dangerSet m ε).indicator (fun _ => (1 : ℝ)) x
          ≤ ∑ ε : Fin (m + 1) → Bool, 2 * ∫ t in (-2 : ℝ)..2,
              (1 - |t| / 2) * Real.cos (t * ((epsCos m ε x - 1 / 2) / R)) :=
            Finset.sum_le_sum (fun ε _ => hind_le ε)
        _ = 2 * ∑ ε : Fin (m + 1) → Bool, ∫ t in (-2 : ℝ)..2,
              (1 - |t| / 2) * Real.cos (t * ((epsCos m ε x - 1 / 2) / R)) :=
            (Finset.mul_sum _ _ _).symm
        _ = 2 * ∫ t in (-2 : ℝ)..2, ∑ ε : Fin (m + 1) → Bool,
              (1 - |t| / 2) * Real.cos (t * ((epsCos m ε x - 1 / 2) / R)) := by
            congr 1
            have hsum_int : ∀ s : Finset (Fin (m + 1) → Bool),
                ∑ ε ∈ s, ∫ t in (-2 : ℝ)..2,
                  (1 - |t| / 2) * Real.cos (t * ((epsCos m ε x - 1 / 2) / R)) =
                ∫ t in (-2 : ℝ)..2, ∑ ε ∈ s,
                  (1 - |t| / 2) * Real.cos (t * ((epsCos m ε x - 1 / 2) / R)) := by
              intro s
              induction s using Finset.cons_induction with
              | empty => simp
              | cons a s ha ih =>
                rw [Finset.sum_cons, ih]
                simp_rw [Finset.sum_cons]
                rw [intervalIntegral.integral_add]
                · exact ((continuous_const.sub (continuous_abs.div_const 2)).mul
                    (Real.continuous_cos.comp (continuous_id.mul continuous_const))).intervalIntegrable (-2) 2
                · exact (show Continuous (fun t : ℝ => ∑ ε ∈ s,
                    (1 - |t| / 2) * Real.cos (t * ((epsCos m ε x - 1 / 2) / R))) by
                    fun_prop).intervalIntegrable (-2) 2
            exact hsum_int Finset.univ
        _ = 2 * ∫ t in (-2 : ℝ)..2,
              (1 - |t| / 2) * ∑ ε : Fin (m + 1) → Bool,
                Real.cos (t * ((epsCos m ε x - 1 / 2) / R)) := by
            congr 1
            apply intervalIntegral.integral_congr
            intro t _; dsimp only; rw [Finset.mul_sum]
    have hcos_eval : ∀ t : ℝ,
        ∑ ε : Fin (m + 1) → Bool, Real.cos (t * ((epsCos m ε x - 1 / 2) / R)) =
        (2 : ℝ) ^ (m + 1) * Real.cos (t * μ / R) *
          ∏ k : Fin (m + 1), Real.cos (t * Real.cos ((k.val : ℝ) * x) / (2 * R)) := by
      intro t
      have harg : ∀ ε : Fin (m + 1) → Bool,
          t * ((epsCos m ε x - 1 / 2) / R) =
          t * μ / R + ∑ k : Fin (m + 1),
            if ε k then t * Real.cos ((k.val : ℝ) * x) / (2 * R)
            else -(t * Real.cos ((k.val : ℝ) * x) / (2 * R)) := by
        intro ε
        rw [heps_decomp ε]
        have h1 : t * ((μ + ∑ k : Fin (m + 1),
            if ε k then Real.cos ((k.val : ℝ) * x) / 2 else -(Real.cos ((k.val : ℝ) * x) / 2)) / R) =
            t * μ / R + ∑ k : Fin (m + 1), (t / R) *
              (if ε k then Real.cos ((k.val : ℝ) * x) / 2 else -(Real.cos ((k.val : ℝ) * x) / 2)) := by
          rw [← Finset.mul_sum]; ring
        rw [h1]
        congr 1
        apply Finset.sum_congr rfl
        intro k _; cases ε k <;> simp <;> ring
      simp_rw [harg]
      exact rademacher_cos_sum (m + 1) (t * μ / R) (fun k => t * Real.cos ((k.val : ℝ) * x) / (2 * R))
    have hprod_le : ∀ t ∈ Icc (-2 : ℝ) 2,
        (1 - |t| / 2) *
          (Real.cos (t * μ / R) *
            ∏ k : Fin (m + 1), Real.cos (t * Real.cos ((k.val : ℝ) * x) / (2 * R))) ≤
        Real.exp (-((m : ℝ) / (64 * R ^ 2)) * t ^ 2) := by
      intro t ht
      have ht_abs : |t| ≤ 2 := abs_le.mpr ht
      have h1mt : 0 ≤ 1 - |t| / 2 := by linarith
      have h1mt_le : 1 - |t| / 2 ≤ 1 := by linarith [abs_nonneg t]
      have hprod_abs : |∏ k : Fin (m + 1), Real.cos (t * Real.cos ((k.val : ℝ) * x) / (2 * R))| ≤
          Real.exp (-((m : ℝ) / (64 * R ^ 2)) * t ^ 2) := by
        rw [Finset.abs_prod]
        calc ∏ k : Fin (m + 1), |Real.cos (t * Real.cos ((k.val : ℝ) * x) / (2 * R))|
            ≤ ∏ k : Fin (m + 1),
                Real.exp (-((t * Real.cos ((k.val : ℝ) * x) / (2 * R)) ^ 2 / 4)) := by
              apply finset_prod_le_prod_of_nonneg (fun _ _ => abs_nonneg _)
              intro k _
              apply abs_cos_le_exp_neg_sq_div_four
              rw [abs_div, abs_mul, abs_of_pos (by positivity : 0 < 2 * R),
                div_le_one (by positivity)]
              have hc := Real.abs_cos_le_one ((k.val : ℝ) * x)
              have hprod2 : |t| * |Real.cos ((k.val : ℝ) * x)| ≤ 2 * 1 :=
                mul_le_mul ht_abs hc (abs_nonneg _) (by norm_num)
              linarith
          _ = Real.exp (∑ k : Fin (m + 1),
                -((t * Real.cos ((k.val : ℝ) * x) / (2 * R)) ^ 2 / 4)) :=
              (Real.exp_sum _ _).symm
          _ ≤ Real.exp (-((m : ℝ) / (64 * R ^ 2)) * t ^ 2) := by
              apply Real.exp_le_exp.mpr
              have hsum_simp : ∑ k : Fin (m + 1),
                  -((t * Real.cos ((k.val : ℝ) * x) / (2 * R)) ^ 2 / 4) =
                  -(t ^ 2 / (16 * R ^ 2)) * ∑ k : Fin (m + 1), Real.cos ((k.val : ℝ) * x) ^ 2 := by
                rw [Finset.mul_sum]
                apply Finset.sum_congr rfl
                intro k _; ring
              rw [hsum_simp]
              have hcs := sum_cos_sq_ge hm hx.1 hx.2
              have hcoef : 0 ≤ t ^ 2 / (16 * R ^ 2) := by positivity
              have := mul_le_mul_of_nonneg_left hcs hcoef
              have hprod_eq : t ^ 2 / (16 * R ^ 2) * ((m : ℝ) / 4) = ((m : ℝ) / (64 * R ^ 2)) * t ^ 2 := by ring
              linarith
      calc (1 - |t| / 2) *
            (Real.cos (t * μ / R) *
              ∏ k : Fin (m + 1), Real.cos (t * Real.cos ((k.val : ℝ) * x) / (2 * R)))
          ≤ |(1 - |t| / 2) *
              (Real.cos (t * μ / R) *
                ∏ k : Fin (m + 1), Real.cos (t * Real.cos ((k.val : ℝ) * x) / (2 * R)))| :=
            le_abs_self _
        _ = (1 - |t| / 2) * (|Real.cos (t * μ / R)| *
              |∏ k : Fin (m + 1), Real.cos (t * Real.cos ((k.val : ℝ) * x) / (2 * R))|) := by
            rw [abs_mul, abs_mul, abs_of_nonneg h1mt]
        _ ≤ 1 * (1 * Real.exp (-((m : ℝ) / (64 * R ^ 2)) * t ^ 2)) := by
            gcongr
            exact Real.abs_cos_le_one _
        _ = Real.exp (-((m : ℝ) / (64 * R ^ 2)) * t ^ 2) := by ring
    have h2pow_pos : (0 : ℝ) < (2 : ℝ) ^ (m + 1) := by positivity
    have hdiv_le : (∑ ε : Fin (m + 1) → Bool, (dangerSet m ε).indicator (fun _ => (1 : ℝ)) x) /
        (2 : ℝ) ^ (m + 1) ≤
        2 * ∫ t in (-2 : ℝ)..2, Real.exp (-((m : ℝ) / (64 * R ^ 2)) * t ^ 2) := by
      rw [div_le_iff₀ h2pow_pos]
      calc ∑ ε : Fin (m + 1) → Bool, (dangerSet m ε).indicator (fun _ => (1 : ℝ)) x
          ≤ 2 * ∫ t in (-2 : ℝ)..2,
              (1 - |t| / 2) * ∑ ε : Fin (m + 1) → Bool,
                Real.cos (t * ((epsCos m ε x - 1 / 2) / R)) := hsum_le
        _ = 2 * ∫ t in (-2 : ℝ)..2,
              (2 : ℝ) ^ (m + 1) * ((1 - |t| / 2) *
                (Real.cos (t * μ / R) *
                  ∏ k : Fin (m + 1), Real.cos (t * Real.cos ((k.val : ℝ) * x) / (2 * R)))) := by
            congr 1
            apply intervalIntegral.integral_congr
            intro t _
            dsimp only
            rw [hcos_eval t]; ring
        _ = (2 * ∫ t in (-2 : ℝ)..2,
              (1 - |t| / 2) *
                (Real.cos (t * μ / R) *
                  ∏ k : Fin (m + 1), Real.cos (t * Real.cos ((k.val : ℝ) * x) / (2 * R)))) *
              (2 : ℝ) ^ (m + 1) := by
            rw [intervalIntegral.integral_const_mul]; ring
        _ ≤ (2 * ∫ t in (-2 : ℝ)..2, Real.exp (-((m : ℝ) / (64 * R ^ 2)) * t ^ 2)) *
              (2 : ℝ) ^ (m + 1) := by
            gcongr
            apply intervalIntegral.integral_mono_on (by norm_num : (-2 : ℝ) ≤ 2)
            · exact (show Continuous (fun t : ℝ => (1 - |t| / 2) *
                (Real.cos (t * μ / R) *
                  ∏ k : Fin (m + 1), Real.cos (t * Real.cos ((k.val : ℝ) * x) / (2 * R)))) by
                fun_prop).intervalIntegrable (-2) 2
            · exact (Real.continuous_exp.comp
                (continuous_const.mul (continuous_pow 2))).intervalIntegrable (-2) 2
            · exact hprod_le
    let b : ℝ := (m : ℝ) / (64 * R ^ 2)
    have hb_pos : 0 < b := by positivity
    have hgauss : ∫ t in (-2 : ℝ)..2, Real.exp (-b * t ^ 2) ≤ Real.sqrt (π / b) := by
      have h1 : ∫ t in (-2 : ℝ)..2, Real.exp (-b * t ^ 2) =
          ∫ t in Ioc (-2 : ℝ) 2, Real.exp (-b * t ^ 2) :=
        intervalIntegral.integral_of_le (by norm_num : (-2 : ℝ) ≤ 2)
      rw [h1]
      calc ∫ t in Ioc (-2 : ℝ) 2, Real.exp (-b * t ^ 2)
          ≤ ∫ t : ℝ, Real.exp (-b * t ^ 2) :=
            setIntegral_le_integral (integrable_exp_neg_mul_sq hb_pos)
              (Filter.Eventually.of_forall (fun t => (Real.exp_pos _).le))
        _ = Real.sqrt (π / b) := integral_gaussian b
    have hsqrt_eq : Real.sqrt (π / b) = 8 * R * Real.sqrt π / Real.sqrt (m : ℝ) := by
      dsimp only [b]
      rw [div_div_eq_mul_div, Real.sqrt_div (by positivity),
        Real.sqrt_mul (by positivity : 0 ≤ π),
        show (64 : ℝ) * R ^ 2 = (8 * R) ^ 2 by ring,
        Real.sqrt_sq (by positivity : 0 ≤ 8 * R)]
      ring
    have hsin_lb : x / π ≤ Real.sin (x / 2) := by
      have h1 := Real.mul_le_sin (x := x / 2) (by linarith) (by linarith)
      have h2 : (2 / π) * (x / 2) = x / π := by field_simp
      linarith
    have hR_ub : R ≤ π / x := by
      calc R ≤ 2 * s := hR_le_2s
        _ = 1 / Real.sin (x / 2) := by dsimp only [s]; field_simp
        _ ≤ 1 / (x / π) := div_le_div_of_nonneg_left zero_le_one (by positivity) hsin_lb
        _ = π / x := by field_simp
    calc (∑ ε : Fin (m + 1) → Bool, (dangerSet m ε).indicator (fun _ => (1 : ℝ)) x) /
          (2 : ℝ) ^ (m + 1)
        ≤ 2 * ∫ t in (-2 : ℝ)..2, Real.exp (-b * t ^ 2) := hdiv_le
      _ ≤ 2 * Real.sqrt (π / b) := by linarith
      _ = 16 * R * Real.sqrt π / Real.sqrt (m : ℝ) := by rw [hsqrt_eq]; ring
      _ ≤ 16 * (π / x) * Real.sqrt π / Real.sqrt (m : ℝ) := by gcongr
      _ = 16 * π * Real.sqrt π / (x * Real.sqrt (m : ℝ)) := by ring
  -- Integrate over x ∈ Ioc 0 π and swap finite sum and integral
  have hint_eps : ∀ ε : Fin (m + 1) → Bool,
      IntegrableOn (fun x => (dangerSet m ε).indicator (fun _ => (1 : ℝ)) x) (Ioc (0 : ℝ) π) volume := by
    intro ε
    have hmeas : Measurable (fun x : ℝ => (dangerSet m ε).indicator (fun _ => (1 : ℝ)) x) :=
      measurable_const.indicator (measurableSet_dangerSet m ε)
    refine Integrable.mono' (g := fun _ : ℝ => (1 : ℝ)) (integrableOn_const (by simp))
      hmeas.aestronglyMeasurable (Filter.Eventually.of_forall (fun x => ?_))
    by_cases hx : x ∈ dangerSet m ε <;> simp [hx]
  have hvol_eq : ∀ ε : Fin (m + 1) → Bool,
      (volume (dangerSet m ε)).toReal =
      ∫ x in Ioc (0 : ℝ) π, (dangerSet m ε).indicator (fun _ => (1 : ℝ)) x := by
    intro ε
    rw [integral_indicator (measurableSet_dangerSet m ε), setIntegral_const, smul_eq_mul, mul_one]
    have hsub : dangerSet m ε ⊆ Ioc (0 : ℝ) π := fun x hx => hx.1
    rw [Measure.real, Measure.restrict_apply (measurableSet_dangerSet m ε), Set.inter_eq_left.mpr hsub]
  let g_avg : ℝ → ℝ := fun x =>
    (∑ ε : Fin (m + 1) → Bool, (dangerSet m ε).indicator (fun _ => (1 : ℝ)) x) / (2 : ℝ) ^ (m + 1)
  have hsum_int_set : ∀ s : Finset (Fin (m + 1) → Bool),
      IntegrableOn (fun x => ∑ ε ∈ s, (dangerSet m ε).indicator (fun _ => (1 : ℝ)) x) (Ioc (0 : ℝ) π) volume ∧
      ∑ ε ∈ s, ∫ x in Ioc (0 : ℝ) π, (dangerSet m ε).indicator (fun _ => (1 : ℝ)) x =
      ∫ x in Ioc (0 : ℝ) π, ∑ ε ∈ s, (dangerSet m ε).indicator (fun _ => (1 : ℝ)) x := by
    intro s
    induction s using Finset.cons_induction with
    | empty =>
      refine ⟨by simp, by simp⟩
    | cons a s ha ih =>
      refine ⟨?_, ?_⟩
      · simp_rw [Finset.sum_cons]
        exact (hint_eps a).add ih.1
      · rw [Finset.sum_cons, ih.2]
        simp_rw [Finset.sum_cons]
        exact (integral_add (hint_eps a) ih.1).symm
  have havg_eq : (∑ ε : Fin (m + 1) → Bool, (volume (dangerSet m ε)).toReal) / (2 : ℝ) ^ (m + 1) =
      ∫ x in Ioc (0 : ℝ) π, g_avg x := by
    simp_rw [hvol_eq]
    rw [(hsum_int_set Finset.univ).2, ← integral_div]
  have hg_int : IntegrableOn g_avg (Ioc (0 : ℝ) π) volume := by
    exact (hsum_int_set Finset.univ).1.div_const _
  have hg_le1 : ∀ x : ℝ, g_avg x ≤ 1 := by
    intro x
    dsimp only [g_avg]
    rw [div_le_one (by positivity : (0 : ℝ) < (2 : ℝ) ^ (m + 1))]
    calc ∑ ε : Fin (m + 1) → Bool, (dangerSet m ε).indicator (fun _ => (1 : ℝ)) x
        ≤ ∑ _ε : Fin (m + 1) → Bool, (1 : ℝ) := by
          apply Finset.sum_le_sum
          intro ε _; by_cases hx : x ∈ dangerSet m ε <;> simp [hx]
      _ = (2 : ℝ) ^ (m + 1) := by simp
  let a1 : ℝ := 2 * π / (m : ℝ)
  let a2 : ℝ := π - 2 * π / (m : ℝ)
  have ha1_pos : 0 < a1 := by positivity
  have ha1_le_a2 : a1 ≤ a2 := by
    dsimp only [a1, a2]
    have h1 : 4 * π / (m : ℝ) ≤ π := by
      rw [div_le_iff₀ hm_pos]; nlinarith [Real.pi_pos]
    have h2 : 2 * π / (m : ℝ) + 2 * π / (m : ℝ) = 4 * π / (m : ℝ) := by ring
    linarith
  have ha2_le_pi : a2 ≤ π := by dsimp only [a2]; linarith
  have hi1 : IntervalIntegrable g_avg volume 0 a1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ha1_pos.le).mpr
      (hg_int.mono_set (Ioc_subset_Ioc le_rfl (le_trans ha1_le_a2 ha2_le_pi)))
  have hi2 : IntervalIntegrable g_avg volume a1 a2 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ha1_le_a2).mpr
      (hg_int.mono_set (Ioc_subset_Ioc ha1_pos.le ha2_le_pi))
  have hi3 : IntervalIntegrable g_avg volume a2 π :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ha2_le_pi).mpr
      (hg_int.mono_set (Ioc_subset_Ioc (le_trans ha1_pos.le ha1_le_a2) le_rfl))
  have hsplit_int : ∫ x in Ioc (0 : ℝ) π, g_avg x =
      (∫ x in (0 : ℝ)..a1, g_avg x) + (∫ x in a1..a2, g_avg x) + (∫ x in a2..π, g_avg x) := by
    rw [← intervalIntegral.integral_of_le Real.pi_pos.le]
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi1.trans hi2) hi3,
      ← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
  have hint1 : ∫ x in (0 : ℝ)..a1, g_avg x ≤ a1 := by
    have h1 : ∫ x in (0 : ℝ)..a1, g_avg x ≤ ∫ _x in (0 : ℝ)..a1, (1 : ℝ) :=
      intervalIntegral.integral_mono_on ha1_pos.le hi1
        intervalIntegrable_const (fun x _ => hg_le1 x)
    simpa using h1
  have hint3 : ∫ x in a2..π, g_avg x ≤ a1 := by
    have h1 : ∫ x in a2..π, g_avg x ≤ ∫ _x in a2..π, (1 : ℝ) :=
      intervalIntegral.integral_mono_on ha2_le_pi hi3
        intervalIntegrable_const (fun x _ => hg_le1 x)
    have h2 : ∫ _x in a2..π, (1 : ℝ) = a1 := by simp [a1, a2]
    linarith
  have hint2 : ∫ x in a1..a2, g_avg x ≤
      (16 * π * Real.sqrt π / Real.sqrt (m : ℝ)) * Real.log (m : ℝ) := by
    have hmono : ∫ x in a1..a2, g_avg x ≤
        ∫ x in a1..a2, (16 * π * Real.sqrt π / Real.sqrt (m : ℝ)) * x⁻¹ := by
      apply intervalIntegral.integral_mono_on ha1_le_a2 hi2
      · exact (intervalIntegral.intervalIntegrable_inv
          (fun x hx => by
            rw [Set.uIcc_of_le ha1_le_a2] at hx
            dsimp only [id]
            linarith [hx.1, ha1_pos])
          continuousOn_id).const_mul _
      · intro x hx
        have := hpt x hx
        have heq : (16 * π * Real.sqrt π / Real.sqrt (m : ℝ)) * x⁻¹ =
            16 * π * Real.sqrt π / (x * Real.sqrt (m : ℝ)) := by ring
        rw [heq]; exact this
    have hlog : ∫ x in a1..a2, x⁻¹ = Real.log (a2 / a1) :=
      integral_inv_of_pos ha1_pos (lt_of_lt_of_le ha1_pos ha1_le_a2)
    have hlog_le : Real.log (a2 / a1) ≤ Real.log (m : ℝ) := by
      apply Real.log_le_log (div_pos (lt_of_lt_of_le ha1_pos ha1_le_a2) ha1_pos)
      rw [div_le_iff₀ ha1_pos]
      dsimp only [a1, a2]
      have : 2 * π / (m : ℝ) * (m : ℝ) = 2 * π := by field_simp
      linarith [Real.pi_pos]
    rw [intervalIntegral.integral_const_mul, hlog] at hmono
    exact le_trans hmono (mul_le_mul_of_nonneg_left hlog_le (by positivity))
  have htotal : (∑ ε : Fin (m + 1) → Bool, (volume (dangerSet m ε)).toReal) / (2 : ℝ) ^ (m + 1) ≤
      110 * Real.log (m : ℝ) / Real.sqrt (m : ℝ) := by
    rw [havg_eq, hsplit_int]
    have hlog_ge1 : 1 ≤ Real.log (m : ℝ) := by
      have he : Real.exp 1 ≤ (m : ℝ) := by linarith [Real.exp_one_lt_d9]
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log (m : ℝ) := Real.log_le_log (Real.exp_pos 1) he
    have hsqrt_le : Real.sqrt (m : ℝ) ≤ (m : ℝ) := by
      calc Real.sqrt (m : ℝ) ≤ Real.sqrt ((m : ℝ) ^ 2) :=
            Real.sqrt_le_sqrt (by nlinarith)
        _ = (m : ℝ) := Real.sqrt_sq hm_pos.le
    have h2a1 : 2 * a1 ≤ 16 * Real.log (m : ℝ) / Real.sqrt (m : ℝ) := by
      dsimp only [a1]
      have h1 : 2 * (2 * π / (m : ℝ)) = 4 * π / (m : ℝ) := by ring
      rw [h1]
      have hpi4 : π < 4 := Real.pi_lt_four
      calc 4 * π / (m : ℝ) ≤ 16 / (m : ℝ) := by gcongr; linarith
        _ ≤ 16 / Real.sqrt (m : ℝ) := div_le_div_of_nonneg_left (by norm_num) (Real.sqrt_pos.mpr hm_pos) hsqrt_le
        _ ≤ 16 * Real.log (m : ℝ) / Real.sqrt (m : ℝ) := by
            apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
            linarith
    have hpi_const : 16 * π * Real.sqrt π ≤ 92 := by
      have hpi_ub : π < 3.15 := Real.pi_lt_d2
      have hsqrt_pi : Real.sqrt π ≤ 1.8 := by
        rw [Real.sqrt_le_left (by norm_num)]; linarith
      nlinarith [Real.pi_pos, Real.sqrt_nonneg π]
    have hmid : (16 * π * Real.sqrt π / Real.sqrt (m : ℝ)) * Real.log (m : ℝ) ≤
        92 * Real.log (m : ℝ) / Real.sqrt (m : ℝ) := by
      have : (16 * π * Real.sqrt π / Real.sqrt (m : ℝ)) * Real.log (m : ℝ) =
          (16 * π * Real.sqrt π) * (Real.log (m : ℝ) / Real.sqrt (m : ℝ)) := by ring
      rw [this]
      have hnonneg : 0 ≤ Real.log (m : ℝ) / Real.sqrt (m : ℝ) := by positivity
      calc (16 * π * Real.sqrt π) * (Real.log (m : ℝ) / Real.sqrt (m : ℝ))
          ≤ 92 * (Real.log (m : ℝ) / Real.sqrt (m : ℝ)) :=
            mul_le_mul_of_nonneg_right hpi_const hnonneg
        _ = 92 * Real.log (m : ℝ) / Real.sqrt (m : ℝ) := by ring
    have hsum_coef : 16 * Real.log (m : ℝ) / Real.sqrt (m : ℝ) +
        92 * Real.log (m : ℝ) / Real.sqrt (m : ℝ) ≤
        110 * Real.log (m : ℝ) / Real.sqrt (m : ℝ) := by
      have hnonneg : 0 ≤ Real.log (m : ℝ) / Real.sqrt (m : ℝ) := by positivity
      have h1 : 16 * Real.log (m : ℝ) / Real.sqrt (m : ℝ) +
          92 * Real.log (m : ℝ) / Real.sqrt (m : ℝ) =
          108 * (Real.log (m : ℝ) / Real.sqrt (m : ℝ)) := by ring
      have h2 : 110 * Real.log (m : ℝ) / Real.sqrt (m : ℝ) =
          110 * (Real.log (m : ℝ) / Real.sqrt (m : ℝ)) := by ring
      linarith
    linarith
  have hsum_le_card : ∑ ε : Fin (m + 1) → Bool, (volume (dangerSet m ε)).toReal ≤
      ∑ _ε : Fin (m + 1) → Bool, (110 * Real.log (m : ℝ) / Real.sqrt (m : ℝ)) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    have := (div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ (m + 1))).mp htotal
    linarith
  obtain ⟨ε, _, hε⟩ := Finset.exists_le_of_sum_le (Finset.univ_nonempty) hsum_le_card
  exact ⟨ε, hε⟩

/-! ### Module 5: Final Assembly for `Green82.green_82_upper_bound` -/

private lemma dirichlet_zeros_on_Ico_card_le {N : ℕ} (hN : 2 ≤ N) :
    ({θ : ℝ | θ ∈ Ico 0 1 ∧ ∑ k ∈ Finset.range N, Real.cos (2 * π * (k : ℝ) * θ) = 0} :
      Set ℝ).ncard ≤ 2 * N := by
  let Z1 : Finset ℝ := (Finset.range N).image (fun k : ℕ => (k : ℝ) / (N : ℝ))
  let Z2 : Finset ℝ := (Finset.range N).image (fun k : ℕ => ((k : ℝ) + 1 / 2) / ((N - 1 : ℕ) : ℝ))
  have hsub : {θ : ℝ | θ ∈ Ico 0 1 ∧ ∑ k ∈ Finset.range N, Real.cos (2 * π * (k : ℝ) * θ) = 0} ⊆
      ↑(Z1 ∪ Z2) := by
    intro θ hθ
    rcases hθ with ⟨⟨hθ0, hθ1⟩, hsum0⟩
    have hθ_pos : 0 < θ := by
      refine lt_of_le_of_ne hθ0 ?_
      intro h0
      subst h0
      simp only [mul_zero, Real.cos_zero, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        mul_one, Nat.cast_eq_zero] at hsum0
      omega
    have hD_eq : ∑ k ∈ Finset.range N, Real.cos (2 * π * (k : ℝ) * θ) =
        dirichletCos (N - 1) (2 * π * θ) := by
      unfold dirichletCos
      have hN1 : N - 1 + 1 = N := by omega
      rw [hN1]
      apply Finset.sum_congr rfl
      intro k _; congr 1; ring
    rw [hD_eq] at hsum0
    have hsin_pos : 0 < Real.sin (π * θ) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
    have hD := dirichletCos_eq_sin_div (N - 1) (x := 2 * π * θ) (by
      have h : 2 * π * θ / 2 = π * θ := by ring
      rw [h]
      exact hsin_pos.ne')
    rw [hsum0] at hD
    have h2pi2 : 2 * π * θ / 2 = π * θ := by ring
    rw [h2pi2] at hD
    have hsum_sin : Real.sin (((N - 1 : ℕ) + 1 / 2 : ℝ) * (2 * π * θ)) + Real.sin (π * θ) = 0 := by
      have hne : 2 * Real.sin (π * θ) ≠ 0 := (mul_pos two_pos hsin_pos).ne'
      have h1 : (Real.sin (((N - 1 : ℕ) + 1 / 2 : ℝ) * (2 * π * θ)) + Real.sin (π * θ)) /
          (2 * Real.sin (π * θ)) = 0 := by
        rw [add_div]
        have : Real.sin (π * θ) / (2 * Real.sin (π * θ)) = 1 / 2 := by field_simp [hsin_pos.ne']
        linarith
      exact (div_eq_zero_iff.mp h1).resolve_right hne
    have hprod0 : Real.sin ((N : ℝ) * π * θ) * Real.cos (((N - 1 : ℕ) : ℝ) * π * θ) = 0 := by
      have h1 : (((N - 1 : ℕ) + 1 / 2 : ℝ) * (2 * π * θ)) =
          (N : ℝ) * π * θ + ((N - 1 : ℕ) : ℝ) * π * θ := by
        have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
          simpa using (Nat.cast_sub (by omega : 1 ≤ N) : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - (1 : ℕ))
        rw [hcast]; ring
      have h2 : π * θ = (N : ℝ) * π * θ - ((N - 1 : ℕ) : ℝ) * π * θ := by
        have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
          simpa using (Nat.cast_sub (by omega : 1 ≤ N) : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - (1 : ℕ))
        rw [hcast]; ring
      rw [h1, h2, Real.sin_add, Real.sin_sub] at hsum_sin
      linarith
    rw [Finset.coe_union]
    rcases mul_eq_zero.mp hprod0 with hs0 | hc0
    · left
      rw [Real.sin_eq_zero_iff] at hs0
      rcases hs0 with ⟨k, hk⟩
      have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
      have hk_eq : (k : ℝ) = (N : ℝ) * θ := by
        have : (k : ℝ) * π = (N : ℝ) * θ * π := by linarith
        exact mul_right_cancel₀ Real.pi_pos.ne' this
      have hk_pos : 0 < k := by
        have : (0 : ℝ) < (k : ℝ) := by rw [hk_eq]; positivity
        exact_mod_cast this
      have hk_lt : k < (N : ℤ) := by
        have : (k : ℝ) < (N : ℝ) := by rw [hk_eq]; nlinarith
        exact_mod_cast this
      refine Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨k.toNat, Finset.mem_range.mpr (by omega), ?_⟩)
      have hk_nat : (k.toNat : ℝ) = (k : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg (by omega)
      rw [hk_nat, hk_eq]
      field_simp
    · right
      rw [Real.cos_eq_zero_iff] at hc0
      rcases hc0 with ⟨k, hk⟩
      have hNm1_pos : (0 : ℝ) < ((N - 1 : ℕ) : ℝ) := by
        have : 1 ≤ N - 1 := by omega
        positivity
      have hk_eq : (k : ℝ) + 1 / 2 = ((N - 1 : ℕ) : ℝ) * θ := by
        have : ((2 * (k : ℝ) + 1) * π / 2) = (((k : ℝ) + 1 / 2) * π) := by ring
        have h1 : ((k : ℝ) + 1 / 2) * π = (((N - 1 : ℕ) : ℝ) * θ) * π := by linarith
        exact mul_right_cancel₀ Real.pi_pos.ne' h1
      have hk_nonneg : 0 ≤ k := by
        have : (-1 : ℝ) < (k : ℝ) := by
          have : 0 < ((N - 1 : ℕ) : ℝ) * θ := by positivity
          linarith
        have : (-1 : ℤ) < k := by exact_mod_cast this
        omega
      have hk_lt : k < (N : ℤ) := by
        have : (k : ℝ) < (N : ℝ) := by
          have h1 : ((N - 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.sub_le N 1
          nlinarith
        exact_mod_cast this
      refine Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨k.toNat, Finset.mem_range.mpr (by omega), ?_⟩)
      have hk_nat : (k.toNat : ℝ) = (k : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg hk_nonneg
      rw [hk_nat, hk_eq]
      field_simp
  calc ({θ : ℝ | θ ∈ Ico 0 1 ∧ ∑ k ∈ Finset.range N, Real.cos (2 * π * (k : ℝ) * θ) = 0} :
        Set ℝ).ncard
      ≤ (↑(Z1 ∪ Z2) : Set ℝ).ncard := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    _ = (Z1 ∪ Z2).card := Set.ncard_coe_finset _
    _ ≤ Z1.card + Z2.card := Finset.card_union_le _ _
    _ ≤ N + N := add_le_add (le_trans Finset.card_image_le (by simp))
        (le_trans Finset.card_image_le (by simp))
    _ = 2 * N := by ring

private lemma exists_threshold_N0 (L : ℝ) :
    ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
      16 ≤ N ∧
      16 ≤ ((N : ℝ) * Real.log (N : ℝ)) ^ (2 / 3 : ℝ) ∧
      ((N : ℝ) * Real.log (N : ℝ)) ^ (2 / 3 : ℝ) ≤ ((N - 1 : ℕ) : ℝ) ∧
      (2 : ℝ) * (((N : ℝ) * Real.log (N : ℝ)) ^ (2 / 3 : ℝ) + 1) ^ 6 <
        ((1 / 640 : ℝ) / (16 * π)) * ((N - 1 : ℕ) : ℝ) ^ 5 ∧
      L / ((N - 1 : ℕ) : ℝ) + (1 / 640 : ℝ) / ((N - 1 : ℕ) : ℝ) ≤ π := by
  have hev_N : ∀ᶠ N : ℕ in atTop,
      16 ≤ N ∧
      16 ≤ ((N : ℝ) * Real.log (N : ℝ)) ^ (2 / 3 : ℝ) ∧
      ((N : ℝ) * Real.log (N : ℝ)) ^ (2 / 3 : ℝ) ≤ ((N - 1 : ℕ) : ℝ) ∧
      (2 : ℝ) * (((N : ℝ) * Real.log (N : ℝ)) ^ (2 / 3 : ℝ) + 1) ^ 6 <
        ((1 / 640 : ℝ) / (16 * π)) * ((N - 1 : ℕ) : ℝ) ^ 5 ∧
      L / ((N - 1 : ℕ) : ℝ) + (1 / 640 : ℝ) / ((N - 1 : ℕ) : ℝ) ≤ π := by
    have hlog_o : (fun x : ℝ => Real.log x) =o[atTop] (fun x : ℝ => x ^ (1 / 8 : ℝ)) :=
      isLittleO_log_rpow_atTop (by norm_num)
    have hlog_ev : ∀ᶠ x : ℝ in atTop, Real.log x ≤ x ^ (1 / 8 : ℝ) := by
      filter_upwards [hlog_o.bound (show (0 : ℝ) < 1 by norm_num),
        eventually_ge_atTop (1 : ℝ)] with x hx hx1
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hx1),
        abs_of_nonneg (Real.rpow_nonneg (by linarith) _), one_mul] at hx
      exact hx
    have hlog_nat : ∀ᶠ N : ℕ in atTop, Real.log (N : ℝ) ≤ (N : ℝ) ^ (1 / 8 : ℝ) :=
      tendsto_natCast_atTop_atTop.eventually hlog_ev
    have hlog_ge1 : ∀ᶠ N : ℕ in atTop, 1 ≤ Real.log (N : ℝ) := by
      filter_upwards [eventually_ge_atTop 3] with N hN
      have h3 : Real.exp 1 ≤ (N : ℝ) := by
        have : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
        linarith [Real.exp_one_lt_d9]
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log (N : ℝ) := Real.log_le_log (Real.exp_pos 1) h3
    have hrpow_big : ∀ᶠ N : ℕ in atTop,
        (2 : ℝ) * ((2 : ℝ) * (N : ℝ) ^ (3 / 4 : ℝ)) ^ 6 <
          ((1 / 640 : ℝ) / (16 * π)) * ((N : ℝ) / 2) ^ 5 := by
      have h1 : ∀ᶠ x : ℝ in atTop,
          (2 : ℝ) * ((2 : ℝ) * x ^ (3 / 4 : ℝ)) ^ 6 <
            ((1 / 640 : ℝ) / (16 * π)) * (x / 2) ^ 5 := by
        let K0 : ℝ := 128 * 32 * 640 * 16 * π
        filter_upwards [eventually_gt_atTop (max 1 (K0 ^ 2))] with x hx
        have hx1 : 1 < x := lt_of_le_of_lt (le_max_left _ _) hx
        have hx_pos : 0 < x := by linarith
        have hxK : K0 < x ^ (1 / 2 : ℝ) := by
          have hK_pos : 0 < K0 := by positivity
          have h2 : K0 ^ 2 < x := lt_of_le_of_lt (le_max_right _ _) hx
          calc K0 = (K0 ^ 2) ^ (1 / 2 : ℝ) := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul hK_pos.le]; norm_num
            _ < x ^ (1 / 2 : ℝ) := Real.rpow_lt_rpow (by positivity) h2 (by norm_num)
        have hlhs : (2 : ℝ) * ((2 : ℝ) * x ^ (3 / 4 : ℝ)) ^ 6 = 128 * x ^ (9 / 2 : ℝ) := by
          rw [mul_pow, ← Real.rpow_natCast (x ^ (3 / 4 : ℝ)), ← Real.rpow_mul hx_pos.le]
          norm_num; ring
        have hrhs : ((1 / 640 : ℝ) / (16 * π)) * (x / 2) ^ 5 =
            x ^ (5 : ℝ) / (32 * 640 * 16 * π) := by
          have hx5n : x ^ (5 : ℝ) = x ^ (5 : ℕ) := Real.rpow_natCast x 5
          rw [hx5n]; ring
        rw [hlhs, hrhs]
        have hx5 : x ^ (5 : ℝ) = x ^ (9 / 2 : ℝ) * x ^ (1 / 2 : ℝ) := by
          rw [← Real.rpow_add hx_pos]; norm_num
        rw [hx5]
        have hpos9 : 0 < x ^ (9 / 2 : ℝ) := Real.rpow_pos_of_pos hx_pos _
        have hden : 0 < 32 * 640 * 16 * π := by positivity
        rw [lt_div_iff₀ hden]
        have hK_eq : 128 * x ^ (9 / 2 : ℝ) * (32 * 640 * 16 * π) = x ^ (9 / 2 : ℝ) * K0 := by
          dsimp only [K0]; ring
        rw [hK_eq]
        exact mul_lt_mul_of_pos_left hxK hpos9
      exact tendsto_natCast_atTop_atTop.eventually h1
    have hN_large : ∀ᶠ N : ℕ in atTop,
        64 ≤ N ∧ (L + 1) / ((N - 1 : ℕ) : ℝ) ≤ π ∧ (N : ℝ) ^ (3 / 4 : ℝ) ≤ ((N - 1 : ℕ) : ℝ) := by
      have hN1 : ∀ᶠ N : ℕ in atTop, 64 ≤ N := eventually_ge_atTop 64
      have hN2 : ∀ᶠ N : ℕ in atTop, (L + 1) / ((N - 1 : ℕ) : ℝ) ≤ π := by
        filter_upwards [eventually_ge_atTop (Nat.ceil ((L + 1) / π) + 2)] with N hN
        have hNm1_pos : (0 : ℝ) < ((N - 1 : ℕ) : ℝ) := by
          have : 1 ≤ N - 1 := by omega
          positivity
        rw [div_le_iff₀ hNm1_pos]
        have hceil : (L + 1) / π ≤ ((N - 1 : ℕ) : ℝ) := by
          have h1 : Nat.ceil ((L + 1) / π) ≤ N - 1 := by omega
          exact le_trans (Nat.le_ceil _) (by exact_mod_cast h1)
        have hmul := (div_le_iff₀ Real.pi_pos).mp hceil
        linarith
      have hN3 : ∀ᶠ N : ℕ in atTop, (N : ℝ) ^ (3 / 4 : ℝ) ≤ ((N - 1 : ℕ) : ℝ) := by
        filter_upwards [eventually_ge_atTop 64] with N hN
        have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
        have hN64 : (64 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
        have h2 : (2 : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) := by
          calc (2 : ℝ) = (16 : ℝ) ^ (1 / 4 : ℝ) := by
                have : (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) := by norm_num
                rw [this, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
            _ ≤ (N : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (by norm_num) (by linarith) (by norm_num)
        have hprod : (N : ℝ) ^ (3 / 4 : ℝ) * 2 ≤ (N : ℝ) := by
          calc (N : ℝ) ^ (3 / 4 : ℝ) * 2
              ≤ (N : ℝ) ^ (3 / 4 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) :=
                mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hN_pos.le _)
            _ = (N : ℝ) := by rw [← Real.rpow_add hN_pos]; norm_num
        have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
          simpa using (Nat.cast_sub (by omega : 1 ≤ N) : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - (1 : ℕ))
        rw [hcast]; linarith
      filter_upwards [hN1, hN2, hN3] with N h1 h2 h3 using ⟨h1, h2, h3⟩
    filter_upwards [hlog_nat, hlog_ge1, hrpow_big, hN_large] with N hlog hlog1 hgap_big ⟨h64, hLpi, h34⟩
    have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
    have hN64 : (64 : ℝ) ≤ (N : ℝ) := by exact_mod_cast h64
    have hNlog_ub : ((N : ℝ) * Real.log (N : ℝ)) ^ (2 / 3 : ℝ) ≤ (N : ℝ) ^ (3 / 4 : ℝ) := by
      calc ((N : ℝ) * Real.log (N : ℝ)) ^ (2 / 3 : ℝ)
          ≤ ((N : ℝ) * (N : ℝ) ^ (1 / 8 : ℝ)) ^ (2 / 3 : ℝ) := by
            apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
            exact mul_le_mul_of_nonneg_left hlog hN_pos.le
        _ = ((N : ℝ) ^ (9 / 8 : ℝ)) ^ (2 / 3 : ℝ) := by
            congr 1
            have h98 : (N : ℝ) * (N : ℝ) ^ (1 / 8 : ℝ) = (N : ℝ) ^ (9 / 8 : ℝ) := by
              conv_lhs => arg 1; rw [← Real.rpow_one (N : ℝ)]
              rw [← Real.rpow_add hN_pos]; norm_num
            exact h98
        _ = (N : ℝ) ^ (3 / 4 : ℝ) := by
            rw [← Real.rpow_mul hN_pos.le]; norm_num
    have h16_le : 16 ≤ ((N : ℝ) * Real.log (N : ℝ)) ^ (2 / 3 : ℝ) := by
      calc (16 : ℝ) = (64 : ℝ) ^ (2 / 3 : ℝ) := by
            have : (64 : ℝ) = (4 : ℝ) ^ (3 : ℕ) := by norm_num
            rw [this, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
        _ ≤ ((N : ℝ) * Real.log (N : ℝ)) ^ (2 / 3 : ℝ) := by
            apply Real.rpow_le_rpow (by norm_num) _ (by norm_num)
            nlinarith
    have hNm1_ge : (N : ℝ) / 2 ≤ ((N - 1 : ℕ) : ℝ) := by
      have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
        simpa using (Nat.cast_sub (by omega : 1 ≤ N) : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - (1 : ℕ))
      rw [hcast]; linarith
    refine ⟨by omega, h16_le, le_trans hNlog_ub h34, ?_, ?_⟩
    · have h1 : ((N : ℝ) * Real.log (N : ℝ)) ^ (2 / 3 : ℝ) + 1 ≤ 2 * (N : ℝ) ^ (3 / 4 : ℝ) := by
        have : (1 : ℝ) ≤ (N : ℝ) ^ (3 / 4 : ℝ) := by linarith
        linarith
      have hlhs : (2 : ℝ) * (((N : ℝ) * Real.log (N : ℝ)) ^ (2 / 3 : ℝ) + 1) ^ 6 ≤
          (2 : ℝ) * (2 * (N : ℝ) ^ (3 / 4 : ℝ)) ^ 6 := by
        gcongr
      have hrhs : ((1 / 640 : ℝ) / (16 * π)) * ((N : ℝ) / 2) ^ 5 ≤
          ((1 / 640 : ℝ) / (16 * π)) * ((N - 1 : ℕ) : ℝ) ^ 5 := by
        gcongr
      linarith
    · have h1 : L / ((N - 1 : ℕ) : ℝ) + (1 / 640 : ℝ) / ((N - 1 : ℕ) : ℝ) =
          (L + 1 / 640) / ((N - 1 : ℕ) : ℝ) := by ring
      rw [h1]
      have hNm1_pos : (0 : ℝ) < ((N - 1 : ℕ) : ℝ) := by
        have : 1 ≤ N - 1 := by omega
        positivity
      calc (L + 1 / 640) / ((N - 1 : ℕ) : ℝ)
          ≤ (L + 1) / ((N - 1 : ℕ) : ℝ) := div_le_div_of_nonneg_right (by norm_num) hNm1_pos.le
        _ ≤ π := hLpi
  exact Filter.eventually_atTop.mp hev_N

private lemma build_perturbed_set {N m n : ℕ} (ε : Fin (m + 1) → Bool)
    (hmn : m ≤ n) (hN : 1 ≤ N)
    (hn_eq : n + 1 = N + (Finset.univ.filter (fun k : Fin (m + 1) => ε k = true)).card) :
    ∃ (A_nat : Finset ℕ) (A : Finset ℤ),
      A.card = N ∧
      A_nat.Nonempty ∧
      (∀ a ∈ A_nat, a ≤ n) ∧
      (∀ x : ℝ, ∑ a ∈ A_nat, Real.cos ((a : ℝ) * x) = dirichletCos n x - epsCos m ε x) ∧
      (∀ x : ℝ, ∑ a ∈ A, Real.cos ((a : ℝ) * x) = dirichletCos n x - epsCos m ε x) := by
  let A_nat : Finset ℕ := (Finset.range (n + 1)).filter (fun k =>
    if hk : k < m + 1 then !(ε ⟨k, hk⟩) else true)
  let B_nat : Finset ℕ := (Finset.range (n + 1)).filter (fun k =>
    if hk : k < m + 1 then ε ⟨k, hk⟩ else false)
  let A : Finset ℤ := A_nat.image Int.ofNat
  have hdisj : Disjoint A_nat B_nat := by
    rw [Finset.disjoint_left]
    intro k hkA hkB
    have h1 := (Finset.mem_filter.mp hkA).2
    have h2 := (Finset.mem_filter.mp hkB).2
    by_cases hk : k < m + 1
    · simp only [hk, ↓reduceDIte] at h1 h2
      cases hε : ε ⟨k, hk⟩ <;> simp [hε] at h1 h2
    · simp only [hk, ↓reduceDIte] at h2
      exact Bool.false_ne_true h2
  have hunion : A_nat ∪ B_nat = Finset.range (n + 1) := by
    ext k
    simp only [A_nat, B_nat, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro hk
      by_cases hlt : k < m + 1
      · cases hε : ε ⟨k, hlt⟩
        · exact Or.inl ⟨hk, by simp [hlt, hε]⟩
        · exact Or.inr ⟨hk, by simp [hlt, hε]⟩
      · exact Or.inl ⟨hk, by simp [hlt]⟩
  have hB_card : B_nat.card = (Finset.univ.filter (fun k : Fin (m + 1) => ε k = true)).card := by
    refine Finset.card_bij (fun k hk => ⟨k, by
      have h2 := (Finset.mem_filter.mp hk).2
      by_contra hge
      simp only [hge, ↓reduceDIte] at h2
      exact Bool.false_ne_true h2⟩) ?_ ?_ ?_
    · intro k hk
      have h2 := (Finset.mem_filter.mp hk).2
      have hlt : k < m + 1 := by
        by_contra hge; simp only [hge, ↓reduceDIte] at h2; exact Bool.false_ne_true h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      simpa [hlt] using h2
    · intro a _ b _ h; exact congrArg Fin.val h
    · intro j hj
      have hεj : ε j = true := (Finset.mem_filter.mp hj).2
      refine ⟨j.val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩, Fin.ext rfl⟩
      simp [j.isLt, hεj]
  have hAnat_card : A_nat.card = N := by
    have hsum_card : A_nat.card + B_nat.card = n + 1 := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_range]
    omega
  have hA_card : A.card = N := by
    rw [Finset.card_image_of_injective _ Int.ofNat_injective, hAnat_card]
  have hAnat_ne : A_nat.Nonempty := Finset.card_pos.mp (by omega)
  have hAnat_sub : ∀ a ∈ A_nat, a ≤ n := fun a ha => by
    have := Finset.mem_range.mp (Finset.mem_filter.mp ha).1; omega
  have hAnat_sum : ∀ x : ℝ, ∑ a ∈ A_nat, Real.cos ((a : ℝ) * x) = dirichletCos n x - epsCos m ε x := by
    intro x
    have hB_sum : ∑ k ∈ B_nat, Real.cos ((k : ℝ) * x) = epsCos m ε x := by
      unfold epsCos
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun k hk => ⟨k, by
        have h2 := (Finset.mem_filter.mp hk).2
        by_contra hge; simp only [hge, ↓reduceDIte] at h2; exact Bool.false_ne_true h2⟩)
        ?_ ?_ ?_ ?_
      · intro k hk
        have h2 := (Finset.mem_filter.mp hk).2
        have hlt : k < m + 1 := by
          by_contra hge; simp only [hge, ↓reduceDIte] at h2; exact Bool.false_ne_true h2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [hlt] using h2⟩
      · intro a _ b _ h; exact congrArg Fin.val h
      · intro j hj
        have hεj : ε j = true := (Finset.mem_filter.mp hj).2
        exact ⟨j.val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by
          simp [j.isLt, hεj]⟩, Fin.ext rfl⟩
      · intro k _; rfl
    have hsplit : dirichletCos n x = (∑ k ∈ A_nat, Real.cos ((k : ℝ) * x)) + epsCos m ε x := by
      unfold dirichletCos
      rw [← hunion, Finset.sum_union hdisj, hB_sum]
    linarith
  have hA_sum : ∀ x : ℝ, ∑ a ∈ A, Real.cos ((a : ℝ) * x) = dirichletCos n x - epsCos m ε x := by
    intro x
    rw [Finset.sum_image (fun u _ v _ h => Int.ofNat_injective h)]
    simp only [Int.ofNat_eq_natCast, Int.cast_natCast]
    exact hAnat_sum x
  exact ⟨A_nat, A, hA_card, hAnat_ne, hAnat_sub, hAnat_sum, hA_sum⟩

private lemma zeros_on_Ico_from_Icc_pi {A : Finset ℤ} {B M : ℝ}
    (hBM : 2 * B ≤ M)
    (hpi : ∀ S : Finset ℝ, (↑S : Set ℝ) ⊆ Icc (0 : ℝ) π →
      (∀ x ∈ S, ∑ a ∈ A, Real.cos ((a : ℝ) * x) = 0) → (S.card : ℝ) ≤ B) :
    ({θ : ℝ | θ ∈ Ico 0 1 ∧ ∑ a ∈ A, Real.cos (2 * π * (a : ℝ) * θ) = 0} : Set ℝ).ncard ≤
      (⌊M⌋₊ : ℕ∞) := by
  have htot_fin : ∀ F : Finset ℝ,
      (↑F : Set ℝ) ⊆ {θ : ℝ | θ ∈ Ico 0 1 ∧ ∑ a ∈ A, Real.cos (2 * π * (a : ℝ) * θ) = 0} →
      F.card ≤ ⌊M⌋₊ := by
    intro F hF
    let F1 : Finset ℝ := F.filter (fun θ => θ ≤ 1 / 2)
    let F2 : Finset ℝ := F.filter (fun θ => 1 / 2 < θ)
    have hF_split : F.card ≤ F1.card + F2.card := by
      have hsub : F ⊆ F1 ∪ F2 := by
        intro θ hθ
        rcases le_or_gt θ (1 / 2) with h | h
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hθ, h⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hθ, h⟩)
      exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
    let S1 : Finset ℝ := F1.image (fun θ => 2 * π * θ)
    let S2 : Finset ℝ := F2.image (fun θ => 2 * π * (1 - θ))
    have hF1_eq : F1.card = S1.card :=
      (Finset.card_image_of_injective F1 (fun x y h =>
        mul_left_cancel₀ (by positivity : (2 : ℝ) * π ≠ 0) h)).symm
    have hF2_eq : F2.card = S2.card :=
      (Finset.card_image_of_injective F2 (fun x y h => by
        have := mul_left_cancel₀ (by positivity : (2 : ℝ) * π ≠ 0) h; linarith)).symm
    have hS1_bound : (S1.card : ℝ) ≤ B := by
      apply hpi S1
      · intro x hx
        rcases Finset.mem_image.mp hx with ⟨θ, hθ, rfl⟩
        have hθF := hF (Finset.mem_filter.mp hθ).1
        have hθle := (Finset.mem_filter.mp hθ).2
        exact ⟨by nlinarith [hθF.1.1, Real.pi_pos], by nlinarith [hθle, Real.pi_pos]⟩
      · intro x hx
        rcases Finset.mem_image.mp hx with ⟨θ, hθ, rfl⟩
        have hθF := hF (Finset.mem_filter.mp hθ).1
        convert hθF.2 using 1
        apply Finset.sum_congr rfl; intro a _; congr 1; ring
    have hS2_bound : (S2.card : ℝ) ≤ B := by
      apply hpi S2
      · intro x hx
        rcases Finset.mem_image.mp hx with ⟨θ, hθ, rfl⟩
        have hθF := hF (Finset.mem_filter.mp hθ).1
        have hθgt := (Finset.mem_filter.mp hθ).2
        exact ⟨by nlinarith [hθF.1.2, Real.pi_pos], by nlinarith [hθgt, Real.pi_pos]⟩
      · intro x hx
        rcases Finset.mem_image.mp hx with ⟨θ, hθ, rfl⟩
        have hθF := hF (Finset.mem_filter.mp hθ).1
        have hper : ∑ a ∈ A, Real.cos ((a : ℝ) * (2 * π * (1 - θ))) =
            ∑ a ∈ A, Real.cos (2 * π * (a : ℝ) * θ) := by
          apply Finset.sum_congr rfl
          intro a _
          have harg : (a : ℝ) * (2 * π * (1 - θ)) = -(2 * π * (a : ℝ) * θ) + (a : ℤ) * (2 * π) := by
            ring
          rw [harg, Real.cos_add_int_mul_two_pi, Real.cos_neg]
        rw [hper]
        exact hθF.2
    have hF_real : (F.card : ℝ) ≤ M := by
      have hF_le : (F.card : ℝ) ≤ (S1.card : ℝ) + (S2.card : ℝ) := by
        rw [← hF1_eq, ← hF2_eq]; exact_mod_cast hF_split
      linarith
    exact Nat.le_floor (by exact_mod_cast hF_real)
  have hnc := (ncard_le_of_forall_finset_card_le htot_fin).2
  exact_mod_cast hnc

private lemma large_N_upper_bound {L C : ℝ} {N : ℕ}
    (hL2 : 2 ≤ L)
    (hshort : ∀ (n m : ℕ) (ε : Fin (m + 1) → Bool), 1 ≤ n → m ≤ n →
      (2 : ℝ) * ((m : ℝ) + 1) ^ 6 < ((1 / 640 : ℝ) / (16 * π)) * (n : ℝ) ^ 5 →
      ∀ x0 : ℝ, L / (n : ℝ) ≤ x0 → x0 + (1 / 640 : ℝ) / (n : ℝ) ≤ π →
      ∀ S : Finset ℝ, (↑S : Set ℝ) ⊆ Icc x0 (x0 + (1 / 640 : ℝ) / (n : ℝ)) →
      (∀ x ∈ S, dirichletCos n x - epsCos m ε x = 0) → S.card ≤ 6)
    (hC_ge : 2 * ((⌊3 * L / Real.log 2⌋₊ : ℝ) + 1) + 2 * (4 + 24 + 26 + 2000000) + 10 ≤ C)
    (hN16 : 16 ≤ N)
    (hX16 : 16 ≤ ((N : ℝ) * Real.log (N : ℝ)) ^ (2 / 3 : ℝ))
    (hX_le_Nm1 : ((N : ℝ) * Real.log (N : ℝ)) ^ (2 / 3 : ℝ) ≤ ((N - 1 : ℕ) : ℝ))
    (hgap_X : (2 : ℝ) * (((N : ℝ) * Real.log (N : ℝ)) ^ (2 / 3 : ℝ) + 1) ^ 6 <
      ((1 / 640 : ℝ) / (16 * π)) * ((N - 1 : ℕ) : ℝ) ^ 5)
    (hLpi_Nm1 : L / ((N - 1 : ℕ) : ℝ) + (1 / 640 : ℝ) / ((N - 1 : ℕ) : ℝ) ≤ π) :
    ∃ A : Finset ℤ, A.card = N ∧
      ({θ : ℝ | θ ∈ Ico 0 1 ∧ ∑ a ∈ A, Real.cos (2 * π * (a : ℝ) * θ) = 0} : Set ℝ).ncard ≤
      (⌊C * ((N : ℝ) * Real.log (N : ℝ)) ^ (2 / 3 : ℝ)⌋₊ : ℕ∞) := by
  have hL_pos : 0 < L := by linarith
  let C_near : ℝ := (⌊3 * L / Real.log 2⌋₊ : ℝ) + 1
  let C_large : ℝ := 2 * C_near + 2 * (4 + 24 + 26 + 2000000) + 10
  let X : ℝ := ((N : ℝ) * Real.log (N : ℝ)) ^ (2 / 3 : ℝ)
  let m : ℕ := ⌊X⌋₊
  have hm_le_X : (m : ℝ) ≤ X := Nat.floor_le (by linarith)
  have hX_lt_m1 : X < (m : ℝ) + 1 := Nat.lt_floor_add_one X
  have hm_ge8 : 8 ≤ m := by
    have : 16 ≤ m := Nat.le_floor hX16
    omega
  have hm_ge_halfX : X / 2 ≤ (m : ℝ) := by linarith
  have hm_le_Nm1 : m ≤ N - 1 := by
    have : (m : ℝ) ≤ ((N - 1 : ℕ) : ℝ) := le_trans hm_le_X hX_le_Nm1
    exact_mod_cast this
  obtain ⟨ε, hε_vol⟩ := exists_good_eps_measure hm_ge8
  let t : ℕ := (Finset.univ.filter (fun k : Fin (m + 1) => ε k = true)).card
  have ht_le : t ≤ m + 1 := by
    calc t ≤ (Finset.univ : Finset (Fin (m + 1))).card := Finset.card_filter_le _ _
      _ = m + 1 := by simp
  let n : ℕ := N + t - 1
  have hn_ge_Nm1 : N - 1 ≤ n := by omega
  have hn_ge1 : 1 ≤ n := by omega
  have hmn : m ≤ n := by omega
  have hn_le_2N : (n : ℝ) ≤ 2 * (N : ℝ) := by
    have : n ≤ 2 * N := by omega
    exact_mod_cast this
  obtain ⟨A_nat, A, hA_card, hAnat_ne, hAnat_sub, hAnat_sum, hA_sum⟩ :=
    build_perturbed_set (N := N) (m := m) (n := n) ε hmn (by omega) (by dsimp only [n, t]; omega)
  refine ⟨A, hA_card, ?_⟩
  apply zeros_on_Ico_from_Icc_pi (B := (C_large / 2) * X) (M := C * X)
  · have hX_nonneg : 0 ≤ X := by linarith
    have h2B : 2 * ((C_large / 2) * X) = C_large * X := by ring
    rw [h2B]
    exact mul_le_mul_of_nonneg_right hC_ge hX_nonneg
  · intro S hS_sub hS_zero_A
    have hS_zero : ∀ x ∈ S, dirichletCos n x - epsCos m ε x = 0 := fun x hx => by
      rw [← hA_sum x]; exact hS_zero_A x hx
    let S_near : Finset ℝ := S.filter (fun x => x ≤ L / (n : ℝ))
    let S_far : Finset ℝ := S.filter (fun x => L / (n : ℝ) ≤ x)
    have hS_union : S ⊆ S_near ∪ S_far := by
      intro x hx
      rcases le_total x (L / (n : ℝ)) with h | h
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx, h⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, h⟩)
    have hnear_card : (S_near.card : ℝ) ≤ C_near := by
      have hS_near_zero : ∀ x ∈ S_near, ∑ a ∈ A_nat, Real.cos ((a : ℝ) * x) = 0 := fun x hx => by
        rw [hAnat_sum x]; exact hS_zero x (Finset.mem_filter.mp hx).1
      have h2pow := near_zero_roots_bound hAnat_ne hAnat_sub hn_ge1 hL_pos S_near
        (fun x hx => ⟨(hS_sub (Finset.mem_filter.mp hx).1).1, (Finset.mem_filter.mp hx).2⟩)
        hS_near_zero
      have hlog_le : (S_near.card : ℝ) * Real.log 2 ≤ 3 * L := by
        have := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ S_near.card) h2pow
        rwa [Real.log_pow, Real.log_exp] at this
      have hdiv : (S_near.card : ℝ) ≤ 3 * L / Real.log 2 :=
        (le_div_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))).mpr hlog_le
      have hfloor : 3 * L / Real.log 2 < C_near := by
        dsimp only [C_near]; exact Nat.lt_floor_add_one _
      linarith
    have hgap_n : (2 : ℝ) * ((m : ℝ) + 1) ^ 6 < ((1 / 640 : ℝ) / (16 * π)) * (n : ℝ) ^ 5 := by
      have h1 : (2 : ℝ) * ((m : ℝ) + 1) ^ 6 ≤ (2 : ℝ) * (X + 1) ^ 6 := by gcongr
      have hn_real : ((N - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge_Nm1
      have h2 : ((1 / 640 : ℝ) / (16 * π)) * ((N - 1 : ℕ) : ℝ) ^ 5 ≤
          ((1 / 640 : ℝ) / (16 * π)) * (n : ℝ) ^ 5 := by
        gcongr
      linarith
    have hLpi_n : L / (n : ℝ) + (1 / 640 : ℝ) / (n : ℝ) ≤ π := by
      have hn_ge_real : ((N - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge_Nm1
      have hNm1_pos : (0 : ℝ) < ((N - 1 : ℕ) : ℝ) := by
        have : 1 ≤ N - 1 := by omega
        positivity
      calc L / (n : ℝ) + (1 / 640 : ℝ) / (n : ℝ)
          ≤ L / ((N - 1 : ℕ) : ℝ) + (1 / 640 : ℝ) / ((N - 1 : ℕ) : ℝ) := by gcongr
        _ ≤ π := hLpi_Nm1
    have hfar_card := zeros_on_far_interval_bound hL2 hshort ε hn_ge1 hmn hgap_n hLpi_n S_far
      (fun x hx => ⟨(Finset.mem_filter.mp hx).2, (hS_sub (Finset.mem_filter.mp hx).1).2⟩)
      (fun x hx => hS_zero x (Finset.mem_filter.mp hx).1)
    have hlogm_le : Real.log (m : ℝ) ≤ Real.log (N : ℝ) := by
      apply Real.log_le_log (by positivity)
      exact_mod_cast le_trans hm_le_Nm1 (Nat.sub_le N 1)
    have hsqrtm_ge : X ^ (1 / 2 : ℝ) / 2 ≤ Real.sqrt (m : ℝ) := by
      have h1 : Real.sqrt (X / 2) ≤ Real.sqrt (m : ℝ) := Real.sqrt_le_sqrt hm_ge_halfX
      have h2 : X ^ (1 / 2 : ℝ) / 2 ≤ Real.sqrt (X / 2) := by
        rw [Real.sqrt_eq_rpow, Real.div_rpow (by linarith) (by norm_num)]
        have h2r : (2 : ℝ) ^ (1 / 2 : ℝ) ≤ 2 := by
          rw [← Real.sqrt_eq_rpow, Real.sqrt_le_left (by norm_num)]; norm_num
        exact div_le_div_of_nonneg_left (Real.rpow_nonneg (by linarith) _) (by positivity) h2r
      linarith
    have hvol_term : 640 * (n : ℝ) * (volume (dangerSet m ε)).toReal ≤ 281600 * X := by
      have h1 : (volume (dangerSet m ε)).toReal ≤ 110 * Real.log (N : ℝ) / (X ^ (1 / 2 : ℝ) / 2) := by
        calc (volume (dangerSet m ε)).toReal
            ≤ 110 * Real.log (m : ℝ) / Real.sqrt (m : ℝ) := hε_vol
          _ ≤ 110 * Real.log (N : ℝ) / (X ^ (1 / 2 : ℝ) / 2) := by
              apply div_le_div₀ (by positivity)
                (mul_le_mul_of_nonneg_left hlogm_le (by norm_num))
                (by positivity) hsqrtm_ge
      have hNlog_eq : (N : ℝ) * Real.log (N : ℝ) / X ^ (1 / 2 : ℝ) = X := by
        have hNL_pos : 0 < (N : ℝ) * Real.log (N : ℝ) := by
          have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
          have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
          positivity
        have hX12 : X ^ (1 / 2 : ℝ) = ((N : ℝ) * Real.log (N : ℝ)) ^ (1 / 3 : ℝ) := by
          dsimp only [X]; rw [← Real.rpow_mul hNL_pos.le]; norm_num
        rw [hX12, div_eq_iff (Real.rpow_pos_of_pos hNL_pos _).ne']
        dsimp only [X]
        rw [← Real.rpow_add hNL_pos]
        norm_num
      calc 640 * (n : ℝ) * (volume (dangerSet m ε)).toReal
          ≤ 640 * (2 * (N : ℝ)) * (110 * Real.log (N : ℝ) / (X ^ (1 / 2 : ℝ) / 2)) := by
            gcongr
        _ = 281600 * ((N : ℝ) * Real.log (N : ℝ) / X ^ (1 / 2 : ℝ)) := by ring
        _ = 281600 * X := by rw [hNlog_eq]
    have hS_card_le : (S.card : ℝ) ≤ (S_near.card : ℝ) + (S_far.card : ℝ) := by
      have : S.card ≤ S_near.card + S_far.card :=
        le_trans (Finset.card_le_card hS_union) (Finset.card_union_le _ _)
      exact_mod_cast this
    have h1_le_X : 1 ≤ X := by linarith
    have hCnear_nonneg : 0 ≤ C_near := by positivity
    dsimp only [C_large]
    nlinarith [hS_card_le, hnear_card, hfar_card, hvol_term, hm_le_X, h1_le_X, hCnear_nonneg]

theorem green_82_upper_bound :
    ∃ C > 0, ∀ n ≥ 1, ∃ A : Finset ℤ, A.card = n ∧
      ({θ : ℝ | θ ∈ Ico 0 1 ∧ ∑ a ∈ A, cos (2 * π * a * θ) = 0} : Set ℝ).ncard ≤
      (⌊C * (n * Real.log n) ^ (2 / 3 : ℝ)⌋₊ : ℕ∞) := by
  obtain ⟨L, hL2, hshort⟩ := exists_short_interval_zeros_le_six
  obtain ⟨N0, hN0⟩ := exists_threshold_N0 L
  let C_near : ℝ := (⌊3 * L / Real.log 2⌋₊ : ℝ) + 1
  let C_large : ℝ := 2 * C_near + 2 * (4 + 24 + 26 + 2000000) + 10
  let C : ℝ := max C_large (2 * (N0 : ℝ) + 2)
  have hC_pos : 0 < C := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  refine ⟨C, hC_pos, fun N hN1 => ?_⟩
  by_cases hN_eq1 : N = 1
  · subst hN_eq1
    refine ⟨{0}, by simp, ?_⟩
    have hempty : ({θ : ℝ | θ ∈ Ico 0 1 ∧ ∑ a ∈ ({0} : Finset ℤ), Real.cos (2 * π * a * θ) = 0} :
        Set ℝ) = ∅ := by
      ext θ; simp
    rw [hempty, Set.ncard_empty]
    simp
  · by_cases hN_small : N < N0
    · have hN2 : 2 ≤ N := by omega
      let A : Finset ℤ := (Finset.range N).image Int.ofNat
      refine ⟨A, ?_, ?_⟩
      · rw [Finset.card_image_of_injective _ Int.ofNat_injective, Finset.card_range]
      · have hsum_eq : ∀ θ : ℝ, ∑ a ∈ A, Real.cos (2 * π * (a : ℝ) * θ) =
            ∑ k ∈ Finset.range N, Real.cos (2 * π * (k : ℝ) * θ) := by
          intro θ
          rw [Finset.sum_image (fun x _ y _ h => Int.ofNat_injective h)]
          simp
        simp_rw [hsum_eq]
        have hnc := dirichlet_zeros_on_Ico_card_le hN2
        have h2log2 : (1 : ℝ) ≤ (N : ℝ) * Real.log (N : ℝ) := by
          have h2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
          have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
            have := Real.log_two_gt_d9; linarith
          have hlogN : Real.log 2 ≤ Real.log (N : ℝ) := Real.log_le_log two_pos h2
          nlinarith
        have hrpow_ge1 : (1 : ℝ) ≤ ((N : ℝ) * Real.log (N : ℝ)) ^ (2 / 3 : ℝ) :=
          Real.one_le_rpow h2log2 (by norm_num)
        have hC_ge : 2 * (N : ℝ) ≤ C * ((N : ℝ) * Real.log (N : ℝ)) ^ (2 / 3 : ℝ) := by
          have h1 : 2 * (N : ℝ) ≤ C := by
            have : (N : ℝ) ≤ (N0 : ℝ) := by exact_mod_cast hN_small.le
            have := le_max_right C_large (2 * (N0 : ℝ) + 2)
            dsimp only [C]; linarith
          nlinarith
        have hfloor : 2 * N ≤ ⌊C * ((N : ℝ) * Real.log (N : ℝ)) ^ (2 / 3 : ℝ)⌋₊ :=
          Nat.le_floor (by exact_mod_cast hC_ge)
        exact_mod_cast le_trans hnc hfloor
    · push Not at hN_small
      obtain ⟨hN16, hX16, hX_le_Nm1, hgap_X, hLpi_Nm1⟩ := hN0 N hN_small
      exact large_N_upper_bound hL2 hshort (le_max_left _ _) hN16 hX16 hX_le_Nm1 hgap_X hLpi_Nm1

end Green82
