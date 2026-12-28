module

public import Mathlib
public import GreenSuite.Common

@[expose] public section

open Filter Real
open scoped Pointwise BigOperators

namespace Green51

/--
The largest length of an arithmetic progression guaranteed to be contained in $A+A$
for $A \subseteq \{1, \dots, N\}$ with density $\alpha$.
-/
noncomputable def guaranteedMaxAPLength (N : ℕ) (α : ℝ) : ℕ :=
  sInf { sSup {l : ℕ | ∃ s ⊆ (A + A : Set ℕ), s.IsAPOfLength (l : ℕ∞)}
       | (A : Finset ℕ) (_hA : A ⊆ Finset.Icc 1 N) (_h : α * (N : ℝ) ≤ A.card) }

section Ruzsa1991

/-! ### Section 1: Additive characters on `ZMod m` and geometric sum bounds -/

private noncomputable def eMod (m : ℕ) (u : ZMod m) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (u.val : ℂ) / (m : ℂ))

private lemma eMod_zero (m : ℕ) : eMod m 0 = 1 := by
  simp [eMod]

private lemma eMod_norm (m : ℕ) (u : ZMod m) : ‖eMod m u‖ = 1 := by
  unfold eMod
  have h : (2 * Real.pi * Complex.I * (u.val : ℂ) / (m : ℂ)) =
      (((2 * Real.pi * (u.val : ℝ) / (m : ℝ)) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

private lemma eMod_add {m : ℕ} [NeZero m] (u v : ZMod m) :
    eMod m (u + v) = eMod m u * eMod m v := by
  unfold eMod
  rw [← Complex.exp_add]
  have hdiv : ((u + v).val : ℤ) ≡ (u.val : ℤ) + (v.val : ℤ) [ZMOD (m : ℤ)] := by
    rw [ZMod.val_add]
    push_cast
    exact Int.mod_modEq ((u.val : ℤ) + (v.val : ℤ)) (m : ℤ)
  obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.mp hdiv.symm
  have hval : ((u + v).val : ℂ) = (u.val : ℂ) + (v.val : ℂ) + (m : ℂ) * (q : ℂ) := by
    have : ((u + v).val : ℤ) = (u.val : ℤ) + (v.val : ℤ) + (m : ℤ) * q := by linarith
    exact_mod_cast this
  have hm : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  have hexp : 2 * Real.pi * Complex.I * ((u + v).val : ℂ) / (m : ℂ) =
      (2 * Real.pi * Complex.I * (u.val : ℂ) / (m : ℂ) +
       2 * Real.pi * Complex.I * (v.val : ℂ) / (m : ℂ)) +
      (q : ℂ) * (2 * Real.pi * Complex.I) := by
    rw [hval]
    field_simp [hm]
  rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma eMod_neg {m : ℕ} [NeZero m] (u : ZMod m) :
    eMod m (-u) = starRingEnd ℂ (eMod m u) := by
  have h1 : eMod m (-u) * eMod m u = 1 := by
    rw [← eMod_add, neg_add_cancel, eMod_zero]
  have h2 : starRingEnd ℂ (eMod m u) * eMod m u = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, eMod_norm]
    norm_num
  have hne : eMod m u ≠ 0 := by
    intro h
    have := eMod_norm m u
    rw [h, norm_zero] at this
    norm_num at this
  exact mul_right_cancel₀ hne (h1.trans h2.symm)

private lemma eMod_nsmul {m : ℕ} [NeZero m] (t : ℕ) (u : ZMod m) :
    eMod m ((t : ZMod m) * u) = (eMod m u) ^ t := by
  induction t with
  | zero => simp [eMod_zero]
  | succ t ih =>
    rw [Nat.cast_succ, add_mul, one_mul, eMod_add, ih, pow_succ]

private lemma eMod_re (m : ℕ) (u : ZMod m) :
    (eMod m u).re = Real.cos (2 * Real.pi * (u.val : ℝ) / (m : ℝ)) := by
  unfold eMod
  have h : (2 * Real.pi * Complex.I * (u.val : ℂ) / (m : ℂ)) =
      (((2 * Real.pi * (u.val : ℝ) / (m : ℝ)) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.exp_ofReal_mul_I_re]

private lemma eMod_eq_one_iff {m : ℕ} [NeZero m] (u : ZMod m) :
    eMod m u = 1 ↔ u = 0 := by
  constructor
  · intro h
    unfold eMod at h
    rw [Complex.exp_eq_one_iff] at h
    obtain ⟨n, hn⟩ := h
    have hm : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
    have hpi : (2 * Real.pi : ℂ) * Complex.I ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hval : (u.val : ℂ) / (m : ℂ) = (n : ℂ) := by
      have h1 : (2 * Real.pi * Complex.I) * ((u.val : ℂ) / (m : ℂ)) =
          (2 * Real.pi * Complex.I) * (n : ℂ) := by
        calc (2 * Real.pi * Complex.I) * ((u.val : ℂ) / (m : ℂ))
            = 2 * Real.pi * Complex.I * (u.val : ℂ) / (m : ℂ) := by ring
          _ = (n : ℂ) * (2 * Real.pi * Complex.I) := hn
          _ = (2 * Real.pi * Complex.I) * (n : ℂ) := by ring
      exact mul_left_cancel₀ hpi h1
    have hvalC : (u.val : ℂ) = (n : ℂ) * (m : ℂ) := by
      exact (div_eq_iff (Nat.cast_ne_zero.mpr (NeZero.ne m))).mp hval
    have hvalR : (u.val : ℝ) = (n : ℝ) * (m : ℝ) := by
      exact_mod_cast hvalC
    have hlt : u.val < m := ZMod.val_lt u
    have hn0 : n = 0 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt0 | hgt0
      · have : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt0
        have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (NeZero.pos m)
        nlinarith [Nat.cast_nonneg (α := ℝ) u.val]
      · have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hgt0
        have hltR : (u.val : ℝ) < (m : ℝ) := by exact_mod_cast hlt
        nlinarith
    subst hn0
    have hu0 : u.val = 0 := by
      have : (u.val : ℝ) = 0 := by simpa using hvalR
      exact_mod_cast this
    exact (ZMod.val_eq_zero u).mp hu0
  · rintro rfl; exact eMod_zero m

private lemma sum_eMod_zmod {m : ℕ} [NeZero m] (u : ZMod m) :
    ∑ x : ZMod m, eMod m (u * x) = if u = 0 then (m : ℂ) else 0 := by
  by_cases hu : u = 0
  · subst hu
    simp [eMod_zero, ZMod.card]
  · simp only [hu, ↓reduceIte]
    have hne : eMod m u ≠ 1 := mt (eMod_eq_one_iff u).mp hu
    have hshift : eMod m u * ∑ x : ZMod m, eMod m (u * x) =
        ∑ x : ZMod m, eMod m (u * x) := by
      rw [Finset.mul_sum]
      conv_lhs =>
        arg 2; ext x
        rw [← eMod_add, show u + u * x = u * (x + 1) by ring]
      exact Fintype.sum_equiv (Equiv.addRight (1 : ZMod m)) _ _ (fun _ => rfl)
    have hsub : (eMod m u - 1) * ∑ x : ZMod m, eMod m (u * x) = 0 := by
      linear_combination hshift
    exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hne)

private lemma norm_one_sub_eMod_ge {m : ℕ} [NeZero m] (u : ZMod m) (L : ℕ)
    (hL1 : L < u.val) (hL2 : u.val + L < m) :
    4 * (L : ℝ) / (m : ℝ) ≤ ‖1 - eMod m u‖ := by
  have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (NeZero.pos m)
  set θ : ℝ := 2 * Real.pi * (u.val : ℝ) / (m : ℝ)
  have hnorm : ‖1 - eMod m u‖ = 2 * |Real.sin (θ / 2)| := by
    have he : eMod m u = Complex.exp ((θ : ℂ) * Complex.I) := by
      unfold eMod θ; congr 1; push_cast; ring
    rw [he]
    have hsq : ‖(1 : ℂ) - Complex.exp ((θ : ℂ) * Complex.I)‖ ^ 2 =
        (2 * |Real.sin (θ / 2)|) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.one_re, Complex.exp_ofReal_mul_I_re,
        Complex.sub_im, Complex.one_im, Complex.exp_ofReal_mul_I_im, zero_sub]
      rw [mul_pow, sq_abs]
      have hcos : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
        have := Real.cos_two_mul' (θ / 2)
        have h2 : 2 * (θ / 2) = θ := by ring
        rw [h2] at this
        nlinarith [Real.sin_sq_add_cos_sq (θ / 2)]
      have hsin : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
        have := Real.sin_two_mul (θ / 2)
        have h2 : 2 * (θ / 2) = θ := by ring
        rw [h2] at this
        exact this
      calc (1 - Real.cos θ) * (1 - Real.cos θ) + -Real.sin θ * -Real.sin θ
          = 4 * Real.sin (θ / 2) ^ 2 * (Real.sin (θ / 2) ^ 2 + Real.cos (θ / 2) ^ 2) := by
              rw [hcos, hsin]; ring
        _ = 2 ^ 2 * Real.sin (θ / 2) ^ 2 := by
              rw [Real.sin_sq_add_cos_sq]; ring
    have h1 : 0 ≤ ‖(1 : ℂ) - Complex.exp ((θ : ℂ) * Complex.I)‖ := norm_nonneg _
    have h2 : 0 ≤ 2 * |Real.sin (θ / 2)| := by positivity
    nlinarith
  rw [hnorm]
  have hθ2_pos : 0 ≤ θ / 2 := by unfold θ; positivity
  have hθ2_le_pi : θ / 2 ≤ Real.pi := by
    unfold θ
    have hlt : (u.val : ℝ) ≤ (m : ℝ) := by exact_mod_cast le_of_lt (ZMod.val_lt u)
    have hpi : 0 < Real.pi := Real.pi_pos
    rw [div_div, div_le_iff₀ (by positivity)]
    nlinarith
  have hsin_nonneg : 0 ≤ Real.sin (θ / 2) := Real.sin_nonneg_of_nonneg_of_le_pi hθ2_pos hθ2_le_pi
  rw [abs_of_nonneg hsin_nonneg]
  have h1 : (L : ℝ) / (m : ℝ) * Real.pi ≤ θ / 2 := by
    unfold θ
    have hL1R : (L : ℝ) ≤ (u.val : ℝ) := by exact_mod_cast le_of_lt hL1
    have hpi : 0 < Real.pi := Real.pi_pos
    have heq : 2 * Real.pi * (u.val : ℝ) / (m : ℝ) / 2 = (u.val : ℝ) / (m : ℝ) * Real.pi := by
      ring
    rw [heq]
    gcongr
  have h2 : (L : ℝ) / (m : ℝ) * Real.pi ≤ Real.pi - θ / 2 := by
    unfold θ
    have hL2R : (u.val : ℝ) + (L : ℝ) ≤ (m : ℝ) := by exact_mod_cast le_of_lt hL2
    have hpi : 0 < Real.pi := Real.pi_pos
    have hsub : Real.pi - 2 * Real.pi * (u.val : ℝ) / (m : ℝ) / 2 =
        ((m : ℝ) - (u.val : ℝ)) / (m : ℝ) * Real.pi := by
      field_simp [ne_of_gt hmpos]
    rw [hsub]
    have : (L : ℝ) ≤ (m : ℝ) - (u.val : ℝ) := by linarith
    gcongr
  by_cases hmid : θ / 2 ≤ Real.pi / 2
  · have hsin := Real.mul_le_sin hθ2_pos hmid
    have h3 : 2 * (L : ℝ) / (m : ℝ) ≤ 2 / Real.pi * (θ / 2) := by
      have hpi : 0 < Real.pi := Real.pi_pos
      calc 2 * (L : ℝ) / (m : ℝ)
          = 2 / Real.pi * ((L : ℝ) / (m : ℝ) * Real.pi) := by
            field_simp [ne_of_gt hpi, ne_of_gt hmpos]
        _ ≤ 2 / Real.pi * (θ / 2) := by gcongr
    have h4 : 4 * (L : ℝ) / (m : ℝ) = 2 * (2 * (L : ℝ) / (m : ℝ)) := by ring
    linarith
  · push Not at hmid
    have hsin_eq : Real.sin (θ / 2) = Real.sin (Real.pi - θ / 2) := (Real.sin_pi_sub _).symm
    rw [hsin_eq]
    have hsin := Real.mul_le_sin (x := Real.pi - θ / 2) (by linarith) (by linarith)
    have h3 : 2 * (L : ℝ) / (m : ℝ) ≤ 2 / Real.pi * (Real.pi - θ / 2) := by
      have hpi : 0 < Real.pi := Real.pi_pos
      calc 2 * (L : ℝ) / (m : ℝ)
          = 2 / Real.pi * ((L : ℝ) / (m : ℝ) * Real.pi) := by
            field_simp [ne_of_gt hpi, ne_of_gt hmpos]
        _ ≤ 2 / Real.pi * (Real.pi - θ / 2) := by gcongr
    have h4 : 4 * (L : ℝ) / (m : ℝ) = 2 * (2 * (L : ℝ) / (m : ℝ)) := by ring
    linarith

private lemma norm_geom_sum_eMod_le {m : ℕ} [NeZero m] (u : ZMod m) (T L : ℕ)
    (hL : 0 < L) (hL1 : L < u.val) (hL2 : u.val + L < m) :
    ‖∑ t ∈ Finset.range T, eMod m ((t : ZMod m) * u)‖ ≤ (m : ℝ) / (2 * (L : ℝ)) := by
  have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (NeZero.pos m)
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have hden : 4 * (L : ℝ) / (m : ℝ) ≤ ‖1 - eMod m u‖ := norm_one_sub_eMod_ge u L hL1 hL2
  have hden_pos : 0 < ‖1 - eMod m u‖ := lt_of_lt_of_le (by positivity) hden
  have hgeom : (1 - eMod m u) * ∑ t ∈ Finset.range T, eMod m ((t : ZMod m) * u) =
      1 - (eMod m u) ^ T := by
    simp_rw [eMod_nsmul]
    rw [mul_comm]
    exact geom_sum_mul_neg (eMod m u) T
  have hnum : ‖1 - (eMod m u) ^ T‖ ≤ 2 := by
    calc ‖1 - (eMod m u) ^ T‖ ≤ ‖(1 : ℂ)‖ + ‖(eMod m u) ^ T‖ := norm_sub_le _ _
      _ = 1 + ‖eMod m u‖ ^ T := by rw [norm_one, norm_pow]
      _ = 2 := by rw [eMod_norm, one_pow]; norm_num
  have hmul : ‖1 - eMod m u‖ * ‖∑ t ∈ Finset.range T, eMod m ((t : ZMod m) * u)‖ ≤ 2 := by
    rw [← norm_mul, hgeom]; exact hnum
  calc ‖∑ t ∈ Finset.range T, eMod m ((t : ZMod m) * u)‖
      ≤ 2 / ‖1 - eMod m u‖ := (le_div_iff₀' hden_pos).mpr hmul
    _ ≤ 2 / (4 * (L : ℝ) / (m : ℝ)) := by gcongr
    _ = (m : ℝ) / (2 * (L : ℝ)) := by field_simp [ne_of_gt hmpos, ne_of_gt hLpos]; ring

/-! ### Section 2: Linear Algebra & Counting for Good Tuples -/

private def IsSmallRel {p k : ℕ} (K L : ℕ) (b : Fin k → ZMod p) (c : Fin k → ℤ) : Prop :=
  c ≠ 0 ∧ (∀ j, |c j| ≤ (K : ℤ)) ∧
    ∃ y : ℤ, |y| ≤ (L : ℤ) ∧ ∑ j, (c j : ZMod p) * b j = (y : ZMod p)

private def IsKIndep {p k : ℕ} (K₀ : ℕ) (a : Fin k → ZMod p) : Prop :=
  ∀ c : Fin k → ℤ, c ≠ 0 → (∀ j, |c j| ≤ (K₀ : ℤ)) → ∑ j, (c j : ZMod p) * a j ≠ 0

private def IsQuasiSep {p k : ℕ} (K L m : ℕ) (b : Fin k → ZMod p) : Prop :=
  ∃ J : Finset (Fin k), k - m ≤ J.card ∧
    ∀ c : Fin k → ℤ, (∀ j, j ∉ J → c j = 0) → ¬ IsSmallRel K L b c

private lemma card_linear_system_solutions {p k r : ℕ} [Fact p.Prime]
    (C : Fin r → (Fin k → ZMod p)) (hC : LinearIndependent (ZMod p) C)
    (y : Fin r → ZMod p) :
    (Finset.univ.filter fun a : Fin k → ZMod p => ∀ t, ∑ j, C t j * a j = y t).card =
      p ^ (k - r) := by
  classical
  let φ : (Fin k → ZMod p) →ₗ[ZMod p] (Fin r → ZMod p) :=
    { toFun := fun a t => ∑ j, C t j * a j
      map_add' := fun a b => by ext t; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun s a => by
        ext t; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        congr 1; ext j; ring }
  have hsurj : Function.Surjective φ := by
    intro y'
    let S : Submodule (ZMod p) (Fin k → ZMod p) := Submodule.span (ZMod p) (Set.range C)
    obtain ⟨T, hST⟩ := Submodule.exists_isCompl S
    let bS : Module.Basis (Fin r) (ZMod p) S := Module.Basis.span hC
    let fS : S →ₗ[ZMod p] ZMod p := bS.constr (ZMod p) y'
    let f : (Fin k → ZMod p) →ₗ[ZMod p] ZMod p := fS.comp (S.projectionOnto T hST)
    refine ⟨fun j => f (Pi.single j 1), ?_⟩
    ext t
    change ∑ j, C t j * f (Pi.single j 1) = y' t
    have hsum : ∑ j, C t j * f (Pi.single j 1) = f (C t) := by
      have hdecomp : C t = ∑ j, C t j • Pi.single j (1 : ZMod p) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      conv_rhs => rw [hdecomp]
      rw [map_sum]
      congr 1; ext j
      rw [map_smul, smul_eq_mul]
    rw [hsum]
    have hmem : C t ∈ S := Submodule.subset_span (Set.mem_range_self t)
    change fS (S.projectionOnto T hST (⟨C t, hmem⟩ : S)) = y' t
    rw [Submodule.projectionOnto_apply_left hST ⟨C t, hmem⟩]
    have hbSt : (⟨C t, hmem⟩ : S) = bS t := (Module.Basis.span_apply hC t).symm
    rw [hbSt]
    exact bS.constr_basis (ZMod p) y' t
  obtain ⟨a₀, ha₀⟩ := hsurj y
  have hbij : (Finset.univ.filter fun a : Fin k → ZMod p => ∀ t, ∑ j, C t j * a j = y t).card =
      Fintype.card (LinearMap.ker φ) := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr
      { toFun := fun ⟨a, ha⟩ => ⟨a - a₀, by
          rw [LinearMap.mem_ker, map_sub, ha₀]
          have hfa : φ a = y := by
            ext t; exact (Finset.mem_filter.mp ha).2 t
          rw [hfa, sub_self]⟩
        invFun := fun ⟨v, hv⟩ => ⟨v + a₀, by
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, fun t => ?_⟩
          have hfv : φ (v + a₀) = y := by
            rw [map_add, LinearMap.mem_ker.mp hv, zero_add, ha₀]
          exact congr_fun hfv t⟩
        left_inv := fun ⟨a, _⟩ => by ext j; simp
        right_inv := fun ⟨v, _⟩ => by ext j; simp }
  rw [hbij]
  have hrk : Module.finrank (ZMod p) (LinearMap.range φ) +
      Module.finrank (ZMod p) (LinearMap.ker φ) =
      Module.finrank (ZMod p) (Fin k → ZMod p) :=
    LinearMap.finrank_range_add_finrank_ker φ
  have hrange : LinearMap.range φ = ⊤ := LinearMap.range_eq_top.mpr hsurj
  rw [hrange, finrank_top, Module.finrank_pi, Module.finrank_pi, Fintype.card_fin, Fintype.card_fin] at hrk
  have hker_dim : Module.finrank (ZMod p) (LinearMap.ker φ) = k - r := by omega
  rw [Module.card_eq_pow_finrank (K := ZMod p), hker_dim, ZMod.card]

private lemma exists_subset_of_finrank_le {p k m : ℕ} [Fact p.Prime]
    (W : Submodule (ZMod p) (Fin k → ZMod p)) (hW : Module.finrank (ZMod p) W ≤ m) :
    ∃ J : Finset (Fin k), k - m ≤ J.card ∧
      ∀ w ∈ W, (∀ j, j ∉ J → w j = 0) → w = 0 := by
  classical
  -- Dualize: let `e_j : W →ₗ ZMod p` be evaluation at coordinate `j`.
  -- `span {e_j | j ∈ Fin k}` has finrank ≤ finrank W ≤ m.
  -- Pick a basis of `Module.Dual (ZMod p) W` from `{e_j | j ∈ Fin k}` of size ≤ m.
  let eval : Fin k → (W →ₗ[ZMod p] ZMod p) := fun j =>
    { toFun := fun w => w.1 j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hspan : Submodule.span (ZMod p) (Set.range eval) = ⊤ → True := fun _ => trivial
  -- Use `exists_linearIndependent` on `Set.range eval` to get a maximal linearly independent subset `S ⊆ Set.range eval`
  obtain ⟨I, hI_li, hI_span⟩ : ∃ I : Finset (Fin k),
      LinearIndependent (ZMod p) (fun i : I => eval i.1) ∧
      Submodule.span (ZMod p) (Set.range eval) ≤
        Submodule.span (ZMod p) (eval '' (I : Set (Fin k))) := by
    -- Pick a maximal subset I ⊆ univ such that `eval` restricted to I is linearly independent
    let P : Finset (Fin k) → Prop := fun I => LinearIndependent (ZMod p) (fun i : I => eval i.1)
    have hP0 : P ∅ := linearIndependent_empty_type
    obtain ⟨I, hI_mem, hI_max⟩ := Finset.exists_max_image
      (Finset.univ.filter P) Finset.card ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP0⟩⟩
    have hI_li : LinearIndependent (ZMod p) (fun i : I => eval i.1) :=
      (Finset.mem_filter.mp hI_mem).2
    refine ⟨I, hI_li, ?_⟩
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    by_cases hj : j ∈ I
    · exact Submodule.subset_span ⟨j, hj, rfl⟩
    · by_contra hnot
      have hli' : LinearIndependent (ZMod p) (fun i : (insert j I : Finset (Fin k)) => eval i.1) := by
        rw [linearIndependent_iff']
        intro s g hg i hi
        by_cases hji : i.1 = j
        · by_contra hgi
          have hmem : eval j ∈ Submodule.span (ZMod p) (eval '' (I : Set (Fin k))) := by
            have hgi_ne : g i ≠ 0 := hgi
            have hsum_eq : g i • eval j =
                -(∑ x ∈ s.erase i, g x • eval x.1) := by
              have hadd := Finset.add_sum_erase s (fun x => g x • eval x.1) hi
              rw [hji] at hadd
              exact eq_neg_of_add_eq_zero_left (hadd.trans hg)
            have heval_eq : eval j = (g i)⁻¹ • (-(∑ x ∈ s.erase i, g x • eval x.1)) := by
              rw [← hsum_eq, inv_smul_smul₀ hgi_ne]
            rw [heval_eq]
            refine Submodule.smul_mem _ _ (Submodule.neg_mem _ (Submodule.sum_mem _ fun x hx => ?_))
            refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨x.1, ?_, rfl⟩)
            have hxne : x ≠ i := (Finset.mem_erase.mp hx).1
            have hxmem := x.2
            rw [Finset.mem_insert] at hxmem
            rcases hxmem with hxj | hxI
            · exfalso; apply hxne; apply Subtype.ext; rw [hxj, hji]
            · exact hxI
          exact hnot hmem
        · -- First show g ⟨j, _⟩ = 0 if ⟨j, _⟩ ∈ s, then use hI_li
          have hgj0 : ∀ x ∈ s, x.1 = j → g x = 0 := by
            intro x hx hxj
            by_contra hgx
            have hmem : eval j ∈ Submodule.span (ZMod p) (eval '' (I : Set (Fin k))) := by
              have hsum_eq : g x • eval j = -(∑ y ∈ s.erase x, g y • eval y.1) := by
                have hadd := Finset.add_sum_erase s (fun y => g y • eval y.1) hx
                rw [hxj] at hadd
                exact eq_neg_of_add_eq_zero_left (hadd.trans hg)
              have heval_eq : eval j = (g x)⁻¹ • (-(∑ y ∈ s.erase x, g y • eval y.1)) := by
                rw [← hsum_eq, inv_smul_smul₀ hgx]
              rw [heval_eq]
              refine Submodule.smul_mem _ _ (Submodule.neg_mem _ (Submodule.sum_mem _ fun y hy => ?_))
              refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨y.1, ?_, rfl⟩)
              have hyne : y ≠ x := (Finset.mem_erase.mp hy).1
              have hymem := y.2
              rw [Finset.mem_insert] at hymem
              rcases hymem with hyj | hyI
              · exfalso; apply hyne; apply Subtype.ext; rw [hyj, hxj]
              · exact hyI
            exact hnot hmem
          have hiI : i.1 ∈ I := by
            have := i.2; rw [Finset.mem_insert] at this; exact this.resolve_left hji
          let sI : Finset I := (s.filter (fun x => x.1 ≠ j)).attach.map
            ⟨fun x => ⟨x.1.1, by
              have hx1 := (Finset.mem_filter.mp x.2).2
              have hx2 := x.1.2
              rw [Finset.mem_insert] at hx2
              exact hx2.resolve_left hx1⟩,
              fun a b hab => by
                apply Subtype.ext; apply Subtype.ext
                exact congr_arg (Subtype.val : I → Fin k) hab⟩
          let gI : I → ZMod p := fun x => g ⟨x.1, Finset.mem_insert_of_mem x.2⟩
          have hgI : ∑ x ∈ sI, gI x • eval x.1 = 0 := by
            rw [← hg]
            symm
            rw [← Finset.sum_filter_add_sum_filter_not s (fun x => x.1 ≠ j)]
            have hzero : ∑ x ∈ s.filter (fun x => ¬ x.1 ≠ j), g x • eval x.1 = 0 := by
              refine Finset.sum_eq_zero fun x hx => ?_
              have hxs := (Finset.mem_filter.mp hx).1
              have hxj : x.1 = j := by simpa using (Finset.mem_filter.mp hx).2
              rw [hgj0 x hxs hxj, zero_smul]
            rw [hzero, add_zero]
            rw [Finset.sum_map]
            rw [← Finset.sum_attach (s.filter (fun x => x.1 ≠ j))]
            rfl
          have hi_sI : (⟨i.1, hiI⟩ : I) ∈ sI := by
            simp only [sI, Finset.mem_map, Finset.mem_attach, true_and]
            exact ⟨⟨i, Finset.mem_filter.mpr ⟨hi, hji⟩⟩, rfl⟩
          exact linearIndependent_iff'.mp hI_li sI gI hgI ⟨i.1, hiI⟩ hi_sI
      have hcard_le := hI_max (insert j I) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hli'⟩)
      rw [Finset.card_insert_of_notMem hj] at hcard_le
      omega
  have hI_card : I.card ≤ m := by
    have h1 : I.card ≤ Module.finrank (ZMod p) (W →ₗ[ZMod p] ZMod p) := by
      have := hI_li.fintype_card_le_finrank
      simpa using this
    have h2 : Module.finrank (ZMod p) (W →ₗ[ZMod p] ZMod p) = Module.finrank (ZMod p) W := by
      rw [Module.finrank_linearMap, Module.finrank_self, mul_one]
    omega
  refine ⟨Finset.univ \ I, ?_, ?_⟩
  · rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
    omega
  · intro w hw hzero
    ext j
    have heval_mem : eval j ∈ Submodule.span (ZMod p) (eval '' (I : Set (Fin k))) :=
      hI_span (Submodule.subset_span (Set.mem_range_self j))
    -- Every `f ∈ span (eval '' I)` vanishes on `⟨w, hw⟩` because `w i = 0` for all `i ∈ I`.
    have hvanish : ∀ f ∈ Submodule.span (ZMod p) (eval '' (I : Set (Fin k))), f ⟨w, hw⟩ = 0 := by
      intro f hf
      refine Submodule.span_induction (p := fun f _ => f ⟨w, hw⟩ = 0) ?_ ?_ ?_ ?_ hf
      · rintro _ ⟨i, hi, rfl⟩
        exact hzero i (by simpa [Finset.mem_sdiff] using hi)
      · simp
      · intro x y _ _ hx hy; simp [hx, hy]
      · intro c x _ hx; simp [hx]
    exact hvanish (eval j) heval_mem

private lemma not_isQuasiSep_implies_linIndep {p k K L m : ℕ} [Fact p.Prime]
    (b : Fin k → ZMod p) (hK : 2 * K < p) (hnot : ¬ IsQuasiSep K L m b) :
    ∃ C : Fin (m + 1) → (Fin k → ℤ),
      (∀ t j, |C t j| ≤ (K : ℤ)) ∧
      (∀ t, ∃ y : ℤ, |y| ≤ (L : ℤ) ∧ ∑ j, (C t j : ZMod p) * b j = (y : ZMod p)) ∧
      LinearIndependent (ZMod p) (fun t j => (C t j : ZMod p)) := by
  classical
  let R : Set (Fin k → ZMod p) :=
    { v | ∃ c : Fin k → ℤ, IsSmallRel K L b c ∧ v = fun j => (c j : ZMod p) }
  let W : Submodule (ZMod p) (Fin k → ZMod p) := Submodule.span (ZMod p) R
  have hgt : m < Module.finrank (ZMod p) W := by
    by_contra hle
    push Not at hle
    obtain ⟨J, hJcard, hJ⟩ := exists_subset_of_finrank_le W hle
    apply hnot
    refine ⟨J, hJcard, fun c hcJ hrel => ?_⟩
    let v : Fin k → ZMod p := fun j => (c j : ZMod p)
    have hvW : v ∈ W := Submodule.subset_span ⟨c, hrel, rfl⟩
    have hv0 : v = 0 := hJ v hvW (fun j hj => by simp [v, hcJ j hj])
    apply hrel.1
    ext j
    have hcj : (c j : ZMod p) = 0 := congr_fun hv0 j
    have hbd : |c j| ≤ (K : ℤ) := hrel.2.1 j
    have hdvd : (p : ℤ) ∣ c j := (ZMod.intCast_zmod_eq_zero_iff_dvd (c j) p).mp hcj
    obtain ⟨q, hq⟩ := hdvd
    have hq0 : q = 0 := by
      by_contra hqne
      have h1 : 1 ≤ |q| := Int.one_le_abs hqne
      have h2 : (p : ℤ) ≤ |c j| := by
        rw [hq, abs_mul, abs_of_nonneg (Nat.cast_nonneg p)]
        nlinarith
      omega
    simp [hq, hq0]
  -- Extract `m + 1` linearly independent elements of `R`
  obtain ⟨B, hBR, hB_span, hB_li⟩ := exists_linearIndependent (ZMod p) R
  have hW_eq : W = Submodule.span (ZMod p) B := hB_span.symm
  have hB_fin : B.Finite := Set.toFinite B
  have hB_card : m + 1 ≤ hB_fin.toFinset.card := by
    have hrank : Module.finrank (ZMod p) W = hB_fin.toFinset.card := by
      rw [hW_eq]
      have h1 := finrank_span_eq_card hB_li
      rw [Subtype.range_coe] at h1
      simpa [Set.Finite.card_toFinset] using h1
    omega
  obtain ⟨S, hSB, hScard⟩ := Finset.exists_subset_card_eq hB_card
  let e : Fin (m + 1) ≃ S := (Fintype.equivFinOfCardEq (by simp [hScard])).symm
  have hC_ex : ∀ t : Fin (m + 1), ∃ c : Fin k → ℤ,
      IsSmallRel K L b c ∧ (fun j => (c j : ZMod p)) = (e t).1 := by
    intro t
    have hmem : (e t).1 ∈ B := (hB_fin.mem_toFinset).mp (hSB (e t).2)
    obtain ⟨c, hc, hceq⟩ := hBR hmem
    exact ⟨c, hc, hceq.symm⟩
  choose C hC_rel hC_eq using hC_ex
  refine ⟨C, fun t => (hC_rel t).2.1, fun t => (hC_rel t).2.2, ?_⟩
  have hcomp : (fun t j => (C t j : ZMod p)) =
      (fun x : B => x.1) ∘ (fun t : Fin (m + 1) => ⟨(e t).1, (hB_fin.mem_toFinset).mp (hSB (e t).2)⟩) := by
    ext t j
    exact congr_fun (hC_eq t) j
  rw [hcomp]
  refine hB_li.comp _ ?_
  intro t₁ t₂ h
  apply e.injective
  apply Subtype.ext
  exact congr_arg (Subtype.val : B → (Fin k → ZMod p)) h

private lemma exists_good_tuple {p k K₀ K L m : ℕ} [Fact p.Prime]
    (hk_ge1 : 1 ≤ k) (hmk : m + 1 ≤ k)
    (hK₀ : 2 * K₀ < p) (hK : 2 * K < p)
    (hbad1 : (2 * K₀ + 1) ^ k * 2 < p)
    (hbad2 : (2 * K + 1) ^ (k * (m + 1)) * (2 * L + 1) ^ (m + 1) * 2 < p ^ m) :
    ∃ a : Fin k → ZMod p,
      IsKIndep K₀ a ∧ ∀ d : ZMod p, d ≠ 0 → IsQuasiSep K L m (fun j => d * a j) := by
  classical
  let bad1 : Finset (Fin k → ZMod p) :=
    Finset.univ.filter fun a => ¬ IsKIndep K₀ a
  let bad2 : Finset (Fin k → ZMod p) :=
    Finset.univ.filter fun a => ∃ d : ZMod p, d ≠ 0 ∧ ¬ IsQuasiSep K L m (fun j => d * a j)
  -- Bound bad1.card
  let boxK₀ : Finset (Fin k → ℤ) := Fintype.piFinset fun _ => Finset.Icc (-(K₀ : ℤ)) (K₀ : ℤ)
  have hboxK₀_card : boxK₀.card = (2 * K₀ + 1) ^ k := by
    simp only [boxK₀, Fintype.card_piFinset, Int.card_Icc, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    congr 1; omega
  have hbad1_card : bad1.card ≤ (2 * K₀ + 1) ^ k * p ^ (k - 1) := by
    have hsub : bad1 ⊆ boxK₀.biUnion fun c =>
        if hc : c ≠ 0 then
          Finset.univ.filter fun a : Fin k → ZMod p => ∑ j, (c j : ZMod p) * a j = 0
        else ∅ := by
      intro a ha
      have hnot := (Finset.mem_filter.mp ha).2
      unfold IsKIndep at hnot
      push Not at hnot
      obtain ⟨c, hcne, hcbd, hsum⟩ := hnot
      rw [Finset.mem_biUnion]
      refine ⟨c, ?_, ?_⟩
      · simp only [boxK₀, Fintype.mem_piFinset, Finset.mem_Icc]
        intro j; exact abs_le.mp (hcbd j)
      · simp [hcne, hsum]
    calc bad1.card
        ≤ (boxK₀.biUnion fun c =>
            if hc : c ≠ 0 then
              Finset.univ.filter fun a : Fin k → ZMod p => ∑ j, (c j : ZMod p) * a j = 0
            else ∅).card := Finset.card_le_card hsub
      _ ≤ ∑ c ∈ boxK₀, (if hc : c ≠ 0 then
            Finset.univ.filter fun a : Fin k → ZMod p => ∑ j, (c j : ZMod p) * a j = 0
          else ∅).card := Finset.card_biUnion_le
      _ ≤ ∑ _c ∈ boxK₀, p ^ (k - 1) := by
          refine Finset.sum_le_sum fun c hc => ?_
          split_ifs with hcne
          · have hcnz : (fun j => (c j : ZMod p)) ≠ 0 := by
              intro h0
              apply hcne; ext j
              have hcj : (c j : ZMod p) = 0 := congr_fun h0 j
              have hbd : |c j| ≤ (K₀ : ℤ) := abs_le.mpr (by
                have hcj_mem := Fintype.mem_piFinset.mp hc j
                simpa [Finset.mem_Icc] using hcj_mem)
              obtain ⟨q, hq⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (c j) p).mp hcj
              have hq0 : q = 0 := by
                by_contra hqne
                have h1 : 1 ≤ |q| := Int.one_le_abs hqne
                have h2 : (p : ℤ) ≤ |c j| := by
                  rw [hq, abs_mul, abs_of_nonneg (Nat.cast_nonneg p)]; nlinarith
                omega
              simp [hq, hq0]
            have hli : LinearIndependent (ZMod p) (fun (_ : Fin 1) j => (c j : ZMod p)) := by
              rw [Fintype.linearIndependent_iff]
              intro g hg i
              have hi0 : i = 0 := Subsingleton.elim i 0
              subst hi0
              simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] at hg
              exact (smul_eq_zero.mp hg).resolve_right hcnz
            have hcard := card_linear_system_solutions (fun (_ : Fin 1) j => (c j : ZMod p)) hli 0
            have hfilt : (Finset.univ.filter fun a : Fin k → ZMod p =>
                ∑ j, (c j : ZMod p) * a j = 0) =
                (Finset.univ.filter fun a : Fin k → ZMod p =>
                  ∀ _ : Fin 1, ∑ j, (c j : ZMod p) * a j = (0 : Fin 1 → ZMod p) 0) := by
              ext a; simp
            rw [hfilt]
            exact le_of_eq hcard
          · simp
      _ = (2 * K₀ + 1) ^ k * p ^ (k - 1) := by rw [Finset.sum_const, smul_eq_mul, hboxK₀_card]
  -- Bound bad2.card
  let boxK : Finset (Fin (m + 1) → Fin k → ℤ) :=
    Fintype.piFinset fun _ => Fintype.piFinset fun _ => Finset.Icc (-(K : ℤ)) (K : ℤ)
  let boxL : Finset (Fin (m + 1) → ℤ) :=
    Fintype.piFinset fun _ => Finset.Icc (-(L : ℤ)) (L : ℤ)
  have hboxK_card : boxK.card = (2 * K + 1) ^ (k * (m + 1)) := by
    simp only [boxK, Fintype.card_piFinset, Int.card_Icc, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    rw [← pow_mul]
    congr 1; omega
  have hboxL_card : boxL.card = (2 * L + 1) ^ (m + 1) := by
    simp only [boxL, Fintype.card_piFinset, Int.card_Icc, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    congr 1; omega
  have hbad2_card : bad2.card ≤
      p * (2 * K + 1) ^ (k * (m + 1)) * (2 * L + 1) ^ (m + 1) * p ^ (k - (m + 1)) := by
    let idx := (Finset.univ : Finset (ZMod p)) ×ˢ (boxK ×ˢ boxL)
    let fiber : (ZMod p × (Fin (m + 1) → Fin k → ℤ) × (Fin (m + 1) → ℤ)) →
        Finset (Fin k → ZMod p) := fun ⟨d, C, y⟩ =>
      if hd : d ≠ 0 ∧ LinearIndependent (ZMod p) (fun t j => (C t j : ZMod p)) then
        Finset.univ.filter fun a : Fin k → ZMod p =>
          ∀ t, ∑ j, (C t j : ZMod p) * (d * a j) = (y t : ZMod p)
      else ∅
    have hsub : bad2 ⊆ idx.biUnion fiber := by
      intro a ha
      obtain ⟨d, hdne, hnot⟩ := (Finset.mem_filter.mp ha).2
      obtain ⟨C, hCbd, hCy, hCli⟩ := not_isQuasiSep_implies_linIndep (fun j => d * a j) hK hnot
      choose y hybd hyeq using hCy
      rw [Finset.mem_biUnion]
      refine ⟨(d, C, y), ?_, ?_⟩
      · simp only [idx, Finset.mem_product, Finset.mem_univ, true_and, boxK, boxL,
          Fintype.mem_piFinset, Finset.mem_Icc]
        exact ⟨fun t j => abs_le.mp (hCbd t j), fun t => abs_le.mp (hybd t)⟩
      · simp only [fiber]
        split_ifs with h
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyeq⟩
        · exact absurd ⟨hdne, hCli⟩ h
    calc bad2.card
        ≤ (idx.biUnion fiber).card := Finset.card_le_card hsub
      _ ≤ ∑ x ∈ idx, (fiber x).card := Finset.card_biUnion_le
      _ ≤ ∑ _x ∈ idx, p ^ (k - (m + 1)) := by
          refine Finset.sum_le_sum fun ⟨d, C, y⟩ _ => ?_
          simp only [fiber]
          split_ifs with h
          · rcases h with ⟨hdne, hCli⟩
            have hli' : LinearIndependent (ZMod p) (fun t j => d * (C t j : ZMod p)) := by
              have : (fun t j => d * (C t j : ZMod p)) = fun t => d • (fun j => (C t j : ZMod p)) := by
                ext t j; simp
              rw [this]
              exact hCli.units_smul (fun _ => Units.mk0 d hdne)
            have hcard := card_linear_system_solutions (fun t j => d * (C t j : ZMod p)) hli'
              (fun t => (y t : ZMod p))
            have hfilt : (Finset.univ.filter fun a : Fin k → ZMod p =>
                ∀ t, ∑ j, (C t j : ZMod p) * (d * a j) = (y t : ZMod p)) =
                (Finset.univ.filter fun a : Fin k → ZMod p =>
                  ∀ t, ∑ j, (d * (C t j : ZMod p)) * a j = (y t : ZMod p)) := by
              ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              refine forall_congr' fun t => Eq.congr_left ?_
              refine Finset.sum_congr rfl fun j _ => ?_; ring
            rw [hfilt]; exact le_of_eq hcard
          · simp
      _ = idx.card * p ^ (k - (m + 1)) := by rw [Finset.sum_const, smul_eq_mul]
      _ = p * (2 * K + 1) ^ (k * (m + 1)) * (2 * L + 1) ^ (m + 1) * p ^ (k - (m + 1)) := by
          simp only [idx, Finset.card_product, Finset.card_univ, ZMod.card, hboxK_card, hboxL_card]
          ring
  -- Show `(bad1 ∪ bad2).card < p ^ k`
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have htot : (bad1 ∪ bad2).card < (Finset.univ : Finset (Fin k → ZMod p)).card := by
    rw [Finset.card_univ, Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ZMod.card]
    have h1 : 2 * bad1.card < p ^ k := by
      have hpow : p * p ^ (k - 1) = p ^ k := by
        rw [← pow_succ', Nat.sub_add_cancel hk_ge1]
      calc 2 * bad1.card ≤ (2 * K₀ + 1) ^ k * 2 * p ^ (k - 1) := by linarith
        _ < p * p ^ (k - 1) := Nat.mul_lt_mul_of_pos_right hbad1 (pow_pos hp_pos _)
        _ = p ^ k := hpow
    have h2 : 2 * bad2.card < p ^ k := by
      have hpow : p ^ m * (p * p ^ (k - (m + 1))) = p ^ k := by
        rw [← pow_succ', ← pow_add, show m + (k - (m + 1) + 1) = k by omega]
      calc 2 * bad2.card
          ≤ ((2 * K + 1) ^ (k * (m + 1)) * (2 * L + 1) ^ (m + 1) * 2) * (p * p ^ (k - (m + 1))) := by
            have := Nat.mul_le_mul_left 2 hbad2_card
            linarith
        _ < p ^ m * (p * p ^ (k - (m + 1))) :=
            Nat.mul_lt_mul_of_pos_right hbad2 (mul_pos hp_pos (pow_pos hp_pos _))
        _ = p ^ k := hpow
    have hcard_union : (bad1 ∪ bad2).card ≤ bad1.card + bad2.card := Finset.card_union_le _ _
    omega
  obtain ⟨a, _, ha_not⟩ := Finset.exists_mem_notMem_of_card_lt_card htot
  rw [Finset.mem_union, not_or] at ha_not
  have h1 : IsKIndep K₀ a := by
    by_contra h; exact ha_not.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  have h2 : ∀ d : ZMod p, d ≠ 0 → IsQuasiSep K L m (fun j => d * a j) := by
    intro d hd
    by_contra h; exact ha_not.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨d, hd, h⟩⟩)
  exact ⟨a, h1, h2⟩

/-! ### Section 3: Exact Moment Transfer, 1D Gaussian Smoothing, and Density Lower Bound -/

private noncomputable def cosMod (m : ℕ) (u : ZMod m) : ℝ :=
  Real.cos (2 * Real.pi * (u.val : ℝ) / (m : ℝ))

private lemma cosMod_eq_eMod_re {m : ℕ} (u : ZMod m) :
    cosMod m u = (eMod m u).re := by
  unfold cosMod eMod
  have h : 2 * (Real.pi : ℂ) * Complex.I * (u.val : ℂ) / (m : ℂ) =
      ((2 * Real.pi * (u.val : ℝ) / (m : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.exp_ofReal_mul_I_re]

private lemma eMod_sum {m : ℕ} [NeZero m] {ι : Type*} (s : Finset ι) (f : ι → ZMod m) :
    eMod m (∑ i ∈ s, f i) = ∏ i ∈ s, eMod m (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [eMod_zero]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.prod_insert ha, eMod_add, ih]

private lemma cosMod_neg {m : ℕ} [NeZero m] (u : ZMod m) :
    cosMod m (-u) = cosMod m u := by
  rw [cosMod_eq_eMod_re, cosMod_eq_eMod_re, eMod_neg, Complex.conj_re]

private lemma ofReal_cosMod {m : ℕ} [NeZero m] (u : ZMod m) :
    (cosMod m u : ℂ) = (eMod m u + eMod m (-u)) / 2 := by
  rw [eMod_neg, Complex.add_conj, cosMod_eq_eMod_re]
  push_cast; ring

private lemma cosMod_add_half {R₀ : ℕ} (hR₀ : 0 < R₀) (u : ZMod (2 * R₀)) :
    cosMod (2 * R₀) (u + (R₀ : ZMod (2 * R₀))) = -cosMod (2 * R₀) u := by
  have : NeZero (2 * R₀) := ⟨by omega⟩
  rw [cosMod_eq_eMod_re, cosMod_eq_eMod_re, eMod_add]
  have hhalf : eMod (2 * R₀) (R₀ : ZMod (2 * R₀)) = -1 := by
    unfold eMod
    have hval : ((R₀ : ZMod (2 * R₀)).val : ℕ) = R₀ := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    rw [hval]
    have harg : 2 * (Real.pi : ℂ) * Complex.I * (R₀ : ℂ) / ((2 * R₀ : ℕ) : ℂ) =
        (Real.pi : ℂ) * Complex.I := by
      have hne : (R₀ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      push_cast
      field_simp [hne]
    rw [harg, Complex.exp_pi_mul_I]
  rw [hhalf, mul_neg_one, Complex.neg_re]

private lemma sum_cosMod_sq {R : ℕ} [NeZero R] (hR : 3 ≤ R) :
    (∑ u : ZMod R, (cosMod R u) ^ 2) = (R : ℝ) / 2 := by
  have hC : (∑ u : ZMod R, ((cosMod R u : ℂ) ^ 2)) = (R : ℂ) / 2 := by
    have hterm : ∀ u : ZMod R, (cosMod R u : ℂ) ^ 2 =
        (eMod R ((2 : ZMod R) * u) + eMod R ((-2 : ZMod R) * u) + 2) / 4 := by
      intro u
      rw [ofReal_cosMod]
      have h1 : eMod R u * eMod R u = eMod R ((2 : ZMod R) * u) := by
        rw [← eMod_add]; congr 1; ring
      have h2 : eMod R (-u) * eMod R (-u) = eMod R ((-2 : ZMod R) * u) := by
        rw [← eMod_add]; congr 1; ring
      have h3 : eMod R u * eMod R (-u) = 1 := by
        rw [← eMod_add, add_neg_cancel, eMod_zero]
      calc ((eMod R u + eMod R (-u)) / 2) ^ 2
          = (eMod R u * eMod R u + eMod R (-u) * eMod R (-u) + 2 * (eMod R u * eMod R (-u))) / 4 := by ring
        _ = (eMod R ((2 : ZMod R) * u) + eMod R ((-2 : ZMod R) * u) + 2) / 4 := by rw [h1, h2, h3]; ring
    simp_rw [hterm, ← Finset.sum_div, Finset.sum_add_distrib]
    have h2ne : (2 : ZMod R) ≠ 0 := by
      intro h0
      have hdvd : R ∣ 2 := (ZMod.natCast_eq_zero_iff 2 R).mp h0
      have := Nat.le_of_dvd (by omega) hdvd
      omega
    have hm2ne : (-2 : ZMod R) ≠ 0 := neg_ne_zero.mpr h2ne
    rw [sum_eMod_zmod, sum_eMod_zmod, ite_eq_right (fun h => absurd h h2ne),
      ite_eq_right (fun h => absurd h hm2ne),
      Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    ring
  have hre := congr_arg Complex.re hC
  simp only [Complex.re_sum, ← Complex.ofReal_pow, Complex.ofReal_re,
    Complex.div_ofNat_re, Complex.natCast_re] at hre
  exact hre

private noncomputable def fCos {p k : ℕ} (a : Fin k → ZMod p) (x : ZMod p) : ℝ :=
  ∑ j : Fin k, cosMod p (a j * x)

private noncomputable def ZCos {R k : ℕ} (ω : Fin k → ZMod R) : ℝ :=
  ∑ j : Fin k, cosMod R (ω j)

private lemma fCos_neg {p k : ℕ} [NeZero p] (a : Fin k → ZMod p) (x : ZMod p) :
    fCos a (-x) = fCos a x := by
  unfold fCos
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_neg, cosMod_neg]

private lemma abs_fCos_le {p k : ℕ} (a : Fin k → ZMod p) (x : ZMod p) :
    |fCos a x| ≤ (k : ℝ) := by
  unfold fCos
  calc |∑ j : Fin k, cosMod p (a j * x)|
      ≤ ∑ j : Fin k, |cosMod p (a j * x)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin k, (1 : ℝ) := Finset.sum_le_sum fun j _ => Real.abs_cos_le_one _
    _ = (k : ℝ) := by simp

private lemma avg_pow_fCos_eq_avg_pow_ZCos {p R k K₀ d : ℕ} [Fact p.Prime] [NeZero R]
    (a : Fin k → ZMod p) (ha : IsKIndep K₀ a) (hdK : d ≤ K₀) (hdR : d < R) :
    (∑ x : ZMod p, (fCos a x) ^ d) / (p : ℝ) =
      (∑ ω : Fin k → ZMod R, (ZCos ω) ^ d) / ((R : ℝ) ^ k) := by
  classical
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  -- Compare in ℂ via Fourier expansion of (∑_j (e(u_j) + e(-u_j)) / 2)^d
  let signVal : Bool → ℤ := fun b => if b then 1 else -1
  let coeff (idx : Fin d → Fin k × Bool) (j : Fin k) : ℤ :=
    ∑ r : Fin d, if (idx r).1 = j then signVal (idx r).2 else 0
  have hcoeff_bd : ∀ idx j, |coeff idx j| ≤ (d : ℤ) := by
    intro idx j
    calc |coeff idx j|
        ≤ ∑ r : Fin d, |if (idx r).1 = j then signVal (idx r).2 else 0| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _r : Fin d, (1 : ℤ) := Finset.sum_le_sum fun r _ => by
          by_cases h1 : (idx r).1 = j <;> cases (idx r).2 <;> simp [signVal, h1]
      _ = (d : ℤ) := by simp
  have hf_expand : ∀ x : ZMod p,
      ((fCos a x : ℂ) ^ d) =
        (1 / 2 ^ d : ℂ) * ∑ idx : Fin d → Fin k × Bool,
          eMod p ((∑ j : Fin k, (coeff idx j : ZMod p) * a j) * x) := by
    intro x
    have h1 : (fCos a x : ℂ) = (1 / 2 : ℂ) * ∑ jb : Fin k × Bool,
        eMod p (((signVal jb.2 : ZMod p) * a jb.1) * x) := by
      unfold fCos
      rw [Complex.ofReal_sum]
      simp_rw [ofReal_cosMod]
      rw [← Finset.sum_div, div_eq_mul_inv, mul_comm, one_div]
      congr 1
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Fintype.sum_bool]
      simp only [signVal, ↓reduceIte, Bool.false_eq_true, Int.cast_one, Int.cast_neg,
        one_mul, neg_mul]
    rw [h1, mul_pow, one_div, inv_pow, ← one_div, Fintype.sum_pow]
    congr 1
    refine Finset.sum_congr rfl fun idx _ => ?_
    rw [← eMod_sum]
    have harg : (∑ r : Fin d, (signVal (idx r).2 : ZMod p) * a (idx r).1 * x) =
        (∑ j : Fin k, (coeff idx j : ZMod p) * a j) * x := by
      simp_rw [Finset.sum_mul]
      have hswap : ∀ j : Fin k, (coeff idx j : ZMod p) * a j * x =
          ∑ r : Fin d, (if (idx r).1 = j then (signVal (idx r).2 : ZMod p) * a j * x else 0) := by
        intro j
        simp only [coeff, Int.cast_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun r _ => ?_
        split_ifs <;> simp
      simp_rw [hswap]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => ?_
      simp
    rw [← harg]
  have hZ_expand : ∀ ω : Fin k → ZMod R,
      ((ZCos ω : ℂ) ^ d) =
        (1 / 2 ^ d : ℂ) * ∑ idx : Fin d → Fin k × Bool,
          ∏ j : Fin k, eMod R ((coeff idx j : ZMod R) * ω j) := by
    intro ω
    have h1 : (ZCos ω : ℂ) = (1 / 2 : ℂ) * ∑ jb : Fin k × Bool,
        eMod R ((signVal jb.2 : ZMod R) * ω jb.1) := by
      unfold ZCos
      rw [Complex.ofReal_sum]
      simp_rw [ofReal_cosMod]
      rw [← Finset.sum_div, div_eq_mul_inv, mul_comm, one_div]
      congr 1
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Fintype.sum_bool]
      simp only [signVal, ↓reduceIte, Bool.false_eq_true, Int.cast_one, Int.cast_neg,
        one_mul, neg_one_mul]
    rw [h1, mul_pow, one_div, inv_pow, ← one_div, Fintype.sum_pow]
    congr 1
    refine Finset.sum_congr rfl fun idx _ => ?_
    have hprod_eq : ∀ j : Fin k, eMod R ((coeff idx j : ZMod R) * ω j) =
        ∏ r : Fin d, if (idx r).1 = j then eMod R ((signVal (idx r).2 : ZMod R) * ω j) else 1 := by
      intro j
      simp only [coeff, Int.cast_sum, Finset.sum_mul, eMod_sum]
      refine Finset.prod_congr rfl fun r _ => ?_
      split_ifs with h
      · rfl
      · simp [eMod_zero]
    simp_rw [hprod_eq]
    rw [Finset.prod_comm]
    refine Finset.prod_congr rfl fun r _ => ?_
    simp
  have hLHS : (∑ x : ZMod p, ((fCos a x : ℂ) ^ d)) / (p : ℂ) =
      (1 / 2 ^ d : ℂ) * ∑ idx : Fin d → Fin k × Bool, if coeff idx = 0 then (1 : ℂ) else 0 := by
    simp_rw [hf_expand]
    rw [← Finset.mul_sum, Finset.sum_comm, mul_div_assoc]
    congr 1
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun idx _ => ?_
    rw [sum_eMod_zmod]
    have hiff : (∑ j : Fin k, (coeff idx j : ZMod p) * a j = 0) ↔ coeff idx = 0 := by
      constructor
      · intro h0
        by_contra hne
        exact ha (coeff idx) hne (fun j => (hcoeff_bd idx j).trans (by exact_mod_cast hdK)) h0
      · intro h0; simp [h0]
    by_cases h0 : coeff idx = 0
    · simp only [h0, ↓reduceIte, Pi.zero_apply, Int.cast_zero, zero_mul, Finset.sum_const_zero]
      exact div_self (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
    · simp only [mt hiff.mp h0, h0, ↓reduceIte, zero_div]
  have hRHS : (∑ ω : Fin k → ZMod R, ((ZCos ω : ℂ) ^ d)) / ((R : ℂ) ^ k) =
      (1 / 2 ^ d : ℂ) * ∑ idx : Fin d → Fin k × Bool, if coeff idx = 0 then (1 : ℂ) else 0 := by
    simp_rw [hZ_expand]
    rw [← Finset.mul_sum, Finset.sum_comm, mul_div_assoc]
    congr 1
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun idx _ => ?_
    have hfact : ∑ ω : Fin k → ZMod R, ∏ j : Fin k, eMod R ((coeff idx j : ZMod R) * ω j) =
        ∏ j : Fin k, ∑ u : ZMod R, eMod R ((coeff idx j : ZMod R) * u) :=
      (Fintype.prod_sum (fun j u => eMod R ((coeff idx j : ZMod R) * u))).symm
    rw [hfact]
    have hzero_iff : ∀ j : Fin k, ((coeff idx j : ZMod R) = 0) ↔ coeff idx j = 0 := by
      intro j
      constructor
      · intro h0
        obtain ⟨q, hq⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (coeff idx j) R).mp h0
        have hq0 : q = 0 := by
          by_contra hqne
          have h1 : 1 ≤ |q| := Int.one_le_abs hqne
          have h2 : (R : ℤ) ≤ |coeff idx j| := by
            rw [hq, abs_mul, abs_of_nonneg (Nat.cast_nonneg R)]; nlinarith
          have h3 := hcoeff_bd idx j
          omega
        simp [hq, hq0]
      · intro h0; simp [h0]
    by_cases h0 : coeff idx = 0
    · simp only [h0, ↓reduceIte, Pi.zero_apply, Int.cast_zero, zero_mul, eMod_zero,
        Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one,
        Finset.prod_const, Fintype.card_fin]
      exact div_self (pow_ne_zero k (Nat.cast_ne_zero.mpr (NeZero.ne R)))
    · simp only [h0, ↓reduceIte]
      have hex : ∃ j : Fin k, coeff idx j ≠ 0 := by
        by_contra hall
        push Not at hall
        exact h0 (funext hall)
      obtain ⟨j₀, hj₀⟩ := hex
      have hprod0 : ∏ j : Fin k, ∑ u : ZMod R, eMod R ((coeff idx j : ZMod R) * u) = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
        rw [sum_eMod_zmod]
        simp only [mt (hzero_iff j₀).mp hj₀, ↓reduceIte]
      rw [hprod0, zero_div]
  have heqC : (((∑ x : ZMod p, (fCos a x) ^ d) / (p : ℝ) : ℝ) : ℂ) =
      (((∑ ω : Fin k → ZMod R, (ZCos ω) ^ d) / ((R : ℝ) ^ k) : ℝ) : ℂ) := by
    simp only [Complex.ofReal_div, Complex.ofReal_sum, Complex.ofReal_pow, Complex.ofReal_natCast]
    exact hLHS.trans hRHS.symm
  exact Complex.ofReal_injective heqC

private lemma avg_poly_fCos_eq_avg_poly_ZCos {p R k K₀ : ℕ} [Fact p.Prime] [NeZero R]
    (a : Fin k → ZMod p) (ha : IsKIndep K₀ a) (hKR : K₀ < R)
    (P : Polynomial ℝ) (hdeg : P.natDegree ≤ K₀) :
    (∑ x : ZMod p, P.eval (fCos a x)) / (p : ℝ) =
      (∑ ω : Fin k → ZMod R, P.eval (ZCos ω)) / ((R : ℝ) ^ k) := by
  have hP : ∀ t : ℝ, P.eval t = ∑ d ∈ Finset.range (P.natDegree + 1), P.coeff d * t ^ d := by
    intro t
    rw [Polynomial.eval_eq_sum_range]
  simp_rw [hP]
  rw [Finset.sum_comm, Finset.sum_div]
  conv_rhs => rw [Finset.sum_comm, Finset.sum_div]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [Finset.mem_range] at hd
  rw [← Finset.mul_sum, ← Finset.mul_sum, mul_div_assoc, mul_div_assoc]
  congr 1
  exact avg_pow_fCos_eq_avg_pow_ZCos a ha (by omega) (by omega)

private lemma sum_ZCos_odd_poly_eq_zero {R₀ k : ℕ} [NeZero (2 * R₀)] (hR₀ : 0 < R₀)
    (P : Polynomial ℝ) (hodd : ∀ t : ℝ, P.eval (-t) = -P.eval t) :
    ∑ ω : Fin k → ZMod (2 * R₀), P.eval (ZCos ω) = 0 := by
  let σ : (Fin k → ZMod (2 * R₀)) ≃ (Fin k → ZMod (2 * R₀)) :=
    Equiv.addRight (fun _ => (R₀ : ZMod (2 * R₀)))
  have hshift : ∑ ω : Fin k → ZMod (2 * R₀), P.eval (ZCos ω) =
      ∑ ω : Fin k → ZMod (2 * R₀), P.eval (ZCos (σ ω)) :=
    (Fintype.sum_equiv σ _ _ (fun _ => rfl)).symm
  have hneg : ∀ ω : Fin k → ZMod (2 * R₀), ZCos (σ ω) = -ZCos ω := by
    intro ω
    unfold ZCos
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact cosMod_add_half hR₀ (ω j)
  have hsum_neg : ∑ ω : Fin k → ZMod (2 * R₀), P.eval (ZCos (σ ω)) =
      -(∑ ω : Fin k → ZMod (2 * R₀), P.eval (ZCos ω)) := by
    simp_rw [hneg, hodd, Finset.sum_neg_distrib]
  linarith

/-! #### 1D Gaussian Smoothing Bound for `ZCos` -/

private lemma gaussian_fourier_real (lam z : ℝ) (hlam : 0 < lam) :
    Real.exp (-lam * z ^ 2) =
      (1 / Real.sqrt (2 * Real.pi)) *
        (∫ t : ℝ, Complex.exp (-(t : ℂ) ^ 2 / 2) *
          Complex.exp (Complex.I * ((t * Real.sqrt (2 * lam) * z : ℝ) : ℂ))).re := by
  set s : ℝ := Real.sqrt (2 * lam)
  have hs2 : s ^ 2 = 2 * lam := Real.sq_sqrt (by linarith)
  have h1 : ∀ t : ℝ,
      Complex.exp (-(t : ℂ) ^ 2 / 2) * Complex.exp (Complex.I * ((t * s * z : ℝ) : ℂ)) =
        Complex.exp (-(lam * z ^ 2 : ℂ)) *
          Complex.exp (-(1 / 2 : ℂ) * ((t : ℂ) + ((-s * z : ℝ) : ℂ) * Complex.I) ^ 2) := by
    intro t
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    have hs2C : (s : ℂ) ^ 2 = 2 * (lam : ℂ) := by exact_mod_cast hs2
    push_cast
    linear_combination -(1 / 2 : ℂ) * (z : ℂ) ^ 2 * hs2C +
      (1 / 2 : ℂ) * (s : ℂ) ^ 2 * (z : ℂ) ^ 2 * Complex.I_sq
  simp_rw [h1]
  rw [MeasureTheory.integral_const_mul]
  have hb : (0 : ℝ) < (1 / 2 : ℂ).re := by norm_num
  rw [GaussianFourier.integral_cexp_neg_mul_sq_add_real_mul_I hb (-s * z)]
  have hsqrt : ((Real.pi : ℂ) / (1 / 2 : ℂ)) ^ (1 / 2 : ℂ) = ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) := by
    have h2pi : (Real.pi : ℂ) / (1 / 2 : ℂ) = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; ring
    rw [h2pi, Real.sqrt_eq_rpow, Complex.ofReal_cpow (by positivity)]
    norm_num
  rw [hsqrt]
  have hexp : Complex.exp (-(lam * z ^ 2 : ℂ)) = ((Real.exp (-lam * z ^ 2) : ℝ) : ℂ) := by
    rw [show -(lam * z ^ 2 : ℂ) = ((-lam * z ^ 2 : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_exp]
  rw [hexp, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hpos : Real.sqrt (2 * Real.pi) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by positivity))
  field_simp [hpos]

private lemma cos_le_one_sub_sq_div_five {x : ℝ} (hx : |x| ≤ 1) :
    Real.cos x ≤ 1 - x ^ 2 / 5 := by
  have hcos : Real.cos x = 1 - 2 * Real.sin (|x| / 2) ^ 2 := by
    rw [← Real.cos_abs x]
    have h1 := Real.cos_two_mul' (|x| / 2)
    have h2 : 2 * (|x| / 2) = |x| := by ring
    rw [h2] at h1
    nlinarith [Real.sin_sq_add_cos_sq (|x| / 2)]
  have hy0 : 0 ≤ |x| / 2 := by positivity
  have hy1 : |x| / 2 ≤ Real.pi / 2 := by linarith [Real.pi_gt_three]
  have hsin : 2 / Real.pi * (|x| / 2) ≤ Real.sin (|x| / 2) := Real.mul_le_sin hy0 hy1
  have hsq : (2 / Real.pi * (|x| / 2)) ^ 2 ≤ Real.sin (|x| / 2) ^ 2 := by
    have hnonneg : 0 ≤ 2 / Real.pi * (|x| / 2) := by positivity
    nlinarith [hsin, hnonneg]
  have hpi2 : Real.pi ^ 2 < 10 := by nlinarith [Real.pi_lt_d2]
  have hcoef : (1 : ℝ) / 5 ≤ 2 / Real.pi ^ 2 := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    linarith
  have hbound : x ^ 2 / 5 ≤ 2 * (2 / Real.pi * (|x| / 2)) ^ 2 := by
    have heq : 2 * (2 / Real.pi * (|x| / 2)) ^ 2 = (2 / Real.pi ^ 2) * x ^ 2 := by
      have habs : |x| ^ 2 = x ^ 2 := sq_abs x
      calc 2 * (2 / Real.pi * (|x| / 2)) ^ 2
          = (2 / Real.pi ^ 2) * |x| ^ 2 := by ring
        _ = (2 / Real.pi ^ 2) * x ^ 2 := by rw [habs]
    rw [heq]
    nlinarith [sq_nonneg x]
  linarith

private lemma avg_exp_neg_sq_ZCos_le {R₀ k : ℕ} [NeZero (2 * R₀)] (hR₀ : 2 ≤ R₀) {lam : ℝ} (hlam : 0 < lam) :
    (∑ ω : Fin k → ZMod (2 * R₀), Real.exp (-lam * (ZCos ω) ^ 2)) / (((2 * R₀ : ℕ) : ℝ) ^ k) ≤
      1 / Real.sqrt (1 + 2 * (k : ℝ) * lam / 5) + 16 * lam := by
  have hR_ge3 : 3 ≤ 2 * R₀ := by omega
  set R : ℕ := 2 * R₀
  set s : ℝ := Real.sqrt (2 * lam)
  have hs2 : s ^ 2 = 2 * lam := Real.sq_sqrt (by linarith)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by linarith)
  -- Express each term via 1D Gaussian Fourier integral
  let g (ω : Fin k → ZMod R) (t : ℝ) : ℂ :=
    Complex.exp (-(t : ℂ) ^ 2 / 2) * Complex.exp (Complex.I * ((t * s * ZCos ω : ℝ) : ℂ))
  have hg_norm : ∀ ω t, ‖g ω t‖ = Real.exp (-t ^ 2 / 2) := by
    intro ω t
    simp only [g, norm_mul]
    have h1 : ‖Complex.exp (-(t : ℂ) ^ 2 / 2)‖ = Real.exp (-t ^ 2 / 2) := by
      have : (-(t : ℂ) ^ 2 / 2) = (((-t ^ 2 / 2 : ℝ) : ℂ)) := by push_cast; ring
      rw [this, Complex.norm_exp_ofReal]
    have h2 : ‖Complex.exp (Complex.I * ((t * s * ZCos ω : ℝ) : ℂ))‖ = 1 := by
      rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I _
    rw [h1, h2, mul_one]
  have hg_int : ∀ ω, MeasureTheory.Integrable (g ω) := by
    intro ω
    have hint_gauss : MeasureTheory.Integrable (fun t : ℝ => Real.exp (-(1 / 2 : ℝ) * t ^ 2)) :=
      integrable_exp_neg_mul_sq (by norm_num)
    refine MeasureTheory.Integrable.mono' hint_gauss ?_ ?_
    · refine Continuous.aestronglyMeasurable ?_
      unfold g; fun_prop
    · filter_upwards with t
      rw [hg_norm]
      exact le_of_eq (by congr 1; ring)
  have hsum_eq : (∑ ω : Fin k → ZMod R, Real.exp (-lam * (ZCos ω) ^ 2)) / ((R : ℝ) ^ k) =
      (1 / Real.sqrt (2 * Real.pi)) *
        (∫ t : ℝ, Complex.exp (-(t : ℂ) ^ 2 / 2) *
          (((1 / (R : ℂ)) * ∑ u : ZMod R,
            Complex.exp (Complex.I * ((t * s * cosMod R u : ℝ) : ℂ))) ^ k)).re := by
    have hterm : ∀ ω : Fin k → ZMod R,
        Real.exp (-lam * (ZCos ω) ^ 2) = (1 / Real.sqrt (2 * Real.pi)) * (∫ t : ℝ, g ω t).re :=
      fun ω => gaussian_fourier_real lam (ZCos ω) hlam
    simp_rw [hterm]
    have hsum_int : ∑ ω : Fin k → ZMod R, ∫ t : ℝ, g ω t =
        ∫ t : ℝ, ∑ ω : Fin k → ZMod R, g ω t := by
      classical
      have hgen : ∀ s : Finset (Fin k → ZMod R),
          MeasureTheory.Integrable (fun t => ∑ ω ∈ s, g ω t) ∧
          ∑ ω ∈ s, ∫ t : ℝ, g ω t = ∫ t : ℝ, ∑ ω ∈ s, g ω t := by
        intro s
        induction s using Finset.induction_on with
        | empty => exact ⟨by simp, by simp⟩
        | insert a s ha ih =>
            refine ⟨?_, ?_⟩
            · simp_rw [Finset.sum_insert ha]
              exact (hg_int a).add ih.1
            · simp_rw [Finset.sum_insert ha]
              rw [ih.2, ← MeasureTheory.integral_add (hg_int a) ih.1]
      exact (hgen Finset.univ).2
    rw [← Finset.mul_sum, mul_div_assoc, ← Complex.re_sum, hsum_int]
    congr 1
    rw [← Complex.ofReal_re ((((R : ℝ) ^ k) : ℝ)), ← Complex.div_ofReal_re]
    rw [← MeasureTheory.integral_div]
    congr 1
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    have hfact : (∑ ω : Fin k → ZMod R, g ω t) / (((R : ℝ) ^ k : ℝ) : ℂ) =
        Complex.exp (-(t : ℂ) ^ 2 / 2) *
          (((1 / (R : ℂ)) * ∑ u : ZMod R,
            Complex.exp (Complex.I * ((t * s * cosMod R u : ℝ) : ℂ))) ^ k) := by
      simp only [g, ← Finset.mul_sum, mul_div_assoc]
      congr 1
      have hprod : ∑ ω : Fin k → ZMod R, Complex.exp (Complex.I * ((t * s * ZCos ω : ℝ) : ℂ)) =
          (∑ u : ZMod R, Complex.exp (Complex.I * ((t * s * cosMod R u : ℝ) : ℂ))) ^ k := by
        have h1 : ∀ ω : Fin k → ZMod R,
            Complex.exp (Complex.I * ((t * s * ZCos ω : ℝ) : ℂ)) =
              ∏ j : Fin k, Complex.exp (Complex.I * ((t * s * cosMod R (ω j) : ℝ) : ℂ)) := by
          intro ω
          rw [← Complex.exp_sum]
          congr 1
          unfold ZCos
          push_cast
          rw [Finset.mul_sum, Finset.mul_sum]
        simp_rw [h1]
        rw [← Fintype.prod_sum (fun (_ : Fin k) (u : ZMod R) =>
          Complex.exp (Complex.I * ((t * s * cosMod R u : ℝ) : ℂ)))]
        simp
      rw [hprod, mul_pow, one_div, inv_pow, ← div_eq_inv_mul]
      push_cast; rfl
    exact hfact
  rw [hsum_eq]
  -- Define characteristic function φ(θ) and bound its norm
  let φ (θ : ℝ) : ℂ :=
    (1 / (R : ℂ)) * ∑ u : ZMod R, Complex.exp (Complex.I * ((θ * cosMod R u : ℝ) : ℂ))
  have hφ_le_one : ∀ θ : ℝ, ‖φ θ‖ ≤ 1 := by
    intro θ
    simp only [φ, norm_mul, one_div, norm_inv, Complex.norm_natCast]
    have htri : ‖∑ u : ZMod R, Complex.exp (Complex.I * ((θ * cosMod R u : ℝ) : ℂ))‖ ≤ (R : ℝ) := by
      calc ‖∑ u : ZMod R, Complex.exp (Complex.I * ((θ * cosMod R u : ℝ) : ℂ))‖
          ≤ ∑ u : ZMod R, ‖Complex.exp (Complex.I * ((θ * cosMod R u : ℝ) : ℂ))‖ :=
            norm_sum_le _ _
        _ = ∑ _u : ZMod R, (1 : ℝ) := by
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I _
        _ = (R : ℝ) := by simp [ZMod.card]
    have hRpos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [inv_mul_le_iff₀ hRpos, mul_one]
    exact htri
  have hφ_real : ∀ θ : ℝ, φ θ = (((∑ u : ZMod R, Real.cos (θ * cosMod R u)) / (R : ℝ) : ℝ) : ℂ) := by
    intro θ
    have hsum_real : ∑ u : ZMod R, Complex.exp (Complex.I * ((θ * cosMod R u : ℝ) : ℂ)) =
        ((∑ u : ZMod R, Real.cos (θ * cosMod R u) : ℝ) : ℂ) := by
      -- Pair u with u + R₀ using cosMod_add_half
      let σ : ZMod R ≃ ZMod R := Equiv.addRight (R₀ : ZMod R)
      have hshift : ∑ u : ZMod R, Complex.exp (Complex.I * ((θ * cosMod R u : ℝ) : ℂ)) =
          ∑ u : ZMod R, Complex.exp (Complex.I * ((θ * cosMod R (σ u) : ℝ) : ℂ)) :=
        (Fintype.sum_equiv σ _ _ (fun _ => rfl)).symm
      have h2 : 2 * ∑ u : ZMod R, Complex.exp (Complex.I * ((θ * cosMod R u : ℝ) : ℂ)) =
          ∑ u : ZMod R, (Complex.exp (Complex.I * ((θ * cosMod R u : ℝ) : ℂ)) +
            Complex.exp (Complex.I * ((θ * cosMod R (σ u) : ℝ) : ℂ))) := by
        rw [Finset.sum_add_distrib, ← hshift, two_mul]
      have hpair : ∀ u : ZMod R,
          Complex.exp (Complex.I * ((θ * cosMod R u : ℝ) : ℂ)) +
            Complex.exp (Complex.I * ((θ * cosMod R (σ u) : ℝ) : ℂ)) =
          2 * (Real.cos (θ * cosMod R u) : ℂ) := by
        intro u
        have hneg : cosMod R (σ u) = -cosMod R u := cosMod_add_half (by omega) u
        rw [hneg, mul_neg]
        have harg1 : Complex.I * ((θ * cosMod R u : ℝ) : ℂ) = ((θ * cosMod R u : ℝ) : ℂ) * Complex.I := by ring
        have harg2 : Complex.I * ((-(θ * cosMod R u) : ℝ) : ℂ) = -(((θ * cosMod R u : ℝ) : ℂ) * Complex.I) := by
          push_cast; ring
        rw [harg1, harg2]
        rw [Complex.ofReal_cos, Complex.cos]
        ring
      simp_rw [hpair, ← Finset.mul_sum] at h2
      have h2' : ∑ u : ZMod R, Complex.exp (Complex.I * ((θ * cosMod R u : ℝ) : ℂ)) =
          ∑ u : ZMod R, (Real.cos (θ * cosMod R u) : ℂ) := mul_left_cancel₀ two_ne_zero h2
      rw [h2', Complex.ofReal_sum]
    simp only [φ, hsum_real, div_eq_inv_mul]
    push_cast; ring
  have hφ_small : ∀ θ : ℝ, |θ| ≤ 1 → ‖φ θ‖ ≤ Real.exp (-θ ^ 2 / 10) := by
    intro θ hθ
    rw [hφ_real θ, Complex.norm_real, Real.norm_eq_abs]
    have hRpos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr (by omega)
    have hcos_nonneg : ∀ u : ZMod R, 0 ≤ Real.cos (θ * cosMod R u) := by
      intro u
      have habs : |θ * cosMod R u| ≤ 1 := by
        rw [abs_mul]
        calc |θ| * |cosMod R u| ≤ 1 * 1 :=
              mul_le_mul hθ (Real.abs_cos_le_one _) (abs_nonneg _) (by norm_num)
          _ = 1 := one_mul 1
      have h1 : -(Real.pi / 2) ≤ θ * cosMod R u := by
        have := (abs_le.mp habs).1; linarith [Real.pi_gt_three]
      have h2 : θ * cosMod R u ≤ Real.pi / 2 := by
        have := (abs_le.mp habs).2; linarith [Real.pi_gt_three]
      exact Real.cos_nonneg_of_mem_Icc ⟨h1, h2⟩
    have hsum_nonneg : 0 ≤ (∑ u : ZMod R, Real.cos (θ * cosMod R u)) / (R : ℝ) :=
      div_nonneg (Finset.sum_nonneg fun u _ => hcos_nonneg u) (le_of_lt hRpos)
    rw [abs_of_nonneg hsum_nonneg]
    have hsum_le : ∑ u : ZMod R, Real.cos (θ * cosMod R u) ≤
        ∑ u : ZMod R, (1 - (θ * cosMod R u) ^ 2 / 5) := by
      refine Finset.sum_le_sum fun u _ => cos_le_one_sub_sq_div_five ?_
      rw [abs_mul]
      calc |θ| * |cosMod R u| ≤ 1 * 1 :=
            mul_le_mul hθ (Real.abs_cos_le_one _) (abs_nonneg _) (by norm_num)
        _ = 1 := one_mul 1
    have hsum_eval : ∑ u : ZMod R, (1 - (θ * cosMod R u) ^ 2 / 5) =
        (R : ℝ) * (1 - θ ^ 2 / 10) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one]
      have hsq : ∑ u : ZMod R, (θ * cosMod R u) ^ 2 / 5 =
          (θ ^ 2 / 5) * ∑ u : ZMod R, (cosMod R u) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => by ring
      rw [hsq, sum_cosMod_sq hR_ge3]
      ring
    have hdiv_le : (∑ u : ZMod R, Real.cos (θ * cosMod R u)) / (R : ℝ) ≤ 1 - θ ^ 2 / 10 := by
      rw [div_le_iff₀ hRpos]
      linarith
    calc (∑ u : ZMod R, Real.cos (θ * cosMod R u)) / (R : ℝ)
        ≤ 1 - θ ^ 2 / 10 := hdiv_le
      _ ≤ Real.exp (-θ ^ 2 / 10) := by
          have := Real.add_one_le_exp (-θ ^ 2 / 10)
          linarith
  -- Pointwise norm bound on the integrand
  have hpt : ∀ t : ℝ,
      ‖Complex.exp (-(t : ℂ) ^ 2 / 2) * (φ (t * s)) ^ k‖ ≤
        Real.exp (-(1 / 2 + (k : ℝ) * lam / 5) * t ^ 2) +
          8 * lam * Real.exp (-(1 / 4 : ℝ) * t ^ 2) := by
    intro t
    rw [norm_mul, norm_pow]
    have hexp_norm : ‖Complex.exp (-(t : ℂ) ^ 2 / 2)‖ = Real.exp (-t ^ 2 / 2) := by
      have : (-(t : ℂ) ^ 2 / 2) = (((-t ^ 2 / 2 : ℝ) : ℂ)) := by push_cast; ring
      rw [this, Complex.norm_exp_ofReal]
    rw [hexp_norm]
    by_cases hts : |t * s| ≤ 1
    · have h1 : ‖φ (t * s)‖ ^ k ≤ Real.exp (-(k : ℝ) * (t * s) ^ 2 / 10) := by
        calc ‖φ (t * s)‖ ^ k
            ≤ (Real.exp (-(t * s) ^ 2 / 10)) ^ k :=
              pow_le_pow_left₀ (norm_nonneg _) (hφ_small (t * s) hts) k
          _ = Real.exp ((k : ℝ) * (-(t * s) ^ 2 / 10)) := by rw [← Real.exp_nat_mul]
          _ = Real.exp (-(k : ℝ) * (t * s) ^ 2 / 10) := by congr 1; ring
      have h2 : Real.exp (-t ^ 2 / 2) * Real.exp (-(k : ℝ) * (t * s) ^ 2 / 10) =
          Real.exp (-(1 / 2 + (k : ℝ) * lam / 5) * t ^ 2) := by
        rw [← Real.exp_add]
        congr 1
        rw [mul_pow, hs2]
        ring
      have h3 : Real.exp (-t ^ 2 / 2) * ‖φ (t * s)‖ ^ k ≤
          Real.exp (-(1 / 2 + (k : ℝ) * lam / 5) * t ^ 2) := by
        calc Real.exp (-t ^ 2 / 2) * ‖φ (t * s)‖ ^ k
            ≤ Real.exp (-t ^ 2 / 2) * Real.exp (-(k : ℝ) * (t * s) ^ 2 / 10) :=
              mul_le_mul_of_nonneg_left h1 (Real.exp_nonneg _)
          _ = Real.exp (-(1 / 2 + (k : ℝ) * lam / 5) * t ^ 2) := h2
      have h4 : 0 ≤ 8 * lam * Real.exp (-(1 / 4 : ℝ) * t ^ 2) := by positivity
      linarith
    · push Not at hts
      have hpow : ‖φ (t * s)‖ ^ k ≤ 1 := pow_le_one₀ (norm_nonneg _) (hφ_le_one (t * s))
      have h1_lt : 1 ≤ 2 * lam * t ^ 2 := by
        have hsq : 1 ≤ (t * s) ^ 2 := by
          have : 1 ≤ |t * s| ^ 2 := by nlinarith
          rwa [sq_abs] at this
        rw [mul_pow, hs2] at hsq
        linarith
      have hgauss_tail : t ^ 2 * Real.exp (-t ^ 2 / 2) ≤ 4 * Real.exp (-(1 / 4 : ℝ) * t ^ 2) := by
        have hexp_ge : t ^ 2 / 4 ≤ Real.exp (t ^ 2 / 4) := by
          linarith [Real.add_one_le_exp (t ^ 2 / 4)]
        have hmul := mul_le_mul_of_nonneg_right hexp_ge (Real.exp_nonneg (-t ^ 2 / 2))
        rw [← Real.exp_add] at hmul
        have harg : t ^ 2 / 4 + -t ^ 2 / 2 = -(1 / 4 : ℝ) * t ^ 2 := by ring
        rw [harg] at hmul
        linarith
      have hbound : Real.exp (-t ^ 2 / 2) * ‖φ (t * s)‖ ^ k ≤
          8 * lam * Real.exp (-(1 / 4 : ℝ) * t ^ 2) := by
        calc Real.exp (-t ^ 2 / 2) * ‖φ (t * s)‖ ^ k
            ≤ Real.exp (-t ^ 2 / 2) * 1 := mul_le_mul_of_nonneg_left hpow (Real.exp_nonneg _)
          _ = Real.exp (-t ^ 2 / 2) := mul_one _
          _ ≤ (2 * lam * t ^ 2) * Real.exp (-t ^ 2 / 2) :=
              le_mul_of_one_le_left (Real.exp_nonneg _) h1_lt
          _ = 2 * lam * (t ^ 2 * Real.exp (-t ^ 2 / 2)) := by ring
          _ ≤ 2 * lam * (4 * Real.exp (-(1 / 4 : ℝ) * t ^ 2)) :=
              mul_le_mul_of_nonneg_left hgauss_tail (by linarith)
          _ = 8 * lam * Real.exp (-(1 / 4 : ℝ) * t ^ 2) := by ring
      have hpos : 0 ≤ Real.exp (-(1 / 2 + (k : ℝ) * lam / 5) * t ^ 2) := Real.exp_nonneg _
      linarith
  -- Integrate both sides
  have hint_lhs : MeasureTheory.Integrable (fun t : ℝ => Complex.exp (-(t : ℂ) ^ 2 / 2) * (φ (t * s)) ^ k) := by
    refine MeasureTheory.Integrable.mono' (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)) ?_ ?_
    · refine Continuous.aestronglyMeasurable ?_
      unfold φ; fun_prop
    · filter_upwards with t
      rw [norm_mul, norm_pow]
      have hexp_norm : ‖Complex.exp (-(t : ℂ) ^ 2 / 2)‖ = Real.exp (-(1 / 2 : ℝ) * t ^ 2) := by
        have : (-(t : ℂ) ^ 2 / 2) = (((-(1 / 2 : ℝ) * t ^ 2 : ℝ) : ℂ)) := by push_cast; ring
        rw [this, Complex.norm_exp_ofReal]
      rw [hexp_norm]
      exact mul_le_of_le_one_right (Real.exp_nonneg _) (pow_le_one₀ (norm_nonneg _) (hφ_le_one _))
  have ha_pos : (0 : ℝ) < 1 / 2 + (k : ℝ) * lam / 5 := by positivity
  have hint_rhs1 : MeasureTheory.Integrable (fun t : ℝ => Real.exp (-(1 / 2 + (k : ℝ) * lam / 5) * t ^ 2)) :=
    integrable_exp_neg_mul_sq ha_pos
  have hint_rhs2 : MeasureTheory.Integrable (fun t : ℝ => 8 * lam * Real.exp (-(1 / 4 : ℝ) * t ^ 2)) :=
    (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)).const_mul _
  have hre_le : (∫ t : ℝ, Complex.exp (-(t : ℂ) ^ 2 / 2) * (φ (t * s)) ^ k).re ≤
      ∫ t : ℝ, (Real.exp (-(1 / 2 + (k : ℝ) * lam / 5) * t ^ 2) +
        8 * lam * Real.exp (-(1 / 4 : ℝ) * t ^ 2)) := by
    calc (∫ t : ℝ, Complex.exp (-(t : ℂ) ^ 2 / 2) * (φ (t * s)) ^ k).re
        ≤ ‖∫ t : ℝ, Complex.exp (-(t : ℂ) ^ 2 / 2) * (φ (t * s)) ^ k‖ := Complex.re_le_norm _
      _ ≤ ∫ t : ℝ, ‖Complex.exp (-(t : ℂ) ^ 2 / 2) * (φ (t * s)) ^ k‖ :=
          MeasureTheory.norm_integral_le_integral_norm _
      _ ≤ ∫ t : ℝ, (Real.exp (-(1 / 2 + (k : ℝ) * lam / 5) * t ^ 2) +
            8 * lam * Real.exp (-(1 / 4 : ℝ) * t ^ 2)) :=
          MeasureTheory.integral_mono hint_lhs.norm (hint_rhs1.add hint_rhs2) hpt
  rw [MeasureTheory.integral_add hint_rhs1 hint_rhs2, MeasureTheory.integral_const_mul,
    integral_gaussian, integral_gaussian] at hre_le
  have hsqrt_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have hdiv := mul_le_mul_of_nonneg_left hre_le (by positivity : (0 : ℝ) ≤ 1 / Real.sqrt (2 * Real.pi))
  have hterm1 : 1 / Real.sqrt (2 * Real.pi) * Real.sqrt (Real.pi / (1 / 2 + (k : ℝ) * lam / 5)) =
      1 / Real.sqrt (1 + 2 * (k : ℝ) * lam / 5) := by
    rw [one_div_mul_eq_div, ← Real.sqrt_div (by positivity), one_div (Real.sqrt _), ← Real.sqrt_inv]
    congr 1
    have hpi_ne : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
    field_simp [hpi_ne]
  have hterm2 : 1 / Real.sqrt (2 * Real.pi) * (8 * lam * Real.sqrt (Real.pi / (1 / 4))) ≤ 16 * lam := by
    have h1 : Real.sqrt (Real.pi / (1 / 4)) = 2 * Real.sqrt Real.pi := by
      have : Real.pi / (1 / 4 : ℝ) = 4 * Real.pi := by ring
      rw [this, Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by norm_num]
    rw [h1, Real.sqrt_mul (by norm_num)]
    have hsqrt2 : 1 ≤ Real.sqrt 2 := by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    have hsqrt_pi_ne : Real.sqrt Real.pi ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr Real.pi_pos)
    have hsimp : 1 / (Real.sqrt 2 * Real.sqrt Real.pi) * (8 * lam * (2 * Real.sqrt Real.pi)) =
        16 * lam / Real.sqrt 2 := by
      field_simp [hsqrt_pi_ne]
      ring
    rw [hsimp]
    exact div_le_self (by linarith) hsqrt2
  calc (1 / Real.sqrt (2 * Real.pi)) *
        (∫ t : ℝ, Complex.exp (-(t : ℂ) ^ 2 / 2) * (φ (t * s)) ^ k).re
      ≤ (1 / Real.sqrt (2 * Real.pi)) *
          (Real.sqrt (Real.pi / (1 / 2 + (k : ℝ) * lam / 5)) +
            8 * lam * Real.sqrt (Real.pi / (1 / 4))) := hdiv
    _ = 1 / Real.sqrt (2 * Real.pi) * Real.sqrt (Real.pi / (1 / 2 + (k : ℝ) * lam / 5)) +
          1 / Real.sqrt (2 * Real.pi) * (8 * lam * Real.sqrt (Real.pi / (1 / 4))) := by ring
    _ ≤ 1 / Real.sqrt (1 + 2 * (k : ℝ) * lam / 5) + 16 * lam := by linarith

/-! #### Small-Ball and Odd-Polynomial Density Lower Bound for `B = {x | fCos a x > Q}` -/

private lemma small_ball_fCos_le {p k K₀ M₁ : ℕ} [Fact p.Prime]
    (a : Fin k → ZMod p) (ha : IsKIndep K₀ a)
    (hk : 1 ≤ k) (hM₁_pos : 1 ≤ M₁) (hM₁_deg : 2 * M₁ ≤ K₀)
    {Q : ℝ} (hQ_nonneg : 0 ≤ Q) (hQ_small : (M₁ : ℝ) * Q ^ 2 / (k : ℝ) ^ 2 ≤ 1 / 2) :
    ((Finset.univ.filter fun x : ZMod p => |fCos a x| ≤ Q).card : ℝ) / (p : ℝ) ≤
      2 * (1 / Real.sqrt (1 + 2 * (M₁ : ℝ) / (5 * (k : ℝ))) + 16 * (M₁ : ℝ) / (k : ℝ) ^ 2) := by
  classical
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  let R₀ : ℕ := K₀ + 2
  have hR₀ : 2 ≤ R₀ := by omega
  have hKR : K₀ < 2 * R₀ := by omega
  have : NeZero (2 * R₀) := ⟨by omega⟩
  -- Polynomial P₁(t) = (1 - t^2 / k^2)^M₁
  let P₁ : Polynomial ℝ := (1 - Polynomial.C (1 / (k : ℝ) ^ 2) * Polynomial.X ^ 2) ^ M₁
  have hP₁_eval : ∀ t : ℝ, P₁.eval t = (1 - t ^ 2 / (k : ℝ) ^ 2) ^ M₁ := by
    intro t; simp [P₁, div_eq_inv_mul]
  have hP₁_deg : P₁.natDegree ≤ K₀ := by
    have h1 : (1 - Polynomial.C (1 / (k : ℝ) ^ 2) * Polynomial.X ^ 2 : Polynomial ℝ).natDegree ≤ 2 := by
      refine (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) ?_)
      refine (Polynomial.natDegree_mul_le).trans ?_
      simp
    calc P₁.natDegree ≤ M₁ * (1 - Polynomial.C (1 / (k : ℝ) ^ 2) * Polynomial.X ^ 2).natDegree :=
          Polynomial.natDegree_pow_le
      _ ≤ M₁ * 2 := Nat.mul_le_mul_left M₁ h1
      _ ≤ K₀ := by omega
  -- Lower bound on P₁(fCos a x)
  have hP₁_nonneg : ∀ x : ZMod p, 0 ≤ P₁.eval (fCos a x) := by
    intro x
    rw [hP₁_eval]
    refine pow_nonneg ?_ M₁
    have habs := abs_fCos_le a x
    have hsq : (fCos a x) ^ 2 ≤ (k : ℝ) ^ 2 := by
      have : |fCos a x| ^ 2 ≤ (k : ℝ) ^ 2 := by nlinarith [abs_nonneg (fCos a x)]
      rwa [sq_abs] at this
    rw [sub_nonneg, div_le_one (by positivity)]
    exact hsq
  have hP₁_ge_half : ∀ x : ZMod p, |fCos a x| ≤ Q → (1 / 2 : ℝ) ≤ P₁.eval (fCos a x) := by
    intro x hx
    rw [hP₁_eval]
    have hsq : (fCos a x) ^ 2 ≤ Q ^ 2 := by
      have : |fCos a x| ^ 2 ≤ Q ^ 2 := by nlinarith [abs_nonneg (fCos a x)]
      rwa [sq_abs] at this
    have hu_le : (fCos a x) ^ 2 / (k : ℝ) ^ 2 ≤ 1 / 2 := by
      have h1 : (fCos a x) ^ 2 / (k : ℝ) ^ 2 ≤ Q ^ 2 / (k : ℝ) ^ 2 :=
        div_le_div_of_nonneg_right hsq (by positivity)
      have h2 : Q ^ 2 / (k : ℝ) ^ 2 ≤ (M₁ : ℝ) * Q ^ 2 / (k : ℝ) ^ 2 := by
        have hM1 : (1 : ℝ) ≤ (M₁ : ℝ) := by exact_mod_cast hM₁_pos
        rw [div_le_div_iff_of_pos_right (by positivity)]
        nlinarith [sq_nonneg Q]
      linarith
    -- Bernoulli: 1 - M₁ * u ≤ (1 - u)^M₁ for 0 ≤ u ≤ 1
    have hbern : 1 - (M₁ : ℝ) * ((fCos a x) ^ 2 / (k : ℝ) ^ 2) ≤
        (1 - (fCos a x) ^ 2 / (k : ℝ) ^ 2) ^ M₁ := by
      have hge : (-2 : ℝ) ≤ -((fCos a x) ^ 2 / (k : ℝ) ^ 2) := by linarith
      have := one_add_mul_le_pow hge M₁
      simpa [sub_eq_add_neg] using this
    have hMu : (M₁ : ℝ) * ((fCos a x) ^ 2 / (k : ℝ) ^ 2) ≤ 1 / 2 := by
      calc (M₁ : ℝ) * ((fCos a x) ^ 2 / (k : ℝ) ^ 2)
          ≤ (M₁ : ℝ) * (Q ^ 2 / (k : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hsq (by positivity)) (by positivity)
        _ = (M₁ : ℝ) * Q ^ 2 / (k : ℝ) ^ 2 := by ring
        _ ≤ 1 / 2 := hQ_small
    linarith
  -- Markov inequality
  have hmarkov : (1 / 2 : ℝ) * ((Finset.univ.filter fun x : ZMod p => |fCos a x| ≤ Q).card : ℝ) / (p : ℝ) ≤
      (∑ x : ZMod p, P₁.eval (fCos a x)) / (p : ℝ) := by
    rw [div_le_div_iff_of_pos_right hp_pos]
    calc (1 / 2 : ℝ) * ((Finset.univ.filter fun x : ZMod p => |fCos a x| ≤ Q).card : ℝ)
        = ∑ _x ∈ Finset.univ.filter (fun x : ZMod p => |fCos a x| ≤ Q), (1 / 2 : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ x ∈ Finset.univ.filter (fun x : ZMod p => |fCos a x| ≤ Q), P₁.eval (fCos a x) :=
            Finset.sum_le_sum fun x hx => hP₁_ge_half x (Finset.mem_filter.mp hx).2
      _ ≤ ∑ x : ZMod p, P₁.eval (fCos a x) :=
            Finset.sum_le_univ_sum_of_nonneg hP₁_nonneg
  -- Transfer to ZCos and bound (1 - z^2/k^2)^M₁ ≤ exp(-(M₁/k^2) z^2)
  rw [avg_poly_fCos_eq_avg_poly_ZCos a ha hKR P₁ hP₁_deg] at hmarkov
  set lam : ℝ := (M₁ : ℝ) / (k : ℝ) ^ 2
  have hlam : 0 < lam := by positivity
  have hZ_le : (∑ ω : Fin k → ZMod (2 * R₀), P₁.eval (ZCos ω)) / (((2 * R₀ : ℕ) : ℝ) ^ k) ≤
      (∑ ω : Fin k → ZMod (2 * R₀), Real.exp (-lam * (ZCos ω) ^ 2)) / (((2 * R₀ : ℕ) : ℝ) ^ k) := by
    refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun ω _ => ?_) (by positivity)
    rw [hP₁_eval]
    have habsZ : |ZCos ω| ≤ (k : ℝ) := by
      unfold ZCos
      calc |∑ j : Fin k, cosMod (2 * R₀) (ω j)|
          ≤ ∑ j : Fin k, |cosMod (2 * R₀) (ω j)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j : Fin k, (1 : ℝ) := Finset.sum_le_sum fun j _ => Real.abs_cos_le_one _
        _ = (k : ℝ) := by simp
    have hnonneg : 0 ≤ 1 - (ZCos ω) ^ 2 / (k : ℝ) ^ 2 := by
      have hsq : (ZCos ω) ^ 2 ≤ (k : ℝ) ^ 2 := by
        have : |ZCos ω| ^ 2 ≤ (k : ℝ) ^ 2 := by nlinarith [abs_nonneg (ZCos ω)]
        rwa [sq_abs] at this
      rw [sub_nonneg, div_le_one (by positivity)]; exact hsq
    calc (1 - (ZCos ω) ^ 2 / (k : ℝ) ^ 2) ^ M₁
        ≤ (Real.exp (-((ZCos ω) ^ 2 / (k : ℝ) ^ 2))) ^ M₁ := by
          refine pow_le_pow_left₀ hnonneg ?_ M₁
          linarith [Real.add_one_le_exp (-((ZCos ω) ^ 2 / (k : ℝ) ^ 2))]
      _ = Real.exp ((M₁ : ℝ) * (-((ZCos ω) ^ 2 / (k : ℝ) ^ 2))) := by rw [← Real.exp_nat_mul]
      _ = Real.exp (-lam * (ZCos ω) ^ 2) := by congr 1; simp [lam]; ring
  have hgauss := avg_exp_neg_sq_ZCos_le (k := k) hR₀ hlam
  have hklam : 2 * (k : ℝ) * lam / 5 = 2 * (M₁ : ℝ) / (5 * (k : ℝ)) := by
    simp only [lam]; field_simp [ne_of_gt hk_pos]
  have h16lam : 16 * lam = 16 * (M₁ : ℝ) / (k : ℝ) ^ 2 := by
    simp only [lam]; ring
  rw [hklam, h16lam] at hgauss
  rw [mul_div_assoc] at hmarkov
  linarith

private noncomputable def oddPoly (M₂ : ℕ) : Polynomial ℝ :=
  ∑ r ∈ Finset.range (M₂ + 1),
    Polynomial.C (((-1 : ℝ) ^ r * (Nat.choose M₂ r : ℝ)) / (2 * (r : ℝ) + 1)) *
      Polynomial.X ^ (2 * r + 1)

private lemma oddPoly_natDegree_le (M₂ : ℕ) : (oddPoly M₂).natDegree ≤ 2 * M₂ + 1 := by
  unfold oddPoly
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun r hr => ?_
  rw [Finset.mem_range] at hr
  refine (Polynomial.natDegree_mul_le).trans ?_
  simp only [Polynomial.natDegree_C, zero_add, Polynomial.natDegree_X_pow]
  omega

private lemma oddPoly_eval_eq_sum (M₂ : ℕ) (u : ℝ) :
    (oddPoly M₂).eval u =
      ∑ r ∈ Finset.range (M₂ + 1),
        ((-1 : ℝ) ^ r * (Nat.choose M₂ r : ℝ)) / (2 * (r : ℝ) + 1) * u ^ (2 * r + 1) := by
  unfold oddPoly
  change (Polynomial.evalRingHom u) (∑ r ∈ Finset.range (M₂ + 1), _) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun r _ => by simp

private lemma oddPoly_eval_neg (M₂ : ℕ) (t : ℝ) :
    (oddPoly M₂).eval (-t) = -(oddPoly M₂).eval t := by
  rw [oddPoly_eval_eq_sum, oddPoly_eval_eq_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Odd.neg_pow ⟨r, rfl⟩]
  ring

private lemma oddPoly_hasDerivAt (M₂ : ℕ) (t : ℝ) :
    HasDerivAt (fun u => (oddPoly M₂).eval u) ((1 - t ^ 2) ^ M₂) t := by
  have hsum : (fun u => (oddPoly M₂).eval u) =
      fun u => ∑ r ∈ Finset.range (M₂ + 1),
        ((-1 : ℝ) ^ r * (Nat.choose M₂ r : ℝ)) / (2 * (r : ℝ) + 1) * u ^ (2 * r + 1) := by
    ext u; exact oddPoly_eval_eq_sum M₂ u
  rw [hsum]
  have hderiv : HasDerivAt
      (fun u => ∑ r ∈ Finset.range (M₂ + 1),
        ((-1 : ℝ) ^ r * (Nat.choose M₂ r : ℝ)) / (2 * (r : ℝ) + 1) * u ^ (2 * r + 1))
      (∑ r ∈ Finset.range (M₂ + 1),
        ((-1 : ℝ) ^ r * (Nat.choose M₂ r : ℝ)) * t ^ (2 * r)) t := by
    refine HasDerivAt.fun_sum fun r _ => ?_
    have hpow : HasDerivAt (fun u : ℝ => u ^ (2 * r + 1)) ((2 * (r : ℝ) + 1) * t ^ (2 * r)) t := by
      simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using hasDerivAt_pow (2 * r + 1) t
    have hmul := hpow.const_mul (((-1 : ℝ) ^ r * (Nat.choose M₂ r : ℝ)) / (2 * (r : ℝ) + 1))
    convert hmul using 1
    have hne : (2 * (r : ℝ) + 1) ≠ 0 := by positivity
    field_simp [hne]
  convert hderiv using 1
  have hbin : (1 - t ^ 2) ^ M₂ = (-(t ^ 2) + 1) ^ M₂ := by ring
  rw [hbin, add_pow]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [one_pow, mul_one, neg_eq_neg_one_mul, mul_pow, ← pow_mul, mul_comm 2 r]
  ring

private lemma oddPoly_eval_eq_integral (M₂ : ℕ) (t : ℝ) :
    (oddPoly M₂).eval t = ∫ u in (0 : ℝ)..t, (1 - u ^ 2) ^ M₂ := by
  have h0 : (oddPoly M₂).eval 0 = 0 := by
    rw [oddPoly_eval_eq_sum]
    simp
  have hcont : Continuous (fun u : ℝ => (1 - u ^ 2) ^ M₂) := by fun_prop
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t)
    (f := fun u => (oddPoly M₂).eval u) (f' := fun u => (1 - u ^ 2) ^ M₂)
    (fun u _ => oddPoly_hasDerivAt M₂ u) (hcont.intervalIntegrable 0 t)
  linarith

private lemma card_B_ge {p k K₀ M₁ M₂ : ℕ} [Fact p.Prime]
    (a : Fin k → ZMod p) (ha : IsKIndep K₀ a)
    (hk : 1 ≤ k) (hM₁_pos : 1 ≤ M₁) (hM₁_deg : 2 * M₁ ≤ K₀) (hM₂_deg : 2 * M₂ + 1 ≤ K₀)
    {Q γ : ℝ} (hQ_pos : 0 < Q) (hQ_le : Q ≤ (k : ℝ))
    (hQ_small : (M₁ : ℝ) * Q ^ 2 / (k : ℝ) ^ 2 ≤ 1 / 2)
    (hSB : 2 * (1 / Real.sqrt (1 + 2 * (M₁ : ℝ) / (5 * (k : ℝ))) + 16 * (M₁ : ℝ) / (k : ℝ) ^ 2) ≤ γ)
    (hTail : 4 * ((M₂ : ℝ) + 1) * Real.exp (-(M₂ : ℝ) * (Q / (k : ℝ)) ^ 2) ≤ γ) :
    ((1 / 2 - 2 * γ) * (p : ℝ)) ≤
      ((Finset.univ.filter fun x : ZMod p => Q < fCos a x).card : ℝ) := by
  classical
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  let R₀ : ℕ := K₀ + 2
  have hR₀_pos : 0 < R₀ := by omega
  have hKR : K₀ < 2 * R₀ := by omega
  have : NeZero (2 * R₀) := ⟨by omega⟩
  -- Compose oddPoly M₂ with t ↦ t / k
  let P₂ : Polynomial ℝ := (oddPoly M₂).comp (Polynomial.C (1 / (k : ℝ)) * Polynomial.X)
  have hP₂_eval : ∀ t : ℝ, P₂.eval t = (oddPoly M₂).eval (t / (k : ℝ)) := by
    intro t; simp [P₂, Polynomial.eval_comp, div_eq_inv_mul]
  have hP₂_deg : P₂.natDegree ≤ K₀ := by
    calc P₂.natDegree ≤ (oddPoly M₂).natDegree * (Polynomial.C (1 / (k : ℝ)) * Polynomial.X).natDegree :=
          Polynomial.natDegree_comp_le
      _ ≤ (2 * M₂ + 1) * 1 := by
          refine Nat.mul_le_mul (oddPoly_natDegree_le M₂) ?_
          refine (Polynomial.natDegree_mul_le).trans ?_; simp
      _ ≤ K₀ := by omega
  have hP₂_odd : ∀ t : ℝ, P₂.eval (-t) = -P₂.eval t := by
    intro t; rw [hP₂_eval, hP₂_eval, neg_div, oddPoly_eval_neg]
  have hsum_P₂ : ∑ x : ZMod p, P₂.eval (fCos a x) = 0 := by
    have heq := avg_poly_fCos_eq_avg_poly_ZCos (R := 2 * R₀) a ha hKR P₂ hP₂_deg
    rw [sum_ZCos_odd_poly_eq_zero hR₀_pos P₂ hP₂_odd, zero_div] at heq
    exact (div_eq_zero_iff.mp heq).resolve_right (ne_of_gt hp_pos)
  -- Bounds on oddPoly M₂ on [-1, 1]
  set c : ℝ := (oddPoly M₂).eval 1
  have hc_ge : 1 / (4 * ((M₂ : ℝ) + 1)) ≤ c := by
    rw [show c = ∫ u in (0 : ℝ)..1, (1 - u ^ 2) ^ M₂ from oddPoly_eval_eq_integral M₂ 1]
    set h : ℝ := 1 / (2 * ((M₂ : ℝ) + 1))
    have hh_pos : 0 < h := by positivity
    have hh_le1 : h ≤ 1 := by
      simp only [h]
      rw [div_le_one (by positivity)]
      linarith
    have hcont : Continuous (fun u : ℝ => (1 - u ^ 2) ^ M₂) := by fun_prop
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (b := h) (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)]
    have hpart2 : 0 ≤ ∫ u in h..1, (1 - u ^ 2) ^ M₂ := by
      refine intervalIntegral.integral_nonneg hh_le1 fun u hu => ?_
      refine pow_nonneg ?_ M₂
      have hu0 : 0 ≤ u := le_trans (le_of_lt hh_pos) hu.1
      nlinarith [hu.2]
    have hpart1 : (1 / 2 : ℝ) * h ≤ ∫ u in (0 : ℝ)..h, (1 - u ^ 2) ^ M₂ := by
      calc (1 / 2 : ℝ) * h = ∫ _u in (0 : ℝ)..h, (1 / 2 : ℝ) := by simp [mul_comm]
        _ ≤ ∫ u in (0 : ℝ)..h, (1 - u ^ 2) ^ M₂ := by
            refine intervalIntegral.integral_mono_on (le_of_lt hh_pos)
              intervalIntegrable_const (hcont.intervalIntegrable 0 h) fun u hu => ?_
            have hu2 : u ^ 2 ≤ h := by
              have hu_le1 : u ≤ 1 := le_trans hu.2 hh_le1
              nlinarith [hu.1, hu.2]
            have hge : (-2 : ℝ) ≤ -(u ^ 2) := by nlinarith [hu.1, hu.2, hh_le1]
            have hbern : 1 - (M₂ : ℝ) * u ^ 2 ≤ (1 - u ^ 2) ^ M₂ := by
              simpa [sub_eq_add_neg] using one_add_mul_le_pow hge M₂
            have hMu : (M₂ : ℝ) * u ^ 2 ≤ 1 / 2 := by
              calc (M₂ : ℝ) * u ^ 2 ≤ (M₂ : ℝ) * h :=
                    mul_le_mul_of_nonneg_left hu2 (by positivity)
                _ = (M₂ : ℝ) / (2 * ((M₂ : ℝ) + 1)) := by
                    simp only [h]; rw [mul_one_div]
                _ ≤ 1 / 2 := by
                    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
                    linarith
            linarith
    have heq : (1 / 2 : ℝ) * h = 1 / (4 * ((M₂ : ℝ) + 1)) := by simp [h]; ring
    linarith
  have hc_pos : 0 < c := lt_of_lt_of_le (by positivity) hc_ge
  have hmono : ∀ u v : ℝ, -1 ≤ u → u ≤ v → v ≤ 1 →
      (oddPoly M₂).eval u ≤ (oddPoly M₂).eval v := by
    intro u v hu huv hv
    rw [oddPoly_eval_eq_integral, oddPoly_eval_eq_integral]
    have hcont : Continuous (fun w : ℝ => (1 - w ^ 2) ^ M₂) := by fun_prop
    have hadd := intervalIntegral.integral_add_adjacent_intervals (a := 0) (b := u) (c := v)
      (hcont.intervalIntegrable (μ := MeasureTheory.volume) 0 u)
      (hcont.intervalIntegrable (μ := MeasureTheory.volume) u v)
    have hnonneg : 0 ≤ ∫ w in u..v, (1 - w ^ 2) ^ M₂ := by
      refine intervalIntegral.integral_nonneg huv fun w hw => ?_
      refine pow_nonneg ?_ M₂
      have hw1 : -1 ≤ w := le_trans hu hw.1
      have hw2 : w ≤ 1 := le_trans hw.2 hv
      nlinarith
    linarith
  -- Tail bound: for t ∈ [Q/k, 1], c - oddPoly M₂ (t) ≤ exp(-M₂ (Q/k)^2)
  have htail_diff : ∀ t : ℝ, Q / (k : ℝ) ≤ t → t ≤ 1 →
      c - (oddPoly M₂).eval t ≤ Real.exp (-(M₂ : ℝ) * (Q / (k : ℝ)) ^ 2) := by
    intro t ht1 ht2
    rw [show c = ∫ u in (0 : ℝ)..1, (1 - u ^ 2) ^ M₂ from oddPoly_eval_eq_integral M₂ 1,
      oddPoly_eval_eq_integral M₂ t]
    have hcont : Continuous (fun u : ℝ => (1 - u ^ 2) ^ M₂) := by fun_prop
    have hadd := intervalIntegral.integral_add_adjacent_intervals (a := 0) (b := t) (c := 1)
      (hcont.intervalIntegrable (μ := MeasureTheory.volume) 0 t)
      (hcont.intervalIntegrable (μ := MeasureTheory.volume) t 1)
    rw [← hadd, add_sub_cancel_left]
    have hq_nonneg : 0 ≤ Q / (k : ℝ) := by positivity
    have hq_le1 : Q / (k : ℝ) ≤ 1 := (div_le_one hk_pos).mpr hQ_le
    calc ∫ u in t..1, (1 - u ^ 2) ^ M₂
        ≤ ∫ _u in t..1, (1 - (Q / (k : ℝ)) ^ 2) ^ M₂ := by
          refine intervalIntegral.integral_mono_on ht2
            (hcont.intervalIntegrable (μ := MeasureTheory.volume) t 1)
            intervalIntegrable_const fun u hu => ?_
          refine pow_le_pow_left₀ ?_ ?_ M₂
          · have : 0 ≤ u := le_trans (le_trans hq_nonneg ht1) hu.1
            nlinarith [hu.2]
          · have : Q / (k : ℝ) ≤ u := le_trans ht1 hu.1
            nlinarith
      _ = (1 - t) * (1 - (Q / (k : ℝ)) ^ 2) ^ M₂ := by simp
      _ ≤ 1 * (1 - (Q / (k : ℝ)) ^ 2) ^ M₂ := by
          refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (by nlinarith) M₂)
          linarith [le_trans hq_nonneg ht1]
      _ = (1 - (Q / (k : ℝ)) ^ 2) ^ M₂ := one_mul _
      _ ≤ (Real.exp (-(Q / (k : ℝ)) ^ 2)) ^ M₂ := by
          refine pow_le_pow_left₀ (by nlinarith) ?_ M₂
          linarith [Real.add_one_le_exp (-(Q / (k : ℝ)) ^ 2)]
      _ = Real.exp (-(M₂ : ℝ) * (Q / (k : ℝ)) ^ 2) := by
          rw [← Real.exp_nat_mul]; congr 1; ring
  -- Partition ZMod p into Bpos, Bmid, Bneg
  let Bpos : Finset (ZMod p) := Finset.univ.filter fun x => Q < fCos a x
  let Bmid : Finset (ZMod p) := Finset.univ.filter fun x => |fCos a x| ≤ Q
  let Bneg : Finset (ZMod p) := Finset.univ.filter fun x => fCos a x < -Q
  have hpart : (Bpos.card : ℝ) + (Bmid.card : ℝ) + (Bneg.card : ℝ) = (p : ℝ) := by
    have hdisj1 : Disjoint Bpos Bmid := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      have h1 := (Finset.mem_filter.mp hx1).2
      have h2 := (abs_le.mp (Finset.mem_filter.mp hx2).2).2
      linarith
    have hdisj2 : Disjoint (Bpos ∪ Bmid) Bneg := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      have h2 := (Finset.mem_filter.mp hx2).2
      rw [Finset.mem_union] at hx1
      rcases hx1 with h | h
      · have h1 := (Finset.mem_filter.mp h).2; linarith
      · have h1 := (abs_le.mp (Finset.mem_filter.mp h).2).1; linarith
    have hunion : (Bpos ∪ Bmid) ∪ Bneg = Finset.univ := by
      ext x; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true,
        Bpos, Bmid, Bneg, abs_le]
      by_cases h1 : Q < fCos a x
      · left; left; exact h1
      · by_cases h2 : fCos a x < -Q
        · right; exact h2
        · left; right; constructor <;> linarith
    have hcard : Bpos.card + Bmid.card + Bneg.card = p := by
      rw [← Finset.card_union_of_disjoint hdisj1, ← Finset.card_union_of_disjoint hdisj2, hunion,
        Finset.card_univ, ZMod.card]
    exact_mod_cast hcard
  -- Bound ∑ P₂(fCos a x) ≤ c * |Bpos| + c * |Bmid| - (c - err) * |Bneg|
  set err : ℝ := Real.exp (-(M₂ : ℝ) * (Q / (k : ℝ)) ^ 2)
  have herr_le : err ≤ γ * c := by
    have h1 : err / c ≤ γ := by
      calc err / c ≤ err / (1 / (4 * ((M₂ : ℝ) + 1))) :=
            div_le_div_of_nonneg_left (Real.exp_nonneg _) (by positivity) hc_ge
        _ = 4 * ((M₂ : ℝ) + 1) * err := by rw [div_div_eq_mul_div, div_one]; ring
        _ ≤ γ := hTail
    exact (div_le_iff₀ hc_pos).mp h1
  have hsum_ub : ∑ x : ZMod p, P₂.eval (fCos a x) ≤
      c * (Bpos.card : ℝ) + c * (Bmid.card : ℝ) - (c - err) * (Bneg.card : ℝ) := by
    have hsplit : ∑ x : ZMod p, P₂.eval (fCos a x) =
        ∑ x ∈ Bpos, P₂.eval (fCos a x) + ∑ x ∈ Bmid, P₂.eval (fCos a x) +
          ∑ x ∈ Bneg, P₂.eval (fCos a x) := by
      have hdisj1 : Disjoint Bpos Bmid := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        linarith [(Finset.mem_filter.mp hx1).2, (abs_le.mp (Finset.mem_filter.mp hx2).2).2]
      have hdisj2 : Disjoint (Bpos ∪ Bmid) Bneg := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        rw [Finset.mem_union] at hx1
        rcases hx1 with h | h
        · linarith [(Finset.mem_filter.mp h).2, (Finset.mem_filter.mp hx2).2]
        · linarith [(abs_le.mp (Finset.mem_filter.mp h).2).1, (Finset.mem_filter.mp hx2).2]
      have hunion : (Bpos ∪ Bmid) ∪ Bneg = Finset.univ := by
        ext x; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true,
          Bpos, Bmid, Bneg, abs_le]
        by_cases h1 : Q < fCos a x
        · left; left; exact h1
        · by_cases h2 : fCos a x < -Q
          · right; exact h2
          · left; right; constructor <;> linarith
      rw [← Finset.sum_union hdisj1, ← Finset.sum_union hdisj2, hunion]
    rw [hsplit]
    have hub_all : ∀ x : ZMod p, P₂.eval (fCos a x) ≤ c := by
      intro x
      rw [hP₂_eval]
      have habs := abs_fCos_le a x
      have h1 : -1 ≤ fCos a x / (k : ℝ) := by
        rw [le_div_iff₀ hk_pos]; linarith [(abs_le.mp habs).1]
      have h2 : fCos a x / (k : ℝ) ≤ 1 := by
        rw [div_le_iff₀ hk_pos]; linarith [(abs_le.mp habs).2]
      exact hmono _ 1 h1 h2 le_rfl
    have hub_neg : ∀ x ∈ Bneg, P₂.eval (fCos a x) ≤ -(c - err) := by
      intro x hx
      have hxlt : fCos a x < -Q := (Finset.mem_filter.mp hx).2
      have habs := abs_fCos_le a x
      have ht1 : Q / (k : ℝ) ≤ -(fCos a x) / (k : ℝ) :=
        div_le_div_of_nonneg_right (by linarith) (le_of_lt hk_pos)
      have ht2 : -(fCos a x) / (k : ℝ) ≤ 1 := by
        rw [div_le_iff₀ hk_pos]; linarith [(abs_le.mp habs).1]
      have hdiff := htail_diff (-(fCos a x) / (k : ℝ)) ht1 ht2
      have hev : P₂.eval (fCos a x) = -((oddPoly M₂).eval (-(fCos a x) / (k : ℝ))) := by
        rw [hP₂_eval, neg_div, oddPoly_eval_neg, neg_neg]
      linarith
    have h1 : ∑ x ∈ Bpos, P₂.eval (fCos a x) ≤ c * (Bpos.card : ℝ) := by
      calc ∑ x ∈ Bpos, P₂.eval (fCos a x) ≤ ∑ _x ∈ Bpos, c := Finset.sum_le_sum fun x _ => hub_all x
        _ = c * (Bpos.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    have h2 : ∑ x ∈ Bmid, P₂.eval (fCos a x) ≤ c * (Bmid.card : ℝ) := by
      calc ∑ x ∈ Bmid, P₂.eval (fCos a x) ≤ ∑ _x ∈ Bmid, c := Finset.sum_le_sum fun x _ => hub_all x
        _ = c * (Bmid.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    have h3 : ∑ x ∈ Bneg, P₂.eval (fCos a x) ≤ -(c - err) * (Bneg.card : ℝ) := by
      calc ∑ x ∈ Bneg, P₂.eval (fCos a x)
          ≤ ∑ _x ∈ Bneg, -(c - err) := Finset.sum_le_sum fun x hx => hub_neg x hx
        _ = -(c - err) * (Bneg.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    linarith
  rw [hsum_P₂] at hsum_ub
  -- Combine with small_ball_fCos_le: |Bmid| ≤ γ p
  have hBmid : (Bmid.card : ℝ) ≤ γ * (p : ℝ) := by
    have hsb := (small_ball_fCos_le a ha hk hM₁_pos hM₁_deg (le_of_lt hQ_pos) hQ_small).trans hSB
    exact (div_le_iff₀ hp_pos).mp hsb
  -- From 0 ≤ c (|Bpos| + |Bmid|) - (c - err) (p - |Bpos| - |Bmid|)
  --         = (2c - err)(|Bpos| + |Bmid|) - (c - err) p
  --         ≤ 2c (|Bpos| + |Bmid|) - (c - err) p:
  have herr_nonneg : 0 ≤ err := Real.exp_nonneg _
  have hcomb : (c - err) * (p : ℝ) ≤ 2 * c * ((Bpos.card : ℝ) + (Bmid.card : ℝ)) := by
    nlinarith [Nat.cast_nonneg (α := ℝ) Bpos.card, Nat.cast_nonneg (α := ℝ) Bmid.card]
  have hdivc : (1 - γ) * (p : ℝ) ≤ 2 * ((Bpos.card : ℝ) + (Bmid.card : ℝ)) := by
    have h1 : c * ((1 - γ) * (p : ℝ)) ≤ c * (2 * ((Bpos.card : ℝ) + (Bmid.card : ℝ))) := by
      nlinarith
    exact le_of_mul_le_mul_left h1 hc_pos
  linarith

/-! ### Section 4: Sumset Exclusion and Moment-Method AP Avoidance in `ZMod p` -/

private lemma cosMod_le_one {m : ℕ} (u : ZMod m) : cosMod m u ≤ 1 :=
  Real.cos_le_one _

private lemma neg_one_le_cosMod {m : ℕ} (u : ZMod m) : -1 ≤ cosMod m u :=
  Real.neg_one_le_cos _

private lemma cosMod_add_cosMod_le_sqrt {p : ℕ} [NeZero p] (u v : ZMod p) :
    cosMod p u + cosMod p v ≤ Real.sqrt (2 * (1 + cosMod p (u + v))) := by
  have h1 : cosMod p u + cosMod p v = (eMod p (-v) * (1 + eMod p (u + v))).re := by
    rw [mul_add, mul_one, ← eMod_add, show -v + (u + v) = u by ring, Complex.add_re,
      ← cosMod_eq_eMod_re, ← cosMod_eq_eMod_re, cosMod_neg, add_comm]
  have hle : (eMod p (-v) * (1 + eMod p (u + v))).re ≤ ‖1 + eMod p (u + v)‖ := by
    calc (eMod p (-v) * (1 + eMod p (u + v))).re
        ≤ ‖eMod p (-v) * (1 + eMod p (u + v))‖ := Complex.re_le_norm _
      _ = ‖eMod p (-v)‖ * ‖1 + eMod p (u + v)‖ := norm_mul _ _
      _ = 1 * ‖1 + eMod p (u + v)‖ := by rw [eMod_norm]
      _ = ‖1 + eMod p (u + v)‖ := one_mul _
  have hnorm_sq : ‖1 + eMod p (u + v)‖ ^ 2 = 2 * (1 + cosMod p (u + v)) := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    have hns : (eMod p (u + v)).re * (eMod p (u + v)).re +
        (eMod p (u + v)).im * (eMod p (u + v)).im = 1 := by
      have := Complex.normSq_eq_norm_sq (eMod p (u + v))
      rw [eMod_norm, one_pow, Complex.normSq_apply] at this
      exact this
    simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, zero_add,
      cosMod_eq_eMod_re]
    linarith
  have hnorm_eq : ‖1 + eMod p (u + v)‖ = Real.sqrt (2 * (1 + cosMod p (u + v))) := by
    rw [← hnorm_sq, Real.sqrt_sq (norm_nonneg _)]
  linarith

private lemma not_mem_B_add_B_of_gJ_ge {p k m : ℕ} [NeZero p]
    (a : Fin k → ZMod p) (J : Finset (Fin k)) (hJ : k - m ≤ J.card)
    {Q δ : ℝ} (hδ_pos : 0 < δ) (hQm : 2 * (m : ℝ) + δ * Real.sqrt (k : ℝ) ≤ 2 * Q)
    (h : ZMod p) (hg : 2 * (J.card : ℝ) - δ ^ 2 / 2 ≤ ∑ j ∈ J, (1 - cosMod p (a j * h))) :
    ¬ ∃ x y : ZMod p, Q < fCos a x ∧ Q < fCos a y ∧ x + y = h := by
  rintro ⟨x, y, hx, hy, rfl⟩
  have hsum_add : fCos a x + fCos a y =
      ∑ j ∈ J, (cosMod p (a j * x) + cosMod p (a j * y)) +
        ∑ j ∈ Finset.univ \ J, (cosMod p (a j * x) + cosMod p (a j * y)) := by
    unfold fCos
    rw [← Finset.sum_add_distrib]
    have hdisj : Disjoint J (Finset.univ \ J) := Finset.disjoint_sdiff
    have hunion : J ∪ (Finset.univ \ J) = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ J)
    rw [← Finset.sum_union hdisj, hunion]
  have hpart_out : ∑ j ∈ Finset.univ \ J, (cosMod p (a j * x) + cosMod p (a j * y)) ≤ 2 * (m : ℝ) := by
    have hle2 : ∑ j ∈ Finset.univ \ J, (cosMod p (a j * x) + cosMod p (a j * y)) ≤
        ∑ _j ∈ Finset.univ \ J, (2 : ℝ) := by
      refine Finset.sum_le_sum fun j _ => ?_
      have h1 : cosMod p (a j * x) ≤ 1 := Real.cos_le_one _
      have h2 : cosMod p (a j * y) ≤ 1 := Real.cos_le_one _
      linarith
    have hcard : (Finset.univ \ J).card ≤ m := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
      omega
    have hcardR : ((Finset.univ \ J).card : ℝ) ≤ (m : ℝ) := by exact_mod_cast hcard
    rw [Finset.sum_const, nsmul_eq_mul] at hle2
    linarith
  have hpart_in : ∑ j ∈ J, (cosMod p (a j * x) + cosMod p (a j * y)) ≤ δ * Real.sqrt (k : ℝ) := by
    have hle_sqrt : ∑ j ∈ J, (cosMod p (a j * x) + cosMod p (a j * y)) ≤
        ∑ j ∈ J, Real.sqrt (2 * (1 + cosMod p (a j * (x + y)))) := by
      refine Finset.sum_le_sum fun j _ => ?_
      have hmul : a j * x + a j * y = a j * (x + y) := by ring
      rw [← hmul]
      exact cosMod_add_cosMod_le_sqrt (a j * x) (a j * y)
    have hsum_plus : ∑ j ∈ J, (2 * (1 + cosMod p (a j * (x + y)))) ≤ δ ^ 2 := by
      have h1 : ∑ j ∈ J, (1 + cosMod p (a j * (x + y))) +
          ∑ j ∈ J, (1 - cosMod p (a j * (x + y))) = 2 * (J.card : ℝ) := by
        rw [← Finset.sum_add_distrib]
        have : ∀ j ∈ J, (1 + cosMod p (a j * (x + y))) + (1 - cosMod p (a j * (x + y))) = (2 : ℝ) := by
          intro j _; ring
        rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, mul_comm]
      rw [← Finset.mul_sum]
      linarith
    have hcs : (∑ j ∈ J, Real.sqrt (2 * (1 + cosMod p (a j * (x + y))))) ^ 2 ≤
        (J.card : ℝ) * ∑ j ∈ J, (2 * (1 + cosMod p (a j * (x + y)))) := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq J (fun _ => (1 : ℝ))
        (fun j => Real.sqrt (2 * (1 + cosMod p (a j * (x + y)))))
      have hsq : ∀ j ∈ J, (Real.sqrt (2 * (1 + cosMod p (a j * (x + y))))) ^ 2 =
          2 * (1 + cosMod p (a j * (x + y))) := by
        intro j _
        refine Real.sq_sqrt ?_
        linarith [neg_one_le_cosMod (a j * (x + y))]
      have hsum_sq : ∑ j ∈ J, (Real.sqrt (2 * (1 + cosMod p (a j * (x + y))))) ^ 2 =
          ∑ j ∈ J, (2 * (1 + cosMod p (a j * (x + y)))) := Finset.sum_congr rfl hsq
      rw [hsum_sq] at h
      simpa using h
    have hJle : (J.card : ℝ) ≤ (k : ℝ) := by
      exact_mod_cast (Finset.card_le_univ J).trans (by rw [Fintype.card_fin])
    have hsq_le : (∑ j ∈ J, Real.sqrt (2 * (1 + cosMod p (a j * (x + y))))) ^ 2 ≤
        (δ * Real.sqrt (k : ℝ)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg k)]
      have hnonneg : 0 ≤ ∑ j ∈ J, (2 * (1 + cosMod p (a j * (x + y)))) := by
        refine Finset.sum_nonneg fun j _ => ?_
        linarith [neg_one_le_cosMod (a j * (x + y))]
      nlinarith
    have hsqrt_le : ∑ j ∈ J, Real.sqrt (2 * (1 + cosMod p (a j * (x + y)))) ≤ δ * Real.sqrt (k : ℝ) := by
      have h1 : 0 ≤ ∑ j ∈ J, Real.sqrt (2 * (1 + cosMod p (a j * (x + y)))) :=
        Finset.sum_nonneg fun j _ => Real.sqrt_nonneg _
      have h2 : 0 ≤ δ * Real.sqrt (k : ℝ) := by positivity
      nlinarith
    linarith
  linarith

/-! #### Lower bound on the zero-frequency moment `M₀` via finite `(ZMod R)^J` -/

private lemma lower_bound_zero_moment {k₀ ℓ : ℕ} (hk₀ : 1 ≤ k₀) {η : ℝ}
    (hη_pos : 0 < η) (hη_le : η ≤ 1 / 2) :
    ∃ (R₀ : ℕ) (_ : NeZero (2 * R₀)), 2 * ℓ + 1 ≤ R₀ ∧
      (Real.sqrt η / 5) ^ k₀ * (2 * (k₀ : ℝ) * (1 - η / 2)) ^ (2 * ℓ) ≤
        (∑ ω : Fin k₀ → ZMod (2 * R₀), (∑ j : Fin k₀, (1 - cosMod (2 * R₀) (ω j))) ^ (2 * ℓ)) /
          (((2 * R₀ : ℕ) : ℝ) ^ k₀) := by
  classical
  -- Choose R₀ large enough that √(2η) * (2R₀) / (2π) ≥ 2
  set R₀ : ℕ := max (2 * ℓ + 1) (Nat.ceil (2 * Real.pi / Real.sqrt (2 * η)) + 1)
  have hR₀_ge : 2 * ℓ + 1 ≤ R₀ := le_max_left _ _
  have hR₀_pos : 0 < R₀ := by omega
  set R : ℕ := 2 * R₀
  have : NeZero R := ⟨by omega⟩
  set rmax : ℕ := Nat.floor (Real.sqrt (2 * η) * (R : ℝ) / (2 * Real.pi))
  have hR_large : 2 ≤ Real.sqrt (2 * η) * (R : ℝ) / (2 * Real.pi) := by
    have h1 : (Nat.ceil (2 * Real.pi / Real.sqrt (2 * η)) : ℝ) + 1 ≤ (R₀ : ℝ) := by
      exact_mod_cast le_max_right (2 * ℓ + 1) (Nat.ceil (2 * Real.pi / Real.sqrt (2 * η)) + 1)
    have h2 : 2 * Real.pi / Real.sqrt (2 * η) ≤ (R₀ : ℝ) :=
      (Nat.le_ceil _).trans (by linarith)
    have hsqrt_pos : 0 < Real.sqrt (2 * η) := Real.sqrt_pos.mpr (by linarith)
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    have hR_eq : (R : ℝ) = 2 * (R₀ : ℝ) := by simp [R]
    rw [hR_eq, le_div_iff₀ (by positivity)]
    have h2' := (div_le_iff₀ hsqrt_pos).mp h2
    linarith
  have hrmax_lt : rmax < R₀ := by
    have h1 : (rmax : ℝ) ≤ Real.sqrt (2 * η) * (R : ℝ) / (2 * Real.pi) :=
      Nat.floor_le (by positivity)
    have hsqrt_le : Real.sqrt (2 * η) ≤ 1 := by
      rw [Real.sqrt_le_one]; linarith
    have hR_eq : (R : ℝ) = 2 * (R₀ : ℝ) := by simp [R]
    have hlt : (rmax : ℝ) < (R₀ : ℝ) := by
      calc (rmax : ℝ) ≤ Real.sqrt (2 * η) * (2 * (R₀ : ℝ)) / (2 * Real.pi) := by rw [← hR_eq]; exact h1
        _ ≤ 1 * (2 * (R₀ : ℝ)) / (2 * Real.pi) := by
            refine div_le_div_of_nonneg_right ?_ (by positivity)
            nlinarith [Nat.cast_nonneg (α := ℝ) R₀]
        _ = (R₀ : ℝ) / Real.pi := by field_simp [ne_of_gt Real.pi_pos]
        _ < (R₀ : ℝ) := by
            rw [div_lt_iff₀ Real.pi_pos]
            have hR0_posR : (0 : ℝ) < (R₀ : ℝ) := Nat.cast_pos.mpr hR₀_pos
            nlinarith [Real.pi_gt_three]
    exact_mod_cast hlt
  -- Arc S ⊆ ZMod R of elements R₀ + r with |r| ≤ rmax (represented as R₀ - rmax .. R₀ + rmax)
  let S : Finset (ZMod R) :=
    (Finset.Icc (R₀ - rmax) (R₀ + rmax)).image (fun n : ℕ => (n : ZMod R))
  have hS_card : (S.card : ℝ) = (2 * (rmax : ℝ) + 1) := by
    have hinj : Set.InjOn (fun n : ℕ => (n : ZMod R)) (Finset.Icc (R₀ - rmax) (R₀ + rmax) : Set ℕ) := by
      intro a ha b hb hab
      rw [Finset.mem_coe, Finset.mem_Icc] at ha hb
      have ha_lt : a < R := by omega
      have hb_lt : b < R := by omega
      have h1 := congr_arg ZMod.val hab
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt ha_lt, Nat.mod_eq_of_lt hb_lt] at h1
      exact h1
    rw [Finset.card_image_of_injOn hinj, Nat.card_Icc]
    have hsub : R₀ + rmax + 1 - (R₀ - rmax) = 2 * rmax + 1 := by omega
    rw [hsub]; push_cast; ring
  have hS_frac : Real.sqrt η / 5 ≤ (S.card : ℝ) / (R : ℝ) := by
    rw [hS_card]
    have hfl : Real.sqrt (2 * η) * (R : ℝ) / (2 * Real.pi) < (rmax : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    have h1 : Real.sqrt (2 * η) * (R : ℝ) / (2 * Real.pi) ≤ 2 * (rmax : ℝ) + 1 := by
      have : (1 : ℝ) ≤ (rmax : ℝ) := by
        have : 2 ≤ rmax := Nat.le_floor hR_large
        exact_mod_cast (by omega : 1 ≤ rmax)
      linarith
    have hsqrt2 : Real.sqrt (2 * η) = Real.sqrt 2 * Real.sqrt η := Real.sqrt_mul (by norm_num) η
    have hRpos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [div_le_div_iff₀ (by norm_num) hRpos]
    have hpi : Real.pi < 3.15 := Real.pi_lt_d2
    have hsqrt2_gt : 1.4 ≤ Real.sqrt 2 := by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    have hcoef : (1 : ℝ) / 5 ≤ Real.sqrt 2 / (2 * Real.pi) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      nlinarith
    have hmul : (Real.sqrt η / 5) * (R : ℝ) ≤ Real.sqrt (2 * η) * (R : ℝ) / (2 * Real.pi) := by
      have : Real.sqrt (2 * η) * (R : ℝ) / (2 * Real.pi) =
          (Real.sqrt 2 / (2 * Real.pi)) * (Real.sqrt η * (R : ℝ)) := by
        rw [hsqrt2]; ring
      rw [this]
      nlinarith [Real.sqrt_nonneg η, hRpos]
    linarith
  -- For u ∈ S, 1 - cosMod R u ≥ 2 - η
  have hS_val : ∀ u ∈ S, 2 - η ≤ 1 - cosMod R u := by
    intro u hu
    rcases Finset.mem_image.mp hu with ⟨n, hn, rfl⟩
    rw [Finset.mem_Icc] at hn
    -- Write (n : ZMod R) = (r : ZMod R) + R₀ where r = n - R₀ (in ℤ)
    let r : ℤ := (n : ℤ) - (R₀ : ℤ)
    have hr_abs : |r| ≤ (rmax : ℤ) := by
      rw [abs_le]; constructor <;> omega
    have hcos_eq : cosMod R (n : ZMod R) = -Real.cos (2 * Real.pi * (r : ℝ) / (R : ℝ)) := by
      have harg_eq : (n : ZMod R) = ((r : ZMod R) + (R₀ : ZMod R)) := by
        simp only [r, Int.cast_sub, Int.cast_natCast, sub_add_cancel]
      rw [harg_eq, cosMod_add_half hR₀_pos]
      congr 1
      -- Show cosMod R (r : ZMod R) = Real.cos (2 * π * r / R)
      by_cases hr0 : 0 ≤ r
      · set r' : ℕ := r.toNat
        have hr'_eq : (r' : ℤ) = r := Int.toNat_of_nonneg hr0
        have hr'_lt : r' < 2 * R₀ := by omega
        rw [← hr'_eq]
        unfold cosMod
        simp only [Int.cast_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hr'_lt]
        rfl
      · push Not at hr0
        set r' : ℕ := (-r).toNat
        have hr'_eq : (r' : ℤ) = -r := Int.toNat_of_nonneg (by omega)
        have hr'_lt : r' < R := by omega
        have hcast : (r : ZMod R) = -(r' : ZMod R) := by
          have : r = -(r' : ℤ) := by omega
          rw [this, Int.cast_neg, Int.cast_natCast]
        rw [hcast, cosMod_neg]
        unfold cosMod
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt hr'_lt]
        have hrR : (r : ℝ) = -(r' : ℝ) := by exact_mod_cast (by omega : r = -(r' : ℤ))
        rw [hrR, mul_neg, neg_div, Real.cos_neg]
    rw [hcos_eq, sub_neg_eq_add]
    have hcos_lb : 1 - (2 * Real.pi * (r : ℝ) / (R : ℝ)) ^ 2 / 2 ≤
        Real.cos (2 * Real.pi * (r : ℝ) / (R : ℝ)) :=
      Real.one_sub_sq_div_two_le_cos
    have hθ_le : |2 * Real.pi * (r : ℝ) / (R : ℝ)| ≤ Real.sqrt (2 * η) := by
      have hrR : |(r : ℝ)| ≤ (rmax : ℝ) := by exact_mod_cast hr_abs
      have hfl : (rmax : ℝ) ≤ Real.sqrt (2 * η) * (R : ℝ) / (2 * Real.pi) :=
        Nat.floor_le (by positivity)
      have hRpos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr (by omega)
      rw [abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi),
        abs_of_pos hRpos, div_le_iff₀ hRpos]
      calc 2 * Real.pi * |(r : ℝ)| ≤ 2 * Real.pi * (rmax : ℝ) :=
            mul_le_mul_of_nonneg_left hrR (by positivity)
        _ ≤ 2 * Real.pi * (Real.sqrt (2 * η) * (R : ℝ) / (2 * Real.pi)) :=
            mul_le_mul_of_nonneg_left hfl (by positivity)
        _ = Real.sqrt (2 * η) * (R : ℝ) := by field_simp [ne_of_gt Real.pi_pos]
    have hθ2_le : (2 * Real.pi * (r : ℝ) / (R : ℝ)) ^ 2 ≤ 2 * η := by
      have h1 : |2 * Real.pi * (r : ℝ) / (R : ℝ)| ^ 2 ≤ (Real.sqrt (2 * η)) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) hθ_le 2
      rwa [sq_abs, Real.sq_sqrt (by linarith)] at h1
    linarith
  -- Restrict sum over ω : Fin k₀ → ZMod R to the box S^{k₀}
  let boxS : Finset (Fin k₀ → ZMod R) := Fintype.piFinset fun _ => S
  have hboxS_card : (boxS.card : ℝ) = (S.card : ℝ) ^ k₀ := by
    simp [boxS, Fintype.card_piFinset]
  have h1sub_nonneg : 0 ≤ 1 - η / 2 := by linarith
  have hsum_ge : (boxS.card : ℝ) * (2 * (k₀ : ℝ) * (1 - η / 2)) ^ (2 * ℓ) ≤
      ∑ ω : Fin k₀ → ZMod R, (∑ j : Fin k₀, (1 - cosMod R (ω j))) ^ (2 * ℓ) := by
    calc (boxS.card : ℝ) * (2 * (k₀ : ℝ) * (1 - η / 2)) ^ (2 * ℓ)
        = ∑ _ω ∈ boxS, (2 * (k₀ : ℝ) * (1 - η / 2)) ^ (2 * ℓ) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ ω ∈ boxS, (∑ j : Fin k₀, (1 - cosMod R (ω j))) ^ (2 * ℓ) := by
            refine Finset.sum_le_sum fun ω hω => ?_
            refine pow_le_pow_left₀ (by positivity) ?_ (2 * ℓ)
            have h1 : ∑ j : Fin k₀, (2 - η) ≤ ∑ j : Fin k₀, (1 - cosMod R (ω j)) :=
              Finset.sum_le_sum fun j _ => hS_val (ω j) (Fintype.mem_piFinset.mp hω j)
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
            linarith
      _ ≤ ∑ ω : Fin k₀ → ZMod R, (∑ j : Fin k₀, (1 - cosMod R (ω j))) ^ (2 * ℓ) := by
            refine Finset.sum_le_univ_sum_of_nonneg fun ω => ?_
            refine pow_nonneg (Finset.sum_nonneg fun j _ => ?_) (2 * ℓ)
            linarith [cosMod_le_one (ω j)]
  refine ⟨R₀, ‹NeZero R›, hR₀_ge, ?_⟩
  have hRpow_pos : (0 : ℝ) < ((R : ℝ) ^ k₀) := by positivity
  calc (Real.sqrt η / 5) ^ k₀ * (2 * (k₀ : ℝ) * (1 - η / 2)) ^ (2 * ℓ)
      ≤ ((S.card : ℝ) / (R : ℝ)) ^ k₀ * (2 * (k₀ : ℝ) * (1 - η / 2)) ^ (2 * ℓ) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact pow_le_pow_left₀ (by positivity) hS_frac k₀
    _ = (boxS.card : ℝ) * (2 * (k₀ : ℝ) * (1 - η / 2)) ^ (2 * ℓ) / ((R : ℝ) ^ k₀) := by
        rw [div_pow, hboxS_card]; ring
    _ ≤ (∑ ω : Fin k₀ → ZMod R, (∑ j : Fin k₀, (1 - cosMod R (ω j))) ^ (2 * ℓ)) / ((R : ℝ) ^ k₀) :=
        div_le_div_of_nonneg_right hsum_ge (le_of_lt hRpow_pos)

/-! #### Moment-Method AP Length Upper Bound in `ZMod p` -/

private lemma ap_moment_ineq_zmod {p k m L ℓ T : ℕ} [Fact p.Prime]
    (a : Fin k → ZMod p) (x₀ d : ZMod p)
    (hL : 1 ≤ L) (hT : 1 ≤ T) (hmk : 2 * m ≤ k) (hk : 2 ≤ k)
    (J : Finset (Fin k)) (hJcard : k - m ≤ J.card)
    (hJrel : ∀ c : Fin k → ℤ, (∀ j, j ∉ J → c j = 0) → ¬ IsSmallRel (2 * ℓ) L (fun j => d * a j) c)
    {Q δ : ℝ} (hδ_pos : 0 < δ) (hδ_le : δ ^ 2 ≤ 2)
    (hQm : 2 * (m : ℝ) + δ * Real.sqrt (k : ℝ) ≤ 2 * Q)
    (hAP : ∀ t : ℕ, t < T → ∃ x y : ZMod p, Q < fCos a x ∧ Q < fCos a y ∧
      x + y = x₀ + (t : ZMod p) * d) :
    (Real.sqrt (δ ^ 2 / (4 * (J.card : ℝ))) / 5) ^ J.card *
        (1 - (δ ^ 2 / (4 * (J.card : ℝ))) / 2) ^ (2 * ℓ) -
      (1 - (δ ^ 2 / (4 * (J.card : ℝ)))) ^ (2 * ℓ) ≤
      (p : ℝ) / (2 * (T : ℝ) * (L : ℝ)) := by
  classical
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  set k₀ : ℕ := J.card
  have hk₀_pos : 1 ≤ k₀ := by omega
  have hk₀_posR : (0 : ℝ) < (k₀ : ℝ) := Nat.cast_pos.mpr (by omega)
  set η : ℝ := δ ^ 2 / (4 * (k₀ : ℝ))
  have hη_pos : 0 < η := by positivity
  have hη_le : η ≤ 1 / 2 := by
    simp only [η]
    rw [div_le_iff₀ (by positivity)]
    have hk01 : (1 : ℝ) ≤ (k₀ : ℝ) := by exact_mod_cast hk₀_pos
    nlinarith
  -- Upper bound on gJ(x₀ + t d) for all t < T
  let gJ (h : ZMod p) : ℝ := ∑ j ∈ J, (1 - cosMod p (a j * h))
  have hgJ_nonneg : ∀ h : ZMod p, 0 ≤ gJ h := fun h =>
    Finset.sum_nonneg fun j _ => by linarith [cosMod_le_one (a j * h)]
  have hgJ_lt : ∀ t : ℕ, t < T → gJ (x₀ + (t : ZMod p) * d) < 2 * (k₀ : ℝ) * (1 - η) := by
    intro t ht
    by_contra hge
    push Not at hge
    have hge' : 2 * (k₀ : ℝ) - δ ^ 2 / 2 ≤ gJ (x₀ + (t : ZMod p) * d) := by
      have : 2 * (k₀ : ℝ) * (1 - η) = 2 * (k₀ : ℝ) - δ ^ 2 / 2 := by
        simp only [η]; field_simp [ne_of_gt hk₀_posR]; ring
      linarith
    exact not_mem_B_add_B_of_gJ_ge a J hJcard hδ_pos hQm (x₀ + (t : ZMod p) * d) hge' (hAP t ht)
  have hAvg_ub : (∑ t ∈ Finset.range T, (gJ (x₀ + (t : ZMod p) * d)) ^ (2 * ℓ)) / (T : ℝ) ≤
      (2 * (k₀ : ℝ) * (1 - η)) ^ (2 * ℓ) := by
    have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [div_le_iff₀ hTpos]
    calc ∑ t ∈ Finset.range T, (gJ (x₀ + (t : ZMod p) * d)) ^ (2 * ℓ)
        ≤ ∑ _t ∈ Finset.range T, (2 * (k₀ : ℝ) * (1 - η)) ^ (2 * ℓ) := by
          refine Finset.sum_le_sum fun t ht => ?_
          exact pow_le_pow_left₀ (hgJ_nonneg _) (le_of_lt (hgJ_lt t (Finset.mem_range.mp ht))) (2 * ℓ)
      _ = (2 * (k₀ : ℝ) * (1 - η)) ^ (2 * ℓ) * (T : ℝ) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm]
  -- Pick R₀ from lower_bound_zero_moment
  obtain ⟨R₀, hNeZ, hR₀_ge, hM₀_lb⟩ := lower_bound_zero_moment (k₀ := k₀) (ℓ := ℓ) hk₀_pos hη_pos hη_le
  set R : ℕ := 2 * R₀
  have : NeZero R := hNeZ
  let eJ : Fin k₀ ≃ {j : Fin k // j ∈ J} := (Fintype.equivFinOfCardEq (by simp [k₀])).symm
  -- Fourier expansion of (gJ(x₀ + t d))^(2ℓ) using Fin 3 = {0, +1, -1}
  let step3 : Fin 3 → ℤ := ![0, 1, -1]
  let coeff3 : Fin 3 → ℂ := ![1, -(1 / 2 : ℂ), -(1 / 2 : ℂ)]
  have h1sub_cos : ∀ {m' : ℕ} [NeZero m'] (w : ZMod m'),
      ((1 - cosMod m' w : ℝ) : ℂ) = ∑ s : Fin 3, coeff3 s * eMod m' ((step3 s : ZMod m') * w) := by
    intro m' _ w
    rw [Fin.sum_univ_three]
    have hs0 : step3 0 = 0 := rfl
    have hs1 : step3 1 = 1 := rfl
    have hs2 : step3 2 = -1 := rfl
    have hc0 : coeff3 0 = 1 := rfl
    have hc1 : coeff3 1 = -(1 / 2 : ℂ) := rfl
    have hc2 : coeff3 2 = -(1 / 2 : ℂ) := rfl
    rw [hs0, hs1, hs2, hc0, hc1, hc2]
    simp only [Int.cast_zero, zero_mul, eMod_zero, mul_one, Int.cast_one, one_mul,
      Int.cast_neg, neg_one_mul]
    push_cast
    rw [ofReal_cosMod]
    ring
  have hnorm_coeff3 : ∑ s : Fin 3, ‖coeff3 s‖ = 2 := by
    rw [Fin.sum_univ_three]
    have hc0 : coeff3 0 = 1 := rfl
    have hc1 : coeff3 1 = -(1 / 2 : ℂ) := rfl
    have hc2 : coeff3 2 = -(1 / 2 : ℂ) := rfl
    rw [hc0, hc1, hc2]
    norm_num
  -- Index set for (2ℓ)-fold expansion: Fin (2 * ℓ) → Fin k₀ × Fin 3
  let W (idx : Fin (2 * ℓ) → Fin k₀ × Fin 3) : ℂ := ∏ r : Fin (2 * ℓ), coeff3 (idx r).2
  let cvec (idx : Fin (2 * ℓ) → Fin k₀ × Fin 3) (j : Fin k) : ℤ :=
    ∑ r : Fin (2 * ℓ), if (eJ (idx r).1).1 = j then step3 (idx r).2 else 0
  let cvec₀ (idx : Fin (2 * ℓ) → Fin k₀ × Fin 3) (i : Fin k₀) : ℤ :=
    ∑ r : Fin (2 * ℓ), if (idx r).1 = i then step3 (idx r).2 else 0
  have hcvec_supp : ∀ idx j, j ∉ J → cvec idx j = 0 := by
    intro idx j hj
    refine Finset.sum_eq_zero fun r _ => ?_
    have hne : (eJ (idx r).1).1 ≠ j := fun h => hj (h ▸ (eJ (idx r).1).2)
    simp [hne]
  have hcvec_bd : ∀ idx j, |cvec idx j| ≤ (2 * ℓ : ℤ) := by
    intro idx j
    calc |cvec idx j|
        ≤ ∑ r : Fin (2 * ℓ), |if (eJ (idx r).1).1 = j then step3 (idx r).2 else 0| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _r : Fin (2 * ℓ), (1 : ℤ) := Finset.sum_le_sum fun r _ => by
          by_cases h : (eJ (idx r).1).1 = j
          · simp only [h, ↓reduceIte]
            generalize (idx r).2 = s
            fin_cases s <;> simp [step3]
          · simp only [h, ↓reduceIte, abs_zero, zero_le_one]
      _ = (2 * ℓ : ℤ) := by simp
  have hcvec₀_eq : ∀ idx i, cvec₀ idx i = cvec idx (eJ i).1 := by
    intro idx i
    refine Finset.sum_congr rfl fun r _ => ?_
    have hiff : (idx r).1 = i ↔ (eJ (idx r).1).1 = (eJ i).1 := by
      constructor
      · intro h; rw [h]
      · intro h; exact eJ.injective (Subtype.ext h)
    by_cases h : (idx r).1 = i
    · simp [h]
    · simp [h, mt hiff.mpr h]
  have hcvec_zero_iff : ∀ idx, cvec idx = 0 ↔ cvec₀ idx = 0 := by
    intro idx
    constructor
    · intro h; ext i; rw [hcvec₀_eq, h]; rfl
    · intro h; ext j
      by_cases hj : j ∈ J
      · have h1 := congr_fun h (eJ.symm ⟨j, hj⟩)
        rw [hcvec₀_eq, Equiv.apply_symm_apply] at h1
        exact h1
      · exact hcvec_supp idx j hj
  -- Expand (gJ(x₀ + t d))^(2ℓ)
  have hgJ_expand : ∀ t : ℕ, ((gJ (x₀ + (t : ZMod p) * d) : ℝ) : ℂ) ^ (2 * ℓ) =
      ∑ idx : Fin (2 * ℓ) → Fin k₀ × Fin 3,
        W idx * eMod p ((∑ j : Fin k, (cvec idx j : ZMod p) * a j) * x₀) *
          eMod p ((t : ZMod p) * (∑ j : Fin k, (cvec idx j : ZMod p) * (d * a j))) := by
    intro t
    have h1 : ((gJ (x₀ + (t : ZMod p) * d) : ℝ) : ℂ) =
        ∑ is : Fin k₀ × Fin 3,
          coeff3 is.2 * eMod p ((step3 is.2 : ZMod p) * a (eJ is.1).1 * (x₀ + (t : ZMod p) * d)) := by
      unfold gJ
      rw [Complex.ofReal_sum]
      have hJsum : ∑ j ∈ J, ((1 - cosMod p (a j * (x₀ + (t : ZMod p) * d)) : ℝ) : ℂ) =
          ∑ i : Fin k₀, ((1 - cosMod p (a (eJ i).1 * (x₀ + (t : ZMod p) * d)) : ℝ) : ℂ) := by
        rw [← Finset.sum_attach J]
        exact (Fintype.sum_equiv eJ _ _ (fun _ => rfl)).symm
      rw [hJsum, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [h1sub_cos]
      refine Finset.sum_congr rfl fun s _ => ?_
      congr 2; ring
    rw [h1, Fintype.sum_pow]
    refine Finset.sum_congr rfl fun idx _ => ?_
    rw [Finset.prod_mul_distrib, ← eMod_sum, mul_assoc]
    congr 1
    rw [← eMod_add]
    congr 1
    have hsum_arg : ∑ r : Fin (2 * ℓ),
        (step3 (idx r).2 : ZMod p) * a (eJ (idx r).1).1 * (x₀ + (t : ZMod p) * d) =
        (∑ j : Fin k, (cvec idx j : ZMod p) * a j) * x₀ +
          (t : ZMod p) * (∑ j : Fin k, (cvec idx j : ZMod p) * (d * a j)) := by
      have hrewrite : ∀ j : Fin k, (cvec idx j : ZMod p) * a j * x₀ +
          (t : ZMod p) * ((cvec idx j : ZMod p) * (d * a j)) =
          ∑ r : Fin (2 * ℓ),
            if (eJ (idx r).1).1 = j then
              (step3 (idx r).2 : ZMod p) * a j * (x₀ + (t : ZMod p) * d)
            else 0 := by
        intro j
        simp only [cvec, Int.cast_sum, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun r _ => ?_
        split_ifs
        · ring
        · simp
      rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      simp_rw [hrewrite]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => ?_
      simp
    rw [hsum_arg]
  -- Zero-frequency term M₀ equals the (ZMod R)^{k₀} moment
  let M₀ : ℂ := ∑ idx : Fin (2 * ℓ) → Fin k₀ × Fin 3, if cvec idx = 0 then W idx else 0
  have hM₀_eq : M₀ =
      (((∑ ω : Fin k₀ → ZMod R, (∑ j : Fin k₀, (1 - cosMod R (ω j))) ^ (2 * ℓ)) /
        ((R : ℝ) ^ k₀) : ℝ) : ℂ) := by
    have hZ_exp : ∀ ω : Fin k₀ → ZMod R,
        (((∑ j : Fin k₀, (1 - cosMod R (ω j))) ^ (2 * ℓ) : ℝ) : ℂ) =
          ∑ idx : Fin (2 * ℓ) → Fin k₀ × Fin 3,
            W idx * ∏ i : Fin k₀, eMod R ((cvec₀ idx i : ZMod R) * ω i) := by
      intro ω
      rw [Complex.ofReal_pow, Complex.ofReal_sum]
      have h1 : ∑ j : Fin k₀, ((1 - cosMod R (ω j) : ℝ) : ℂ) =
          ∑ is : Fin k₀ × Fin 3, coeff3 is.2 * eMod R ((step3 is.2 : ZMod R) * ω is.1) := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun i _ => h1sub_cos (ω i)
      rw [h1, Fintype.sum_pow]
      refine Finset.sum_congr rfl fun idx _ => ?_
      rw [Finset.prod_mul_distrib]
      congr 1
      have hprod_eq : ∀ i : Fin k₀, eMod R ((cvec₀ idx i : ZMod R) * ω i) =
          ∏ r : Fin (2 * ℓ), if (idx r).1 = i then eMod R ((step3 (idx r).2 : ZMod R) * ω i) else 1 := by
        intro i
        simp only [cvec₀, Int.cast_sum, Finset.sum_mul, eMod_sum]
        refine Finset.prod_congr rfl fun r _ => ?_
        split_ifs <;> simp [eMod_zero]
      simp_rw [hprod_eq]
      rw [Finset.prod_comm]
      refine Finset.prod_congr rfl fun r _ => ?_
      simp
    simp only [Complex.ofReal_div, Complex.ofReal_sum, Complex.ofReal_pow, Complex.ofReal_natCast]
    have hZ_exp' : ∀ ω : Fin k₀ → ZMod R,
        (∑ j : Fin k₀, ((1 - cosMod R (ω j) : ℝ) : ℂ)) ^ (2 * ℓ) =
          ∑ idx : Fin (2 * ℓ) → Fin k₀ × Fin 3,
            W idx * ∏ i : Fin k₀, eMod R ((cvec₀ idx i : ZMod R) * ω i) := by
      intro ω
      simpa only [Complex.ofReal_pow, Complex.ofReal_sum] using hZ_exp ω
    simp_rw [hZ_exp']
    rw [Finset.sum_comm, Finset.sum_div]
    refine Finset.sum_congr rfl fun idx _ => ?_
    rw [← Finset.mul_sum, mul_div_assoc]
    have hfact : ∑ ω : Fin k₀ → ZMod R, ∏ i : Fin k₀, eMod R ((cvec₀ idx i : ZMod R) * ω i) =
        ∏ i : Fin k₀, ∑ u : ZMod R, eMod R ((cvec₀ idx i : ZMod R) * u) :=
      (Fintype.prod_sum (fun i u => eMod R ((cvec₀ idx i : ZMod R) * u))).symm
    rw [hfact]
    have hzero_iff : ∀ i : Fin k₀, ((cvec₀ idx i : ZMod R) = 0) ↔ cvec₀ idx i = 0 := by
      intro i
      constructor
      · intro h0
        obtain ⟨q, hq⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (cvec₀ idx i) R).mp h0
        have hq0 : q = 0 := by
          by_contra hqne
          have h1 : 1 ≤ |q| := Int.one_le_abs hqne
          have h2 : (R : ℤ) ≤ |cvec₀ idx i| := by
            rw [hq, abs_mul, abs_of_nonneg (Nat.cast_nonneg R)]; nlinarith
          have h3 : |cvec₀ idx i| ≤ (2 * ℓ : ℤ) := by
            rw [hcvec₀_eq]; exact hcvec_bd idx (eJ i).1
          have hR_gt : 2 * ℓ < R := by omega
          omega
        simp [hq, hq0]
      · intro h0; simp [h0]
    by_cases h0 : cvec idx = 0
    · have h0' : cvec₀ idx = 0 := (hcvec_zero_iff idx).mp h0
      simp only [h0, h0', ↓reduceIte, Pi.zero_apply, Int.cast_zero, zero_mul, eMod_zero,
        Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one,
        Finset.prod_const, Fintype.card_fin]
      rw [div_self (pow_ne_zero k₀ (Nat.cast_ne_zero.mpr (NeZero.ne R))), mul_one]
    · have h0' : cvec₀ idx ≠ 0 := mt (hcvec_zero_iff idx).mpr h0
      simp only [h0, ↓reduceIte]
      have hex : ∃ i : Fin k₀, cvec₀ idx i ≠ 0 := by
        by_contra hall; push Not at hall; exact h0' (funext hall)
      obtain ⟨i₀, hi₀⟩ := hex
      have hprod0 : ∏ i : Fin k₀, ∑ u : ZMod R, eMod R ((cvec₀ idx i : ZMod R) * u) = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
        rw [sum_eMod_zmod]
        simp only [mt (hzero_iff i₀).mp hi₀, ↓reduceIte]
      rw [hprod0, zero_div, mul_zero]
  -- Bound the error |Avg - M₀| ≤ (2 k₀)^(2ℓ) * p / (2 T L)
  have hsum_W_norm : ∑ idx : Fin (2 * ℓ) → Fin k₀ × Fin 3, ‖W idx‖ = (2 * (k₀ : ℝ)) ^ (2 * ℓ) := by
    have h1 : ∀ idx : Fin (2 * ℓ) → Fin k₀ × Fin 3, ‖W idx‖ = ∏ r : Fin (2 * ℓ), ‖coeff3 (idx r).2‖ := by
      intro idx; simp [W, norm_prod]
    simp_rw [h1]
    rw [← Fintype.sum_pow (fun is : Fin k₀ × Fin 3 => ‖coeff3 is.2‖) (2 * ℓ)]
    congr 1
    rw [Fintype.sum_prod_type]
    simp only [hnorm_coeff3, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
  have hAvg_lb : M₀.re - (2 * (k₀ : ℝ)) ^ (2 * ℓ) * ((p : ℝ) / (2 * (T : ℝ) * (L : ℝ))) ≤
      (∑ t ∈ Finset.range T, (gJ (x₀ + (t : ZMod p) * d)) ^ (2 * ℓ)) / (T : ℝ) := by
    have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
    have hdiff_eq : ((((∑ t ∈ Finset.range T, (gJ (x₀ + (t : ZMod p) * d)) ^ (2 * ℓ)) / (T : ℝ) : ℝ) : ℂ) - M₀) =
        ∑ idx : Fin (2 * ℓ) → Fin k₀ × Fin 3,
          if cvec idx = 0 then (0 : ℂ) else
            W idx * eMod p ((∑ j : Fin k, (cvec idx j : ZMod p) * a j) * x₀) *
              ((∑ t ∈ Finset.range T,
                eMod p ((t : ZMod p) * (∑ j : Fin k, (cvec idx j : ZMod p) * (d * a j)))) / (T : ℂ)) := by
      simp only [Complex.ofReal_div, Complex.ofReal_sum, Complex.ofReal_pow, Complex.ofReal_natCast]
      simp_rw [hgJ_expand]
      rw [Finset.sum_comm, Finset.sum_div]
      simp only [M₀, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun idx _ => ?_
      rw [← Finset.mul_sum, mul_div_assoc]
      by_cases h0 : cvec idx = 0
      · simp only [h0, ↓reduceIte, Pi.zero_apply, Int.cast_zero, zero_mul, Finset.sum_const_zero,
          mul_zero, eMod_zero, mul_one, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        have hTne : (T : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        rw [div_self hTne, mul_one, sub_self]
      · simp only [h0, ↓reduceIte, sub_zero]
    have hdiff_norm : ‖((((∑ t ∈ Finset.range T, (gJ (x₀ + (t : ZMod p) * d)) ^ (2 * ℓ)) / (T : ℝ) : ℝ) : ℂ) - M₀)‖ ≤
        (2 * (k₀ : ℝ)) ^ (2 * ℓ) * ((p : ℝ) / (2 * (T : ℝ) * (L : ℝ))) := by
      rw [hdiff_eq]
      calc ‖∑ idx : Fin (2 * ℓ) → Fin k₀ × Fin 3, _‖
          ≤ ∑ idx : Fin (2 * ℓ) → Fin k₀ × Fin 3,
              ‖if cvec idx = 0 then (0 : ℂ) else
                W idx * eMod p ((∑ j : Fin k, (cvec idx j : ZMod p) * a j) * x₀) *
                  ((∑ t ∈ Finset.range T,
                    eMod p ((t : ZMod p) * (∑ j : Fin k, (cvec idx j : ZMod p) * (d * a j)))) / (T : ℂ))‖ :=
            norm_sum_le _ _
        _ ≤ ∑ idx : Fin (2 * ℓ) → Fin k₀ × Fin 3,
              ‖W idx‖ * ((p : ℝ) / (2 * (T : ℝ) * (L : ℝ))) := by
            refine Finset.sum_le_sum fun idx _ => ?_
            by_cases h0 : cvec idx = 0
            · simp only [h0, ↓reduceIte, norm_zero]
              positivity
            · simp only [h0, ↓reduceIte, norm_mul, eMod_norm, mul_one, norm_div, Complex.norm_natCast]
              -- Apply hJrel to show u = ∑ cvec * (d * a) satisfies L < u.val and u.val + L < p
              set u : ZMod p := ∑ j : Fin k, (cvec idx j : ZMod p) * (d * a j)
              have hu1 : L < u.val := by
                by_contra hle
                push Not at hle
                apply hJrel (cvec idx) (hcvec_supp idx)
                refine ⟨h0, hcvec_bd idx, ⟨(u.val : ℤ), ?_, ?_⟩⟩
                · rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact_mod_cast hle
                · simp [u]
              have hu2 : u.val + L < p := by
                by_contra hge
                push Not at hge
                apply hJrel (cvec idx) (hcvec_supp idx)
                refine ⟨h0, hcvec_bd idx, ⟨(u.val : ℤ) - (p : ℤ), ?_, ?_⟩⟩
                · have hlt : u.val < p := ZMod.val_lt u
                  rw [abs_le]; constructor <;> omega
                · simp [u]
              have hgeom := norm_geom_sum_eMod_le u T L (by omega) hu1 hu2
              have hdiv : ‖∑ t ∈ Finset.range T, eMod p ((t : ZMod p) * u)‖ / (T : ℝ) ≤
                  (p : ℝ) / (2 * (T : ℝ) * (L : ℝ)) := by
                calc ‖∑ t ∈ Finset.range T, eMod p ((t : ZMod p) * u)‖ / (T : ℝ)
                    ≤ ((p : ℝ) / (2 * (L : ℝ))) / (T : ℝ) :=
                      div_le_div_of_nonneg_right hgeom (le_of_lt hTpos)
                  _ = (p : ℝ) / (2 * (T : ℝ) * (L : ℝ)) := by ring
              exact mul_le_mul_of_nonneg_left hdiv (norm_nonneg _)
        _ = (∑ idx : Fin (2 * ℓ) → Fin k₀ × Fin 3, ‖W idx‖) * ((p : ℝ) / (2 * (T : ℝ) * (L : ℝ))) :=
            (Finset.sum_mul _ _ _).symm
        _ = (2 * (k₀ : ℝ)) ^ (2 * ℓ) * ((p : ℝ) / (2 * (T : ℝ) * (L : ℝ))) := by rw [hsum_W_norm]
    have hre_sub : M₀.re - (∑ t ∈ Finset.range T, (gJ (x₀ + (t : ZMod p) * d)) ^ (2 * ℓ)) / (T : ℝ) ≤
        ‖((((∑ t ∈ Finset.range T, (gJ (x₀ + (t : ZMod p) * d)) ^ (2 * ℓ)) / (T : ℝ) : ℝ) : ℂ) - M₀)‖ := by
      have h1 : M₀.re - (∑ t ∈ Finset.range T, (gJ (x₀ + (t : ZMod p) * d)) ^ (2 * ℓ)) / (T : ℝ) =
          -( ((((∑ t ∈ Finset.range T, (gJ (x₀ + (t : ZMod p) * d)) ^ (2 * ℓ)) / (T : ℝ) : ℝ) : ℂ) - M₀).re ) := by
        simp only [Complex.sub_re, Complex.ofReal_re]; ring
      rw [h1]
      exact (neg_le_abs _).trans (Complex.abs_re_le_norm _)
    linarith
  -- Combine upper and lower bounds
  have hM₀_re_lb : (Real.sqrt η / 5) ^ k₀ * (2 * (k₀ : ℝ) * (1 - η / 2)) ^ (2 * ℓ) ≤ M₀.re := by
    rw [hM₀_eq, Complex.ofReal_re]
    exact hM₀_lb
  have hmain : (Real.sqrt η / 5) ^ k₀ * (2 * (k₀ : ℝ) * (1 - η / 2)) ^ (2 * ℓ) -
      (2 * (k₀ : ℝ) * (1 - η)) ^ (2 * ℓ) ≤
      (2 * (k₀ : ℝ)) ^ (2 * ℓ) * ((p : ℝ) / (2 * (T : ℝ) * (L : ℝ))) := by
    linarith
  have h2k0_pos : (0 : ℝ) < (2 * (k₀ : ℝ)) ^ (2 * ℓ) := by positivity
  have hdiv_main : (Real.sqrt η / 5) ^ k₀ * (1 - η / 2) ^ (2 * ℓ) - (1 - η) ^ (2 * ℓ) ≤
      (p : ℝ) / (2 * (T : ℝ) * (L : ℝ)) := by
    have h1 : (2 * (k₀ : ℝ)) ^ (2 * ℓ) *
        ((Real.sqrt η / 5) ^ k₀ * (1 - η / 2) ^ (2 * ℓ) - (1 - η) ^ (2 * ℓ)) ≤
        (2 * (k₀ : ℝ)) ^ (2 * ℓ) * ((p : ℝ) / (2 * (T : ℝ) * (L : ℝ))) := by
      have hlhs : (2 * (k₀ : ℝ)) ^ (2 * ℓ) *
          ((Real.sqrt η / 5) ^ k₀ * (1 - η / 2) ^ (2 * ℓ) - (1 - η) ^ (2 * ℓ)) =
          (Real.sqrt η / 5) ^ k₀ * (2 * (k₀ : ℝ) * (1 - η / 2)) ^ (2 * ℓ) -
            (2 * (k₀ : ℝ) * (1 - η)) ^ (2 * ℓ) := by
        rw [mul_pow (2 * (k₀ : ℝ)) (1 - η / 2), mul_pow (2 * (k₀ : ℝ)) (1 - η)]
        ring
      exact hlhs ▸ hmain
    exact le_of_mul_le_mul_left h1 h2k0_pos
  exact hdiv_main

private lemma ap_length_bound_zmod {p k m L ℓ T : ℕ} [Fact p.Prime]
    (a : Fin k → ZMod p) (x₀ d : ZMod p)
    (hL : 1 ≤ L) (hT : 1 ≤ T) (hk : 2 ≤ k) (hmk : 2 * m ≤ k)
    (hqs : IsQuasiSep (2 * ℓ) L m (fun j => d * a j))
    {Q δ : ℝ} (hδ_pos : 0 < δ) (hδ_le : δ ^ 2 ≤ 2)
    (hQm : 2 * (m : ℝ) + δ * Real.sqrt (k : ℝ) ≤ 2 * Q)
    (hℓ_large : Real.exp (-(ℓ : ℝ) * (δ ^ 2 / (4 * (k : ℝ)))) ≤
      (1 / 2 : ℝ) * (Real.sqrt (δ ^ 2 / (4 * (k : ℝ))) / 5) ^ k)
    (hAP : ∀ t : ℕ, t < T → ∃ x y : ZMod p, Q < fCos a x ∧ Q < fCos a y ∧
      x + y = x₀ + (t : ZMod p) * d) :
    (T : ℝ) ≤ ((p : ℝ) / (L : ℝ)) * (10 * Real.sqrt (k : ℝ) / δ) ^ k *
      Real.exp ((ℓ : ℝ) * (δ ^ 2 / (k : ℝ))) := by
  obtain ⟨J, hJcard, hJrel⟩ := hqs
  set k₀ : ℕ := J.card
  have hk₀_pos : 1 ≤ k₀ := by omega
  have hk₀_le : k₀ ≤ k := (Finset.card_le_univ J).trans (by rw [Fintype.card_fin])
  have hk_posR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  set η : ℝ := δ ^ 2 / (4 * (k₀ : ℝ))
  have hη_pos : 0 < η := by positivity
  have hη_le : η ≤ 1 / 2 := by
    simp only [η]
    rw [div_le_iff₀ (by positivity)]
    have hk01 : (1 : ℝ) ≤ (k₀ : ℝ) := by exact_mod_cast hk₀_pos
    nlinarith
  have hη_ge : δ ^ 2 / (4 * (k : ℝ)) ≤ η := by
    simp only [η]
    exact div_le_div_of_nonneg_left (sq_nonneg δ) (by positivity)
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hk₀_le) (by norm_num))
  have hdiv_main : (Real.sqrt η / 5) ^ k₀ * (1 - η / 2) ^ (2 * ℓ) - (1 - η) ^ (2 * ℓ) ≤
      (p : ℝ) / (2 * (T : ℝ) * (L : ℝ)) :=
    ap_moment_ineq_zmod a x₀ d hL hT hmk hk J hJcard hJrel hδ_pos hδ_le hQm hAP
  -- Show (1 - η)^(2ℓ) ≤ (1/2) * (√η / 5)^k₀ * (1 - η/2)^(2ℓ)
  have hratio_le : (1 - η) ^ (2 * ℓ) ≤
      (1 / 2 : ℝ) * (Real.sqrt η / 5) ^ k₀ * (1 - η / 2) ^ (2 * ℓ) := by
    have h1 : (1 - η) / (1 - η / 2) ≤ Real.exp (-(η / 2)) := by
      have hsub : (1 - η) / (1 - η / 2) ≤ 1 - η / 2 := by
        rw [div_le_iff₀ (by linarith)]
        nlinarith
      exact hsub.trans (by linarith [Real.add_one_le_exp (-(η / 2))])
    have hpow : ((1 - η) / (1 - η / 2)) ^ (2 * ℓ) ≤ Real.exp (-(ℓ : ℝ) * η) := by
      calc ((1 - η) / (1 - η / 2)) ^ (2 * ℓ)
          ≤ (Real.exp (-(η / 2))) ^ (2 * ℓ) :=
            pow_le_pow_left₀ (div_nonneg (by linarith) (by linarith)) h1 (2 * ℓ)
        _ = Real.exp (((2 * ℓ : ℕ) : ℝ) * (-(η / 2))) := by rw [← Real.exp_nat_mul]
        _ = Real.exp (-(ℓ : ℝ) * η) := by congr 1; push_cast; ring
    have hexp_mono : Real.exp (-(ℓ : ℝ) * η) ≤ Real.exp (-(ℓ : ℝ) * (δ ^ 2 / (4 * (k : ℝ)))) := by
      refine Real.exp_le_exp.mpr ?_
      nlinarith
    have hbase_le : (Real.sqrt (δ ^ 2 / (4 * (k : ℝ))) / 5) ^ k ≤ (Real.sqrt η / 5) ^ k₀ := by
      have hsqrt_le : Real.sqrt (δ ^ 2 / (4 * (k : ℝ))) / 5 ≤ Real.sqrt η / 5 :=
        div_le_div_of_nonneg_right (Real.sqrt_le_sqrt hη_ge) (by norm_num)
      have hη_lt1 : Real.sqrt η / 5 ≤ 1 := by
        have : Real.sqrt η ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
        linarith
      calc (Real.sqrt (δ ^ 2 / (4 * (k : ℝ))) / 5) ^ k
          ≤ (Real.sqrt η / 5) ^ k := pow_le_pow_left₀ (by positivity) hsqrt_le k
        _ ≤ (Real.sqrt η / 5) ^ k₀ := pow_le_pow_of_le_one (by positivity) hη_lt1 hk₀_le
    have hcomb : ((1 - η) / (1 - η / 2)) ^ (2 * ℓ) ≤ (1 / 2 : ℝ) * (Real.sqrt η / 5) ^ k₀ :=
      (hpow.trans hexp_mono).trans (hℓ_large.trans (by linarith))
    rw [div_pow, div_le_iff₀ (pow_pos (by linarith) _)] at hcomb
    linarith
  have hlb_final : (1 / 2 : ℝ) * (Real.sqrt η / 5) ^ k₀ * (1 - η / 2) ^ (2 * ℓ) ≤
      (p : ℝ) / (2 * (T : ℝ) * (L : ℝ)) := by
    linarith
  -- Use 1 - η/2 ≥ exp(-η) (valid for 0 ≤ η/2 ≤ 1/2 since 1 - x ≥ exp(-2x) for 0 ≤ x ≤ 1/2)
  -- Check: for 0 ≤ x ≤ 1/2, (1 - x) * exp(2x) ≥ (1 - x)(1 + 2x) = 1 + x - 2x^2 ≥ 1!
  have h1sub_ge : Real.exp (-η) ≤ 1 - η / 2 := by
    have h1 : 1 ≤ (1 - η / 2) * Real.exp η := by
      have hexp : 1 + η ≤ Real.exp η := by linarith [Real.add_one_le_exp η]
      calc (1 : ℝ) ≤ (1 - η / 2) * (1 + η) := by nlinarith
        _ ≤ (1 - η / 2) * Real.exp η := mul_le_mul_of_nonneg_left hexp (by linarith)
    have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg (-η))
    rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one, one_mul] at h2
    exact h2
  have hpow_ge : Real.exp (-2 * (ℓ : ℝ) * η) ≤ (1 - η / 2) ^ (2 * ℓ) := by
    calc Real.exp (-2 * (ℓ : ℝ) * η)
        = Real.exp (((2 * ℓ : ℕ) : ℝ) * (-η)) := by congr 1; push_cast; ring
      _ = (Real.exp (-η)) ^ (2 * ℓ) := by rw [Real.exp_nat_mul]
      _ ≤ (1 - η / 2) ^ (2 * ℓ) := pow_le_pow_left₀ (Real.exp_nonneg _) h1sub_ge (2 * ℓ)
  -- Since 2 * m ≤ k and k - m ≤ k₀, we have k / 2 ≤ k₀, so η ≤ δ^2 / (2 k).
  have hη_le_k : η ≤ δ ^ 2 / (2 * (k : ℝ)) := by
    simp only [η]
    have hk0_ge : (k : ℝ) ≤ 2 * (k₀ : ℝ) := by exact_mod_cast (by omega : k ≤ 2 * k₀)
    exact div_le_div_of_nonneg_left (sq_nonneg δ) (by positivity) (by linarith)
  have hpow_ge_k : Real.exp (-((ℓ : ℝ) * (δ ^ 2 / (k : ℝ)))) ≤ (1 - η / 2) ^ (2 * ℓ) := by
    refine le_trans (Real.exp_le_exp.mpr ?_) hpow_ge
    have : 2 * (ℓ : ℝ) * η ≤ (ℓ : ℝ) * (δ ^ 2 / (k : ℝ)) := by
      have h1 := mul_le_mul_of_nonneg_left hη_le_k (by positivity : (0 : ℝ) ≤ 2 * (ℓ : ℝ))
      linarith [show 2 * (ℓ : ℝ) * (δ ^ 2 / (2 * (k : ℝ))) = (ℓ : ℝ) * (δ ^ 2 / (k : ℝ)) by ring]
    linarith
  -- Also (Real.sqrt η / 5)^k₀ ≥ (δ / (10 √k))^k
  have hbase_ge : (δ / (10 * Real.sqrt (k : ℝ))) ^ k ≤ (Real.sqrt η / 5) ^ k₀ := by
    have hsqrt_eq : Real.sqrt (δ ^ 2 / (4 * (k : ℝ))) / 5 = δ / (10 * Real.sqrt (k : ℝ)) := by
      rw [Real.sqrt_div (sq_nonneg δ), Real.sqrt_sq (le_of_lt hδ_pos),
        Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by norm_num]
      ring
    rw [← hsqrt_eq]
    have hsqrt_le : Real.sqrt (δ ^ 2 / (4 * (k : ℝ))) / 5 ≤ Real.sqrt η / 5 :=
      div_le_div_of_nonneg_right (Real.sqrt_le_sqrt hη_ge) (by norm_num)
    have hη_lt1 : Real.sqrt η / 5 ≤ 1 := by
      have : Real.sqrt η ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
      linarith
    calc (Real.sqrt (δ ^ 2 / (4 * (k : ℝ))) / 5) ^ k
        ≤ (Real.sqrt η / 5) ^ k := pow_le_pow_left₀ (by positivity) hsqrt_le k
      _ ≤ (Real.sqrt η / 5) ^ k₀ := pow_le_pow_of_le_one (by positivity) hη_lt1 hk₀_le
  -- Combine into (1/2) * (δ / (10 √k))^k * exp(-(ℓ δ^2 / k)) ≤ p / (2 T L)
  have hcomb2 : (1 / 2 : ℝ) * (δ / (10 * Real.sqrt (k : ℝ))) ^ k *
      Real.exp (-((ℓ : ℝ) * (δ ^ 2 / (k : ℝ)))) ≤ (p : ℝ) / (2 * (T : ℝ) * (L : ℝ)) := by
    have h1 : (1 / 2 : ℝ) * (δ / (10 * Real.sqrt (k : ℝ))) ^ k *
        Real.exp (-((ℓ : ℝ) * (δ ^ 2 / (k : ℝ)))) ≤
        (1 / 2 : ℝ) * (Real.sqrt η / 5) ^ k₀ * (1 - η / 2) ^ (2 * ℓ) := by
      refine mul_le_mul ?_ hpow_ge_k (Real.exp_nonneg _) (by positivity)
      exact mul_le_mul_of_nonneg_left hbase_ge (by norm_num)
    exact h1.trans hlb_final
  have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdenom_pos : (0 : ℝ) < 2 * (T : ℝ) * (L : ℝ) := by positivity
  rw [le_div_iff₀ hdenom_pos] at hcomb2
  -- Multiply by (10 √k / δ)^k * exp(ℓ δ^2 / k) / L
  have hinv1 : (δ / (10 * Real.sqrt (k : ℝ))) ^ k * (10 * Real.sqrt (k : ℝ) / δ) ^ k = 1 := by
    rw [← mul_pow]
    have : δ / (10 * Real.sqrt (k : ℝ)) * (10 * Real.sqrt (k : ℝ) / δ) = 1 := by
      have h1 : δ ≠ 0 := ne_of_gt hδ_pos
      have h2 : Real.sqrt (k : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hk_posR)
      field_simp [h1, h2]
    rw [this, one_pow]
  have hinv2 : Real.exp (-((ℓ : ℝ) * (δ ^ 2 / (k : ℝ)))) * Real.exp ((ℓ : ℝ) * (δ ^ 2 / (k : ℝ))) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hmul := mul_le_mul_of_nonneg_right hcomb2
    (by positivity : 0 ≤ (10 * Real.sqrt (k : ℝ) / δ) ^ k * Real.exp ((ℓ : ℝ) * (δ ^ 2 / (k : ℝ))))
  have hlhs_simp : (1 / 2 : ℝ) * (δ / (10 * Real.sqrt (k : ℝ))) ^ k *
      Real.exp (-((ℓ : ℝ) * (δ ^ 2 / (k : ℝ)))) * (2 * (T : ℝ) * (L : ℝ)) *
      ((10 * Real.sqrt (k : ℝ) / δ) ^ k * Real.exp ((ℓ : ℝ) * (δ ^ 2 / (k : ℝ)))) =
      (T : ℝ) * (L : ℝ) := by
    calc (1 / 2 : ℝ) * (δ / (10 * Real.sqrt (k : ℝ))) ^ k *
          Real.exp (-((ℓ : ℝ) * (δ ^ 2 / (k : ℝ)))) * (2 * (T : ℝ) * (L : ℝ)) *
          ((10 * Real.sqrt (k : ℝ) / δ) ^ k * Real.exp ((ℓ : ℝ) * (δ ^ 2 / (k : ℝ))))
        = (T : ℝ) * (L : ℝ) *
            (((δ / (10 * Real.sqrt (k : ℝ))) ^ k * (10 * Real.sqrt (k : ℝ) / δ) ^ k) *
              (Real.exp (-((ℓ : ℝ) * (δ ^ 2 / (k : ℝ)))) * Real.exp ((ℓ : ℝ) * (δ ^ 2 / (k : ℝ))))) := by ring
      _ = (T : ℝ) * (L : ℝ) := by rw [hinv1, hinv2, mul_one, mul_one]
  rw [hlhs_simp] at hmul
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hLpos]
  exact hmul.trans_eq (by ring)

/-! ### Section 5: Lift from `ZMod p` to `Finset.Icc 1 N` and Asymptotic Parameter Selection -/

private lemma card_lift_zmod_ge {p N : ℕ} [Fact p.Prime] (B : Finset (ZMod p)) :
    ((N : ℝ) / (p : ℝ) - 1) * (B.card : ℝ) ≤
      (((Finset.Icc 1 N).filter fun (x : ℕ) => (x : ZMod p) ∈ B).card : ℝ) := by
  classical
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have hp_posR : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_pos
  set q : ℕ := N / p
  let A : Finset ℕ := (Finset.Icc 1 N).filter fun x => (x : ZMod p) ∈ B
  -- Map (r, u) ∈ Fin q × B to r * p + (if u.val = 0 then p else u.val) ∈ A
  let f : Fin q × ZMod p → ℕ := fun ⟨r, u⟩ => r.1 * p + (if u.val = 0 then p else u.val)
  have hf_mem : ∀ r : Fin q, ∀ u ∈ B, f (r, u) ∈ A := by
    intro r u hu
    rw [Finset.mem_filter, Finset.mem_Icc]
    have hval_lt : u.val < p := ZMod.val_lt u
    have hrem_pos : 1 ≤ (if u.val = 0 then p else u.val) := by
      split_ifs <;> omega
    have hrem_le : (if u.val = 0 then p else u.val) ≤ p := by
      split_ifs <;> omega
    have hqp : q * p ≤ N := Nat.div_mul_le_self N p
    have hleN : f (r, u) ≤ N := by
      have hr : r.1 + 1 ≤ q := r.2
      have h1 : (r.1 + 1) * p ≤ q * p := Nat.mul_le_mul_right p hr
      simp only [f]
      nlinarith
    have hge1 : 1 ≤ f (r, u) := by simp only [f]; omega
    have hmod : (f (r, u) : ZMod p) = u := by
      simp only [f, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, zero_add]
      split_ifs with h0
      · rw [ZMod.natCast_self, (ZMod.val_eq_zero u).mp h0]
      · exact ZMod.natCast_zmod_val u
    exact ⟨⟨hge1, hleN⟩, by rw [hmod]; exact hu⟩
  have hf_inj : Set.InjOn f ((((Finset.univ : Finset (Fin q)) ×ˢ B : Finset (Fin q × ZMod p)) : Set (Fin q × ZMod p))) := by
    intro ⟨r₁, u₁⟩ _ ⟨r₂, u₂⟩ _ hEq
    have hmod : u₁ = u₂ := by
      have h1 : (f (r₁, u₁) : ZMod p) = u₁ := by
        simp only [f, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, zero_add]
        split_ifs with h0
        · rw [ZMod.natCast_self, (ZMod.val_eq_zero u₁).mp h0]
        · exact ZMod.natCast_zmod_val u₁
      have h2 : (f (r₂, u₂) : ZMod p) = u₂ := by
        simp only [f, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, zero_add]
        split_ifs with h0
        · rw [ZMod.natCast_self, (ZMod.val_eq_zero u₂).mp h0]
        · exact ZMod.natCast_zmod_val u₂
      rw [← h1, hEq, h2]
    subst hmod
    have hr : r₁.1 = r₂.1 := by
      simp only [f] at hEq
      have : r₁.1 * p = r₂.1 * p := by omega
      exact Nat.eq_of_mul_eq_mul_right hp_pos this
    exact Prod.ext (Fin.ext hr) rfl
  have hcard_le : q * B.card ≤ A.card := by
    have himg : ((Finset.univ : Finset (Fin q)) ×ˢ B).image f ⊆ A := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨⟨r, u⟩, hru, rfl⟩
      exact hf_mem r u (Finset.mem_product.mp hru).2
    have h1 := Finset.card_le_card himg
    rw [Finset.card_image_of_injOn hf_inj, Finset.card_product, Finset.card_univ, Fintype.card_fin] at h1
    exact h1
  have hq_ge : (N : ℝ) / (p : ℝ) - 1 ≤ (q : ℝ) := by
    have hlt : N < (q + 1) * p := by
      have := Nat.lt_div_mul_add hp_pos (a := N)
      simpa [q, add_mul, one_mul] using this
    have hltR : (N : ℝ) < ((q : ℝ) + 1) * (p : ℝ) := by exact_mod_cast hlt
    rw [sub_le_iff_le_add, div_le_iff₀ hp_posR]
    linarith
  have hcardR : (q : ℝ) * (B.card : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast hcard_le
  nlinarith [Nat.cast_nonneg (α := ℝ) B.card]

private lemma ap_length_lift_le {p N T₀ : ℕ} [Fact p.Prime] (B : Finset (ZMod p))
    (hT₀ : 1 ≤ T₀)
    (hnoAP : ∀ x₀ d : ZMod p, d ≠ 0 →
      ¬ ∀ t : ℕ, t < T₀ → ∃ x ∈ B, ∃ y ∈ B, x + y = x₀ + (t : ZMod p) * d) :
    let A : Finset ℕ := (Finset.Icc 1 N).filter fun x => (x : ZMod p) ∈ B
    ∀ l : ℕ, (∃ s ⊆ ((A : Set ℕ) + (A : Set ℕ)), s.IsAPOfLength (l : ℕ∞)) →
      l ≤ max T₀ (2 * N / p + 2) := by
  intro A l ⟨s, hs_sub, a, d, hcard, hseq⟩
  by_cases hl1 : l ≤ 1
  · exact le_trans hl1 (le_trans hT₀ (le_max_left _ _))
  push Not at hl1
  have hd_ne : d ≠ 0 := by
    intro hd0
    subst hd0
    have hs_eq : s = {a} := by
      ext y
      rw [hseq]
      simp only [Set.mem_ofPred_eq, smul_zero, add_zero, Set.mem_singleton_iff]
      constructor
      · rintro ⟨n, _, rfl⟩; rfl
      · rintro rfl; exact ⟨0, by exact_mod_cast (by omega : 0 < l), rfl⟩
    rw [hs_eq, ENat.card_eq_coe_natCard, Nat.card_unique] at hcard
    have : 1 = l := by exact_mod_cast hcard
    omega
  have hmem_add : ∀ n : ℕ, n < l → ∃ x ∈ A, ∃ y ∈ A, x + y = a + n * d := by
    intro n hn
    have hmem_s : a + n * d ∈ s := by
      rw [hseq]
      exact ⟨n, by exact_mod_cast hn, by simp⟩
    have hmem_AA : a + n * d ∈ (A : Set ℕ) + (A : Set ℕ) := hs_sub hmem_s
    rcases Set.mem_add.mp hmem_AA with ⟨x, hx, y, hy, hxy⟩
    exact ⟨x, Finset.mem_coe.mp hx, y, Finset.mem_coe.mp hy, hxy⟩
  by_cases hdp : (d : ZMod p) ≠ 0
  · refine le_trans ?_ (le_max_left T₀ (2 * N / p + 2))
    by_contra hgt
    push Not at hgt
    apply hnoAP (a : ZMod p) (d : ZMod p) hdp
    intro t ht
    obtain ⟨x, hx, y, hy, hxy⟩ := hmem_add t (lt_trans ht hgt)
    refine ⟨(x : ZMod p), (Finset.mem_filter.mp hx).2, (y : ZMod p), (Finset.mem_filter.mp hy).2, ?_⟩
    have hcast : ((x + y : ℕ) : ZMod p) = ((a + t * d : ℕ) : ZMod p) := congr_arg Nat.cast hxy
    simpa [Nat.cast_add, Nat.cast_mul] using hcast
  · push Not at hdp
    refine le_trans ?_ (le_max_right T₀ (2 * N / p + 2))
    have hdvd : p ∣ d := (ZMod.natCast_eq_zero_iff d p).mp hdp
    have hple : p ≤ d := Nat.le_of_dvd (Nat.pos_of_ne_zero hd_ne) hdvd
    obtain ⟨x, hx, y, hy, hxy⟩ := hmem_add (l - 1) (by omega)
    have hxle : x ≤ N := (Finset.mem_Icc.mp (Finset.mem_filter.mp hx).1).2
    have hyle : y ≤ N := (Finset.mem_Icc.mp (Finset.mem_filter.mp hy).1).2
    have hprod : (l - 1) * p ≤ 2 * N := by
      calc (l - 1) * p ≤ (l - 1) * d := Nat.mul_le_mul_left (l - 1) hple
        _ ≤ a + (l - 1) * d := Nat.le_add_left _ _
        _ = x + y := hxy.symm
        _ ≤ 2 * N := by omega
    have hp_pos : 0 < p := (Fact.out : p.Prime).pos
    have hdiv : l - 1 ≤ 2 * N / p := (Nat.le_div_iff_mul_le hp_pos).mpr hprod
    omega

private lemma guaranteedMaxAPLength_le_of_zmod {p N T₀ : ℕ} [Fact p.Prime] {α : ℝ}
    (B : Finset (ZMod p)) (hT₀ : 1 ≤ T₀)
    (hdens : α * (N : ℝ) ≤ ((N : ℝ) / (p : ℝ) - 1) * (B.card : ℝ))
    (hnoAP : ∀ x₀ d : ZMod p, d ≠ 0 →
      ¬ ∀ t : ℕ, t < T₀ → ∃ x ∈ B, ∃ y ∈ B, x + y = x₀ + (t : ZMod p) * d) :
    Green51.guaranteedMaxAPLength N α ≤ max T₀ (2 * N / p + 2) := by
  classical
  let A : Finset ℕ := (Finset.Icc 1 N).filter fun x => (x : ZMod p) ∈ B
  have hA_sub : A ⊆ Finset.Icc 1 N := Finset.filter_subset _ _
  have hA_card : α * (N : ℝ) ≤ (A.card : ℝ) := hdens.trans (card_lift_zmod_ge B)
  have hle_sInf : Green51.guaranteedMaxAPLength N α ≤
      sSup {l : ℕ | ∃ s ⊆ ((A : Set ℕ) + (A : Set ℕ)), s.IsAPOfLength (l : ℕ∞)} := by
    unfold Green51.guaranteedMaxAPLength
    refine Nat.sInf_le ?_
    exact ⟨A, hA_sub, hA_card, rfl⟩
  refine hle_sInf.trans ?_
  refine csSup_le ?_ ?_
  · refine ⟨0, ∅, Set.empty_subset _, 0, 0, ?_, ?_⟩
    · simp
    · ext x; simp
  · intro l hl
    exact ap_length_lift_le B hT₀ hnoAP l hl

/-! #### Asymptotic Helper and Main Theorem -/

private lemma eventually_mul_rpow_log_le_rpow (C ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ x : ℝ in Filter.atTop,
      C * x ^ (2 / 3 : ℝ) * Real.log x ≤ x ^ (2 / 3 + ε : ℝ) := by
  have hlo := isLittleO_log_rpow_atTop hε
  have hev : ∀ᶠ x : ℝ in Filter.atTop, ‖Real.log x‖ ≤ (1 / (max |C| 1)) * ‖x ^ ε‖ :=
    hlo.bound (by positivity)
  filter_upwards [hev, Filter.eventually_gt_atTop (1 : ℝ)] with x hx hx1
  have hx0 : 0 < x := by linarith
  have hlog_nonneg : 0 ≤ Real.log x := Real.log_nonneg (le_of_lt hx1)
  have hrpow_pos : 0 < x ^ ε := Real.rpow_pos_of_pos hx0 ε
  rw [Real.norm_of_nonneg hlog_nonneg, Real.norm_of_nonneg (le_of_lt hrpow_pos)] at hx
  have hC_le : C ≤ max |C| 1 := (le_abs_self C).trans (le_max_left _ _)
  have hmax_pos : (0 : ℝ) < max |C| 1 := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hClog : C * Real.log x ≤ x ^ ε := by
    calc C * Real.log x ≤ (max |C| 1) * Real.log x :=
          mul_le_mul_of_nonneg_right hC_le hlog_nonneg
      _ ≤ (max |C| 1) * ((1 / max |C| 1) * x ^ ε) :=
          mul_le_mul_of_nonneg_left hx (le_of_lt hmax_pos)
      _ = x ^ ε := by field_simp [ne_of_gt hmax_pos]
  calc C * x ^ (2 / 3 : ℝ) * Real.log x
      = x ^ (2 / 3 : ℝ) * (C * Real.log x) := by ring
    _ ≤ x ^ (2 / 3 : ℝ) * x ^ ε :=
        mul_le_mul_of_nonneg_left hClog (Real.rpow_nonneg (le_of_lt hx0) _)
    _ = x ^ (2 / 3 + ε : ℝ) := (Real.rpow_add hx0 (2 / 3 : ℝ) ε).symm

set_option maxHeartbeats 400000 in
private lemma main_upper_ap_for_prime {p : ℕ} [Fact p.Prime] {γ δ : ℝ}
    (hγ_pos : 0 < γ) (hγ_lt : γ < 1 / 8)
    (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1)
    (C₁ : ℕ) (hC₁_pos : 1 ≤ C₁) (hC₁_γ : 16 / γ ^ 2 ≤ 2 * (C₁ : ℝ) / 5)
    (hC₁_δ : (C₁ : ℝ) * δ ^ 2 ≤ 1 / 2)
    (C_bound : ℝ) (_hC_bound : 0 < C_bound)
    (hx_large : ∀ (x : ℝ), x = Real.log (p : ℝ) →
      100 ≤ x ∧
      let k : ℕ := Nat.floor (x ^ (2 / 3 : ℝ))
      let m : ℕ := Nat.floor ((δ / 4) * Real.sqrt (k : ℝ))
      let M₁ : ℕ := C₁ * k
      let M₂ : ℕ := Nat.ceil ((4 / δ ^ 2) * (k : ℝ) * Real.log ((k : ℝ) + 2)) + 1
      let K₀ : ℕ := max (2 * M₁) (2 * M₂ + 1)
      let ℓ : ℕ := Nat.ceil ((4 * (k : ℝ) / δ ^ 2) * ((k : ℝ) * Real.log (10 * Real.sqrt (k : ℝ) / δ) + 1)) + 1
      let K : ℕ := 2 * ℓ
      let L : ℕ := Nat.floor (Real.exp (x * ((m : ℝ) / ((m : ℝ) + 1)) - (k : ℝ) * Real.log (2 * (K : ℝ) + 1) - 2))
      2 ≤ k ∧ 1 ≤ m ∧ 2 * m ≤ k ∧ m + 1 ≤ k ∧
      64 * (C₁ : ℝ) / γ ≤ (k : ℝ) ∧
      4 * ((M₂ : ℝ) + 1) ≤ γ * ((k : ℝ) + 2) ^ 4 ∧
      2 * K₀ < p ∧ 2 * K < p ∧
      (k : ℝ) * Real.log (2 * (K₀ : ℝ) + 1) + 1 < x ∧
      1 ≤ L ∧
      x / ((m : ℝ) + 1) + (k : ℝ) * Real.log (2 * (K : ℝ) + 1) + 3 +
        (k : ℝ) * Real.log (10 * Real.sqrt (k : ℝ) / δ) +
        (ℓ : ℝ) * (δ ^ 2 / (k : ℝ)) ≤ C_bound * x ^ (2 / 3 : ℝ) * Real.log x) :
    ∃ B : Finset (ZMod p),
      (1 / 2 - 2 * γ) * (p : ℝ) ≤ (B.card : ℝ) ∧
      ∃ T₀ : ℕ, 1 ≤ T₀ ∧ (T₀ : ℝ) ≤ Real.exp (C_bound * (Real.log (p : ℝ)) ^ (2 / 3 : ℝ) * Real.log (Real.log (p : ℝ))) + 1 ∧
        ∀ x₀ d : ZMod p, d ≠ 0 →
          ¬ ∀ t : ℕ, t < T₀ → ∃ x ∈ B, ∃ y ∈ B, x + y = x₀ + (t : ZMod p) * d := by
  classical
  set x : ℝ := Real.log (p : ℝ)
  obtain ⟨hx100, hk2, hm1, h2mk, hmk1, hk_C1, hM2_γ, h2K0p, h2Kp, hbad1_log, hL1, hT_log⟩ :=
    hx_large x rfl
  set k : ℕ := Nat.floor (x ^ (2 / 3 : ℝ))
  set m : ℕ := Nat.floor ((δ / 4) * Real.sqrt (k : ℝ))
  set M₁ : ℕ := C₁ * k
  set M₂ : ℕ := Nat.ceil ((4 / δ ^ 2) * (k : ℝ) * Real.log ((k : ℝ) + 2)) + 1
  set K₀ : ℕ := max (2 * M₁) (2 * M₂ + 1)
  set ℓ : ℕ := Nat.ceil ((4 * (k : ℝ) / δ ^ 2) * ((k : ℝ) * Real.log (10 * Real.sqrt (k : ℝ) / δ) + 1)) + 1
  set K : ℕ := 2 * ℓ
  set L : ℕ := Nat.floor (Real.exp (x * ((m : ℝ) / ((m : ℝ) + 1)) - (k : ℝ) * Real.log (2 * (K : ℝ) + 1) - 2))
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hexp_x : Real.exp x = (p : ℝ) := Real.exp_log hp_pos
  -- Verify hbad1 and hbad2 for exists_good_tuple
  have hbad1 : (2 * K₀ + 1) ^ k * 2 < p := by
    have hltR : ((2 * K₀ + 1 : ℕ) : ℝ) ^ k * 2 < (p : ℝ) := by
      have hpos : (0 : ℝ) < 2 * (K₀ : ℝ) + 1 := by positivity
      have h1 : Real.log (((2 * K₀ + 1 : ℕ) : ℝ) ^ k * 2) < x := by
        rw [Real.log_mul (by positivity) (by norm_num), Real.log_pow]
        have hlog2 : Real.log 2 < 1 := by
          have := Real.log_two_lt_d9; linarith
        push_cast; linarith
      have h2 := Real.exp_lt_exp.mpr h1
      rwa [Real.exp_log (by positivity), hexp_x] at h2
    exact_mod_cast hltR
  have hbad2 : (2 * K + 1) ^ (k * (m + 1)) * (2 * L + 1) ^ (m + 1) * 2 < p ^ m := by
    have hltR : ((2 * K + 1 : ℕ) : ℝ) ^ (k * (m + 1)) * ((2 * L + 1 : ℕ) : ℝ) ^ (m + 1) * 2 < (p : ℝ) ^ m := by
      have h2L1_le : ((2 * L + 1 : ℕ) : ℝ) ≤
          3 * Real.exp (x * ((m : ℝ) / ((m : ℝ) + 1)) - (k : ℝ) * Real.log (2 * (K : ℝ) + 1) - 2) := by
        have hL_le : (L : ℝ) ≤ Real.exp (x * ((m : ℝ) / ((m : ℝ) + 1)) - (k : ℝ) * Real.log (2 * (K : ℝ) + 1) - 2) :=
          Nat.floor_le (Real.exp_nonneg _)
        have hL1R : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL1
        push_cast; linarith
      have hlog3 : Real.log 3 < 1.15 := by
        have : (3 : ℝ) < Real.exp 1.15 := by
          have := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1.15) 4
          simp [Finset.sum_range_succ, Nat.factorial] at this
          linarith
        exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr this
      have hlog2 : Real.log 2 < 0.7 := by
        have := Real.log_two_lt_d9; linarith
      have hlog_lhs : Real.log (((2 * K + 1 : ℕ) : ℝ) ^ (k * (m + 1)) * ((2 * L + 1 : ℕ) : ℝ) ^ (m + 1) * 2) <
          (m : ℝ) * x := by
        rw [Real.log_mul (by positivity) (by norm_num),
          Real.log_mul (by positivity) (by positivity),
          Real.log_pow, Real.log_pow]
        have hlog2L1 : Real.log ((2 * L + 1 : ℕ) : ℝ) ≤
            Real.log 3 + (x * ((m : ℝ) / ((m : ℝ) + 1)) - (k : ℝ) * Real.log (2 * (K : ℝ) + 1) - 2) := by
          calc Real.log ((2 * L + 1 : ℕ) : ℝ)
              ≤ Real.log (3 * Real.exp (x * ((m : ℝ) / ((m : ℝ) + 1)) - (k : ℝ) * Real.log (2 * (K : ℝ) + 1) - 2)) :=
                Real.log_le_log (by positivity) h2L1_le
            _ = Real.log 3 + (x * ((m : ℝ) / ((m : ℝ) + 1)) - (k : ℝ) * Real.log (2 * (K : ℝ) + 1) - 2) := by
                rw [Real.log_mul (by norm_num) (ne_of_gt (Real.exp_pos _)), Real.log_exp]
        have hm1R : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
        have hm_eq : ((m + 1 : ℕ) : ℝ) * (x * ((m : ℝ) / ((m : ℝ) + 1))) = (m : ℝ) * x := by
          push_cast
          have hne : (m : ℝ) + 1 ≠ 0 := by positivity
          field_simp [hne]
        have hmul_le := mul_le_mul_of_nonneg_left hlog2L1 (by positivity : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ))
        have hcastK : ((2 * K + 1 : ℕ) : ℝ) = 2 * (K : ℝ) + 1 := by push_cast; ring
        have hcastkm : ((k * (m + 1) : ℕ) : ℝ) = (k : ℝ) * ((m + 1 : ℕ) : ℝ) := by push_cast; ring
        rw [hcastK, hcastkm]
        have hcalc : (k : ℝ) * ((m + 1 : ℕ) : ℝ) * Real.log (2 * (K : ℝ) + 1) +
            ((m + 1 : ℕ) : ℝ) * (Real.log 3 + (x * ((m : ℝ) / ((m : ℝ) + 1)) -
              (k : ℝ) * Real.log (2 * (K : ℝ) + 1) - 2)) =
            (m : ℝ) * x + ((m : ℝ) + 1) * (Real.log 3 - 2) := by
          have : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
          rw [← hm_eq]
          linarith [show ((m + 1 : ℕ) : ℝ) * (Real.log 3 + (x * ((m : ℝ) / ((m : ℝ) + 1)) -
              (k : ℝ) * Real.log (2 * (K : ℝ) + 1) - 2)) =
              ((m + 1 : ℕ) : ℝ) * (x * ((m : ℝ) / ((m : ℝ) + 1))) -
              (k : ℝ) * ((m + 1 : ℕ) : ℝ) * Real.log (2 * (K : ℝ) + 1) +
              ((m : ℝ) + 1) * (Real.log 3 - 2) by rw [this]; ring]
        nlinarith
      have hexp_lt := Real.exp_lt_exp.mpr hlog_lhs
      rw [Real.exp_log (by positivity), Real.exp_nat_mul, hexp_x] at hexp_lt
      exact hexp_lt
    exact_mod_cast hltR
  obtain ⟨a, ha_indep, ha_qs⟩ := exists_good_tuple (by omega : 1 ≤ k) hmk1 h2K0p h2Kp hbad1 hbad2
  set Q : ℝ := δ * Real.sqrt (k : ℝ)
  have hk_posR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hQ_pos : 0 < Q := by positivity
  have hQ_le : Q ≤ (k : ℝ) := by
    have hsqrt_le : Real.sqrt (k : ℝ) ≤ (k : ℝ) := by
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
      rw [Real.sqrt_le_iff]
      exact ⟨by positivity, by nlinarith⟩
    calc Q = δ * Real.sqrt (k : ℝ) := rfl
      _ ≤ 1 * (k : ℝ) := mul_le_mul hδ_le hsqrt_le (Real.sqrt_nonneg _) (by norm_num)
      _ = (k : ℝ) := one_mul _
  have hQ_small : (M₁ : ℝ) * Q ^ 2 / (k : ℝ) ^ 2 ≤ 1 / 2 := by
    have heq : (M₁ : ℝ) * Q ^ 2 / (k : ℝ) ^ 2 = (C₁ : ℝ) * δ ^ 2 := by
      simp only [M₁, Q, Nat.cast_mul, mul_pow, Real.sq_sqrt (le_of_lt hk_posR)]
      field_simp [ne_of_gt hk_posR]
    rw [heq]; exact hC₁_δ
  have hSB : 2 * (1 / Real.sqrt (1 + 2 * (M₁ : ℝ) / (5 * (k : ℝ))) + 16 * (M₁ : ℝ) / (k : ℝ) ^ 2) ≤ γ := by
    have hM1k : 2 * (M₁ : ℝ) / (5 * (k : ℝ)) = 2 * (C₁ : ℝ) / 5 := by
      simp only [M₁, Nat.cast_mul]; field_simp [ne_of_gt hk_posR]
    have h1 : 1 / Real.sqrt (1 + 2 * (M₁ : ℝ) / (5 * (k : ℝ))) ≤ γ / 4 := by
      rw [hM1k, div_le_iff₀ (Real.sqrt_pos.mpr (by positivity))]
      have hsq : (4 / γ) ^ 2 ≤ 1 + 2 * (C₁ : ℝ) / 5 := by
        rw [div_pow]; norm_num; linarith
      have hsqrt_ge : 4 / γ ≤ Real.sqrt (1 + 2 * (C₁ : ℝ) / 5) :=
        (Real.le_sqrt (by positivity) (by positivity)).mpr hsq
      have hmul := mul_le_mul_of_nonneg_left hsqrt_ge (le_of_lt (by positivity : (0 : ℝ) < γ / 4))
      have hsimp : γ / 4 * (4 / γ) = 1 := by field_simp [ne_of_gt hγ_pos]
      linarith
    have h2 : 16 * (M₁ : ℝ) / (k : ℝ) ^ 2 ≤ γ / 4 := by
      have hsimp : 16 * (M₁ : ℝ) / (k : ℝ) ^ 2 = 16 * (C₁ : ℝ) / (k : ℝ) := by
        simp only [M₁, Nat.cast_mul]; field_simp [ne_of_gt hk_posR]
      rw [hsimp, div_le_iff₀ hk_posR]
      have hmul := mul_le_mul_of_nonneg_left hk_C1 (le_of_lt hγ_pos)
      have hsimp2 : γ * (64 * (C₁ : ℝ) / γ) = 64 * (C₁ : ℝ) := by field_simp [ne_of_gt hγ_pos]
      linarith
    linarith
  have hTail : 4 * ((M₂ : ℝ) + 1) * Real.exp (-(M₂ : ℝ) * (Q / (k : ℝ)) ^ 2) ≤ γ := by
    have hM2_ge : (4 / δ ^ 2) * (k : ℝ) * Real.log ((k : ℝ) + 2) ≤ (M₂ : ℝ) := by
      have h1 : (Nat.ceil ((4 / δ ^ 2) * (k : ℝ) * Real.log ((k : ℝ) + 2)) : ℝ) ≤ (M₂ : ℝ) := by
        simp only [M₂, Nat.cast_add, Nat.cast_one]; linarith
      exact (Nat.le_ceil _).trans h1
    have hq2 : (Q / (k : ℝ)) ^ 2 = δ ^ 2 / (k : ℝ) := by
      simp only [Q, div_pow, mul_pow, Real.sq_sqrt (le_of_lt hk_posR)]
      field_simp [ne_of_gt hk_posR]
    have hexp_arg : 4 * Real.log ((k : ℝ) + 2) ≤ (M₂ : ℝ) * (Q / (k : ℝ)) ^ 2 := by
      rw [hq2]
      have hmul := mul_le_mul_of_nonneg_right hM2_ge (by positivity : (0 : ℝ) ≤ δ ^ 2 / (k : ℝ))
      have hsimp : (4 / δ ^ 2) * (k : ℝ) * Real.log ((k : ℝ) + 2) * (δ ^ 2 / (k : ℝ)) =
          4 * Real.log ((k : ℝ) + 2) := by
        field_simp [ne_of_gt hδ_pos, ne_of_gt hk_posR]
      linarith
    have hexp_le : Real.exp (-(M₂ : ℝ) * (Q / (k : ℝ)) ^ 2) ≤ 1 / ((k : ℝ) + 2) ^ 4 := by
      have h1 : Real.exp (-(M₂ : ℝ) * (Q / (k : ℝ)) ^ 2) ≤ Real.exp (-(4 * Real.log ((k : ℝ) + 2))) :=
        Real.exp_le_exp.mpr (by linarith)
      have h2 : Real.exp (-(4 * Real.log ((k : ℝ) + 2))) = 1 / ((k : ℝ) + 2) ^ 4 := by
        rw [Real.exp_neg, show (4 : ℝ) * Real.log ((k : ℝ) + 2) = ((4 : ℕ) : ℝ) * Real.log ((k : ℝ) + 2) by norm_num,
          Real.exp_nat_mul, Real.exp_log (by positivity), one_div]
      linarith
    calc 4 * ((M₂ : ℝ) + 1) * Real.exp (-(M₂ : ℝ) * (Q / (k : ℝ)) ^ 2)
        ≤ 4 * ((M₂ : ℝ) + 1) * (1 / ((k : ℝ) + 2) ^ 4) :=
          mul_le_mul_of_nonneg_left hexp_le (by positivity)
      _ = 4 * ((M₂ : ℝ) + 1) / ((k : ℝ) + 2) ^ 4 := by ring
      _ ≤ γ := (div_le_iff₀ (by positivity)).mpr hM2_γ
  let B : Finset (ZMod p) := Finset.univ.filter fun u => Q < fCos a u
  have hM₁_pos : 1 ≤ M₁ := Nat.mul_pos hC₁_pos (by omega : 0 < k)
  have hB_card : (1 / 2 - 2 * γ) * (p : ℝ) ≤ (B.card : ℝ) :=
    card_B_ge a ha_indep (by omega) hM₁_pos (le_max_left _ _) (le_max_right _ _)
      hQ_pos hQ_le hQ_small hSB hTail
  -- Set T₀ = ⌊exp(C_bound * x^(2/3) * log x)⌋ + 1
  set T₀ : ℕ := Nat.floor (Real.exp (C_bound * x ^ (2 / 3 : ℝ) * Real.log x)) + 1
  have hT₀_pos : 1 ≤ T₀ := by omega
  have hT₀_ub : (T₀ : ℝ) ≤ Real.exp (C_bound * x ^ (2 / 3 : ℝ) * Real.log x) + 1 := by
    simp only [T₀, Nat.cast_add, Nat.cast_one]
    linarith [Nat.floor_le (Real.exp_nonneg (C_bound * x ^ (2 / 3 : ℝ) * Real.log x))]
  have hT₀_gt : Real.exp (C_bound * x ^ (2 / 3 : ℝ) * Real.log x) < (T₀ : ℝ) := by
    simp only [T₀, Nat.cast_add, Nat.cast_one]
    exact Nat.lt_floor_add_one _
  refine ⟨B, hB_card, T₀, hT₀_pos, hT₀_ub, fun x₀ d hd hAP => ?_⟩
  have hQm : 2 * (m : ℝ) + δ * Real.sqrt (k : ℝ) ≤ 2 * Q := by
    have hm_le : (m : ℝ) ≤ (δ / 4) * Real.sqrt (k : ℝ) := Nat.floor_le (by positivity)
    simp only [Q]; linarith
  have hℓ_large : Real.exp (-(ℓ : ℝ) * (δ ^ 2 / (4 * (k : ℝ)))) ≤
      (1 / 2 : ℝ) * (Real.sqrt (δ ^ 2 / (4 * (k : ℝ))) / 5) ^ k := by
    have hℓ_ge : (4 * (k : ℝ) / δ ^ 2) * ((k : ℝ) * Real.log (10 * Real.sqrt (k : ℝ) / δ) + 1) ≤ (ℓ : ℝ) := by
      have h1 : (Nat.ceil ((4 * (k : ℝ) / δ ^ 2) * ((k : ℝ) * Real.log (10 * Real.sqrt (k : ℝ) / δ) + 1)) : ℝ) ≤ (ℓ : ℝ) := by
        simp only [ℓ, Nat.cast_add, Nat.cast_one]; linarith
      exact (Nat.le_ceil _).trans h1
    have hmul := mul_le_mul_of_nonneg_right hℓ_ge (by positivity : (0 : ℝ) ≤ δ ^ 2 / (4 * (k : ℝ)))
    have hsimp : (4 * (k : ℝ) / δ ^ 2) * ((k : ℝ) * Real.log (10 * Real.sqrt (k : ℝ) / δ) + 1) *
        (δ ^ 2 / (4 * (k : ℝ))) = (k : ℝ) * Real.log (10 * Real.sqrt (k : ℝ) / δ) + 1 := by
      field_simp [ne_of_gt hδ_pos, ne_of_gt hk_posR]
    have hlog2 : Real.log 2 ≤ 1 := le_of_lt (by linarith [Real.log_two_lt_d9])
    have harg : (k : ℝ) * Real.log (10 * Real.sqrt (k : ℝ) / δ) + Real.log 2 ≤
        (ℓ : ℝ) * (δ ^ 2 / (4 * (k : ℝ))) := by linarith
    have hexp_le : Real.exp (-(ℓ : ℝ) * (δ ^ 2 / (4 * (k : ℝ)))) ≤
        Real.exp (-((k : ℝ) * Real.log (10 * Real.sqrt (k : ℝ) / δ) + Real.log 2)) :=
      Real.exp_le_exp.mpr (by linarith)
    have hrhs_eq : Real.exp (-((k : ℝ) * Real.log (10 * Real.sqrt (k : ℝ) / δ) + Real.log 2)) =
        (1 / 2 : ℝ) * (Real.sqrt (δ ^ 2 / (4 * (k : ℝ))) / 5) ^ k := by
      have hsqrt_eq : Real.sqrt (δ ^ 2 / (4 * (k : ℝ))) / 5 = (10 * Real.sqrt (k : ℝ) / δ)⁻¹ := by
        rw [Real.sqrt_div (sq_nonneg δ), Real.sqrt_sq (le_of_lt hδ_pos),
          Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by norm_num]
        have h1 : δ ≠ 0 := ne_of_gt hδ_pos
        have h2 : Real.sqrt (k : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hk_posR)
        field_simp [h1, h2]; ring
      rw [hsqrt_eq, Real.exp_neg, Real.exp_add, Real.exp_nat_mul,
        Real.exp_log (by positivity), Real.exp_log (by norm_num), mul_inv, inv_pow, mul_comm, one_div]
    linarith
  have hAP' : ∀ t : ℕ, t < T₀ → ∃ u v : ZMod p, Q < fCos a u ∧ Q < fCos a v ∧
      u + v = x₀ + (t : ZMod p) * d := by
    intro t ht
    obtain ⟨u, hu, v, hv, huv⟩ := hAP t ht
    exact ⟨u, v, (Finset.mem_filter.mp hu).2, (Finset.mem_filter.mp hv).2, huv⟩
  have hδ2_le : δ ^ 2 ≤ 2 := by
    have h1 : δ ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ (le_of_lt hδ_pos) hδ_le 2
    linarith
  have hT_ub := ap_length_bound_zmod a x₀ d hL1 hT₀_pos hk2 h2mk (ha_qs d hd) hδ_pos
    hδ2_le hQm hℓ_large hAP'
  -- Bound RHS of hT_ub by exp(C_bound * x^(2/3) * log x)
  have hL_lb : (1 / 2 : ℝ) * Real.exp (x * ((m : ℝ) / ((m : ℝ) + 1)) - (k : ℝ) * Real.log (2 * (K : ℝ) + 1) - 2) ≤ (L : ℝ) := by
    have hlt := Nat.lt_floor_add_one (Real.exp (x * ((m : ℝ) / ((m : ℝ) + 1)) - (k : ℝ) * Real.log (2 * (K : ℝ) + 1) - 2))
    have hL1R : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL1
    linarith
  have hpL_le : (p : ℝ) / (L : ℝ) ≤
      Real.exp (x / ((m : ℝ) + 1) + (k : ℝ) * Real.log (2 * (K : ℝ) + 1) + 3) := by
    have h1 : (p : ℝ) / (L : ℝ) ≤
        2 * Real.exp (x / ((m : ℝ) + 1) + (k : ℝ) * Real.log (2 * (K : ℝ) + 1) + 2) := by
      have hL_posR : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
      rw [div_le_iff₀ hL_posR]
      calc (p : ℝ) = Real.exp x := hexp_x.symm
        _ = 2 * Real.exp (x / ((m : ℝ) + 1) + (k : ℝ) * Real.log (2 * (K : ℝ) + 1) + 2) *
            ((1 / 2 : ℝ) * Real.exp (x * ((m : ℝ) / ((m : ℝ) + 1)) - (k : ℝ) * Real.log (2 * (K : ℝ) + 1) - 2)) := by
              rw [mul_assoc, mul_left_comm (Real.exp _), ← mul_assoc,
                show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, one_mul, ← Real.exp_add]
              congr 1
              have hne : (m : ℝ) + 1 ≠ 0 := by positivity
              field_simp [hne]; ring
        _ ≤ 2 * Real.exp (x / ((m : ℝ) + 1) + (k : ℝ) * Real.log (2 * (K : ℝ) + 1) + 2) * (L : ℝ) :=
            mul_le_mul_of_nonneg_left hL_lb (by positivity)
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    calc (p : ℝ) / (L : ℝ)
        ≤ 2 * Real.exp (x / ((m : ℝ) + 1) + (k : ℝ) * Real.log (2 * (K : ℝ) + 1) + 2) := h1
      _ ≤ Real.exp 1 * Real.exp (x / ((m : ℝ) + 1) + (k : ℝ) * Real.log (2 * (K : ℝ) + 1) + 2) :=
          mul_le_mul_of_nonneg_right h2 (Real.exp_nonneg _)
      _ = Real.exp (x / ((m : ℝ) + 1) + (k : ℝ) * Real.log (2 * (K : ℝ) + 1) + 3) := by
          rw [← Real.exp_add]; congr 1; ring
  have hRHS_le : ((p : ℝ) / (L : ℝ)) * (10 * Real.sqrt (k : ℝ) / δ) ^ k *
      Real.exp ((ℓ : ℝ) * (δ ^ 2 / (k : ℝ))) ≤
      Real.exp (C_bound * x ^ (2 / 3 : ℝ) * Real.log x) := by
    have hpow_eq : (10 * Real.sqrt (k : ℝ) / δ) ^ k =
        Real.exp ((k : ℝ) * Real.log (10 * Real.sqrt (k : ℝ) / δ)) := by
      rw [Real.exp_nat_mul, Real.exp_log (by positivity)]
    rw [hpow_eq]
    calc ((p : ℝ) / (L : ℝ)) * Real.exp ((k : ℝ) * Real.log (10 * Real.sqrt (k : ℝ) / δ)) *
          Real.exp ((ℓ : ℝ) * (δ ^ 2 / (k : ℝ)))
        ≤ Real.exp (x / ((m : ℝ) + 1) + (k : ℝ) * Real.log (2 * (K : ℝ) + 1) + 3) *
            Real.exp ((k : ℝ) * Real.log (10 * Real.sqrt (k : ℝ) / δ)) *
            Real.exp ((ℓ : ℝ) * (δ ^ 2 / (k : ℝ))) := by
          gcongr
      _ = Real.exp (x / ((m : ℝ) + 1) + (k : ℝ) * Real.log (2 * (K : ℝ) + 1) + 3 +
            (k : ℝ) * Real.log (10 * Real.sqrt (k : ℝ) / δ) +
            (ℓ : ℝ) * (δ ^ 2 / (k : ℝ))) := by
          rw [← Real.exp_add, ← Real.exp_add]
      _ ≤ Real.exp (C_bound * x ^ (2 / 3 : ℝ) * Real.log x) := Real.exp_le_exp.mpr hT_log
  linarith

end Ruzsa1991

set_option maxHeartbeats 800000 in
private lemma eventually_ruzsa_params {γ δ ε C_bound : ℝ} {M C₁ : ℕ}
    (hγ_pos : 0 < γ) (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1) (hε : 0 < ε)
    (hC_bound_eq : C_bound = 100 / δ + 100) :
    ∀ᶠ x : ℝ in atTop,
      100 ≤ x ∧
      let k : ℕ := Nat.floor (x ^ (2 / 3 : ℝ))
      let m : ℕ := Nat.floor ((δ / 4) * Real.sqrt (k : ℝ))
      let M₁ : ℕ := C₁ * k
      let M₂ : ℕ := Nat.ceil ((4 / δ ^ 2) * (k : ℝ) * Real.log ((k : ℝ) + 2)) + 1
      let K₀ : ℕ := max (2 * M₁) (2 * M₂ + 1)
      let ℓ : ℕ := Nat.ceil ((4 * (k : ℝ) / δ ^ 2) * ((k : ℝ) * Real.log (10 * Real.sqrt (k : ℝ) / δ) + 1)) + 1
      let K : ℕ := 2 * ℓ
      let L : ℕ := Nat.floor (Real.exp (x * ((m : ℝ) / ((m : ℝ) + 1)) - (k : ℝ) * Real.log (2 * (K : ℝ) + 1) - 2))
      2 ≤ k ∧ 1 ≤ m ∧ 2 * m ≤ k ∧ m + 1 ≤ k ∧
      64 * (C₁ : ℝ) / γ ≤ (k : ℝ) ∧
      4 * ((M₂ : ℝ) + 1) ≤ γ * ((k : ℝ) + 2) ^ 4 ∧
      (2 * K₀ : ℝ) < Real.exp x ∧ (2 * K : ℝ) < Real.exp x ∧
      (k : ℝ) * Real.log (2 * (K₀ : ℝ) + 1) + 1 < x ∧
      1 ≤ L ∧
      x / ((m : ℝ) + 1) + (k : ℝ) * Real.log (2 * (K : ℝ) + 1) + 3 +
        (k : ℝ) * Real.log (10 * Real.sqrt (k : ℝ) / δ) +
        (ℓ : ℝ) * (δ ^ 2 / (k : ℝ)) ≤ C_bound * x ^ (2 / 3 : ℝ) * Real.log x ∧
      C_bound * x ^ (2 / 3 : ℝ) * Real.log x + 1 ≤ x ^ (2 / 3 + ε : ℝ) ∧
      ((4 * M + 2 : ℕ) : ℝ) ≤ Real.exp (x ^ (2 / 3 + ε : ℝ)) := by
    have hpow_lim : Filter.Tendsto (fun x : ℝ => x ^ (2 / 3 : ℝ)) atTop atTop :=
      tendsto_rpow_atTop (by norm_num)
    have hlog_lim : Filter.Tendsto Real.log atTop atTop := Real.tendsto_log_atTop
    have hlo_x : ∀ᶠ x : ℝ in atTop,
        (C_bound + 20) * x ^ (2 / 3 : ℝ) * Real.log x ≤ x ^ (2 / 3 + ε : ℝ) :=
      eventually_mul_rpow_log_le_rpow (C_bound + 20) ε hε
    have hlo_13 : ∀ᶠ x : ℝ in atTop,
        100 * x ^ (2 / 3 : ℝ) * Real.log x ≤ x / 4 := by
      have h1 := isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)
      have h2 := h1.bound (by norm_num : (0 : ℝ) < 1 / 400)
      filter_upwards [h2, Filter.eventually_gt_atTop (1 : ℝ)] with x hx hx1
      have hx0 : 0 < x := by linarith
      rw [Real.norm_of_nonneg (Real.log_nonneg (le_of_lt hx1)),
        Real.norm_of_nonneg (Real.rpow_nonneg (le_of_lt hx0) _)] at hx
      have hmul : x ^ (2 / 3 : ℝ) * x ^ (1 / 3 : ℝ) = x := by
        rw [← Real.rpow_add hx0]; norm_num
      have h3 := mul_le_mul_of_nonneg_left hx (Real.rpow_nonneg (le_of_lt hx0) (2 / 3 : ℝ))
      linarith
    -- Thresholds for k = ⌊x^(2/3)⌋
    have hk_big : ∀ᶠ x : ℝ in atTop,
        max (max 100 (64 * (C₁ : ℝ) / γ + 10))
          (max (64 / δ ^ 2 + 10) (max ((100 / (γ * δ ^ 2)) + 10) (100 * (C₁ : ℝ) + 100 / δ ^ 2 + 100))) ≤
          x ^ (2 / 3 : ℝ) :=
      hpow_lim.eventually_ge_atTop _
    have hlogx_big : ∀ᶠ x : ℝ in atTop,
        max 10 (Real.log ((4 * M + 2 : ℕ) : ℝ) + Real.log (100 / δ ^ 2 + 100 * (C₁ : ℝ) + 100) + 10) ≤
          Real.log x :=
      hlog_lim.eventually_ge_atTop _
    filter_upwards [Filter.eventually_ge_atTop (100 : ℝ), hk_big, hlogx_big, hlo_x, hlo_13] with
      x hx100 hkb hlb hlo hlo13
    set k : ℕ := Nat.floor (x ^ (2 / 3 : ℝ))
    set m : ℕ := Nat.floor ((δ / 4) * Real.sqrt (k : ℝ))
    set M₁ : ℕ := C₁ * k
    set M₂ : ℕ := Nat.ceil ((4 / δ ^ 2) * (k : ℝ) * Real.log ((k : ℝ) + 2)) + 1
    set K₀ : ℕ := max (2 * M₁) (2 * M₂ + 1)
    set ℓ : ℕ := Nat.ceil ((4 * (k : ℝ) / δ ^ 2) * ((k : ℝ) * Real.log (10 * Real.sqrt (k : ℝ) / δ) + 1)) + 1
    set K : ℕ := 2 * ℓ
    set L : ℕ := Nat.floor (Real.exp (x * ((m : ℝ) / ((m : ℝ) + 1)) - (k : ℝ) * Real.log (2 * (K : ℝ) + 1) - 2))
    have hx_pos : 0 < x := by linarith
    have hx23_pos : 0 < x ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hx_pos _
    have hlogx_ge10 : 10 ≤ Real.log x := le_trans (le_max_left _ _) hlb
    have hk_ge_all : max (max 100 (64 * (C₁ : ℝ) / γ + 10))
          (max (64 / δ ^ 2 + 10) (max ((100 / (γ * δ ^ 2)) + 10) (100 * (C₁ : ℝ) + 100 / δ ^ 2 + 100))) - 1 ≤ (k : ℝ) := by
      have := Nat.lt_floor_add_one (x ^ (2 / 3 : ℝ))
      linarith
    have hk_ge99 : (99 : ℝ) ≤ (k : ℝ) := by
      have h1 : (100 : ℝ) ≤ x ^ (2 / 3 : ℝ) :=
        le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hkb)
      have := Nat.lt_floor_add_one (x ^ (2 / 3 : ℝ))
      linarith only [h1, this]
    have hk_le_x23 : (k : ℝ) ≤ x ^ (2 / 3 : ℝ) := Nat.floor_le (le_of_lt hx23_pos)
    have hk_ge_half : x ^ (2 / 3 : ℝ) / 2 ≤ (k : ℝ) := by
      have := Nat.lt_floor_add_one (x ^ (2 / 3 : ℝ))
      linarith
    have hk2 : 2 ≤ k := by
      have : (2 : ℝ) ≤ (k : ℝ) := by linarith
      exact_mod_cast this
    have hk_C1 : 64 * (C₁ : ℝ) / γ ≤ (k : ℝ) := by
      have h1 : 64 * (C₁ : ℝ) / γ + 10 ≤ x ^ (2 / 3 : ℝ) :=
        le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hkb)
      have := Nat.lt_floor_add_one (x ^ (2 / 3 : ℝ))
      linarith
    have hk_δ : 64 / δ ^ 2 ≤ (k : ℝ) := by
      have h1 : 64 / δ ^ 2 + 10 ≤ x ^ (2 / 3 : ℝ) :=
        le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hkb)
      have := Nat.lt_floor_add_one (x ^ (2 / 3 : ℝ))
      linarith
    have hm1 : 1 ≤ m := by
      have hsqrt_ge : 8 / δ ≤ Real.sqrt (k : ℝ) := by
        rw [Real.le_sqrt (by positivity) (by positivity), div_pow]
        norm_num; exact hk_δ
      have h2 : (2 : ℝ) ≤ (δ / 4) * Real.sqrt (k : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_left hsqrt_ge (by positivity : (0 : ℝ) ≤ δ / 4)
        have hsimp : (δ / 4) * (8 / δ) = 2 := by field_simp [ne_of_gt hδ_pos]; ring
        linarith
      have : 2 ≤ m := Nat.le_floor h2
      omega
    have hm_le_quarter : (m : ℝ) ≤ (k : ℝ) / 4 := by
      have h1 : (m : ℝ) ≤ (δ / 4) * Real.sqrt (k : ℝ) := Nat.floor_le (by positivity)
      have h2 : Real.sqrt (k : ℝ) ≤ (k : ℝ) := by
        rw [Real.sqrt_le_iff]; exact ⟨by positivity, by nlinarith⟩
      have h3 : (δ / 4) * Real.sqrt (k : ℝ) ≤ (1 / 4) * (k : ℝ) := by nlinarith
      linarith
    have h2mk : 2 * m ≤ k := by
      have : (2 * m : ℝ) ≤ (k : ℝ) := by linarith
      exact_mod_cast this
    have hmk1 : m + 1 ≤ k := by omega
    -- Bound log(k + 2) ≤ log x
    have hlogk2_le : Real.log ((k : ℝ) + 2) ≤ Real.log x := by
      refine Real.log_le_log (by positivity) ?_
      have h1 : x ^ (2 / 3 : ℝ) ≤ x := by
        calc x ^ (2 / 3 : ℝ) ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
          _ = x := Real.rpow_one x
      -- Wait: x^(2/3) + 2 ≤ x for x ≥ 100!
      have h2 : x ^ (2 / 3 : ℝ) * x ^ (1 / 3 : ℝ) = x := by
        rw [← Real.rpow_add hx_pos]; norm_num
      have hx13 : (2 : ℝ) ≤ x ^ (1 / 3 : ℝ) := by
        have : (2 : ℝ) ^ (3 : ℝ) ≤ x := by norm_num; linarith
        have h3 := Real.rpow_le_rpow (by norm_num) this (by norm_num : (0 : ℝ) ≤ 1 / 3)
        rw [← Real.rpow_mul (by norm_num)] at h3
        norm_num at h3; exact h3
      nlinarith
    -- Bound M₂ ≤ (4 / δ^2 + 1) * k * log x + 2
    have hlogk2_nn : 0 ≤ Real.log ((k : ℝ) + 2) := Real.log_nonneg (by linarith)
    have hM2_arg_nn : 0 ≤ (4 / δ ^ 2) * (k : ℝ) * Real.log ((k : ℝ) + 2) :=
      mul_nonneg (mul_nonneg (by positivity) (Nat.cast_nonneg k)) hlogk2_nn
    have hM2_ub : (M₂ : ℝ) ≤ (4 / δ ^ 2) * (k : ℝ) * Real.log x + 2 := by
      have h1 : (M₂ : ℝ) < (4 / δ ^ 2) * (k : ℝ) * Real.log ((k : ℝ) + 2) + 2 := by
        simp only [M₂, Nat.cast_add, Nat.cast_one]
        linarith [Nat.ceil_lt_add_one hM2_arg_nn]
      have h2 : (4 / δ ^ 2) * (k : ℝ) * Real.log ((k : ℝ) + 2) ≤ (4 / δ ^ 2) * (k : ℝ) * Real.log x :=
        mul_le_mul_of_nonneg_left hlogk2_le (by positivity)
      linarith
    have hM2_γ : 4 * ((M₂ : ℝ) + 1) ≤ γ * ((k : ℝ) + 2) ^ 4 := by
      have hk_γδ : 100 / (γ * δ ^ 2) ≤ (k : ℝ) := by
        have h1 : 100 / (γ * δ ^ 2) + 10 ≤ x ^ (2 / 3 : ℝ) :=
          le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hkb))
        have := Nat.lt_floor_add_one (x ^ (2 / 3 : ℝ))
        linarith
      have hlog_le_k : Real.log ((k : ℝ) + 2) ≤ (k : ℝ) + 2 :=
        (Real.log_le_sub_one_of_pos (by positivity)).trans (sub_le_self _ zero_le_one)
      have hM2_le2 : (M₂ : ℝ) + 1 ≤ (4 / δ ^ 2 + 1) * ((k : ℝ) + 2) ^ 2 := by
        have h1 : (M₂ : ℝ) < (4 / δ ^ 2) * (k : ℝ) * Real.log ((k : ℝ) + 2) + 2 := by
          simp only [M₂, Nat.cast_add, Nat.cast_one]
          linarith [Nat.ceil_lt_add_one hM2_arg_nn]
        have h2 : (k : ℝ) * Real.log ((k : ℝ) + 2) ≤ ((k : ℝ) + 2) ^ 2 := by nlinarith
        have h3 : (4 / δ ^ 2) * ((k : ℝ) * Real.log ((k : ℝ) + 2)) ≤ (4 / δ ^ 2) * ((k : ℝ) + 2) ^ 2 :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
        nlinarith
      have hcoef : 4 * (4 / δ ^ 2 + 1) ≤ γ * ((k : ℝ) + 2) ^ 2 := by
        have h1 : 100 / δ ^ 2 ≤ γ * (k : ℝ) := by
          have hmul := mul_le_mul_of_nonneg_left hk_γδ (le_of_lt hγ_pos)
          have hsimp : γ * (100 / (γ * δ ^ 2)) = 100 / δ ^ 2 := by field_simp [ne_of_gt hγ_pos]
          linarith only [hmul, hsimp]
        have h2 : (1 : ℝ) ≤ 1 / δ ^ 2 := by
          rw [le_div_iff₀ (sq_pos_of_pos hδ_pos)]
          have : δ ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ (le_of_lt hδ_pos) hδ_le 2
          linarith only [this]
        have h3 : 4 * (4 / δ ^ 2 + 1) ≤ 100 / δ ^ 2 := by
          have ha : 4 * (4 / δ ^ 2 + 1) = 16 * (1 / δ ^ 2) + 4 := by ring
          have hb : 100 / δ ^ 2 = 100 * (1 / δ ^ 2) := by ring
          linarith only [h2, ha, hb]
        have h4 : (k : ℝ) ≤ ((k : ℝ) + 2) ^ 2 := by
          nlinarith only [hk_ge99]
        have h5 : γ * (k : ℝ) ≤ γ * ((k : ℝ) + 2) ^ 2 :=
          mul_le_mul_of_nonneg_left h4 (le_of_lt hγ_pos)
        linarith only [h1, h3, h5]
      calc 4 * ((M₂ : ℝ) + 1) ≤ 4 * (4 / δ ^ 2 + 1) * ((k : ℝ) + 2) ^ 2 := by linarith only [hM2_le2]
        _ ≤ (γ * ((k : ℝ) + 2) ^ 2) * ((k : ℝ) + 2) ^ 2 :=
            mul_le_mul_of_nonneg_right hcoef (by positivity)
        _ = γ * ((k : ℝ) + 2) ^ 4 := by ring
    -- Bound log(10 √k / δ) ≤ 2 log x
    have hlog10_le : Real.log (10 * Real.sqrt (k : ℝ) / δ) ≤ 2 * Real.log x := by
      have h10δ : Real.log (10 / δ) ≤ Real.log x := by
        have h1 : 10 / δ ≤ 100 / δ ^ 2 + 100 * (C₁ : ℝ) + 100 := by
          have h2 : 10 / δ ≤ 10 / δ ^ 2 := by
            rw [div_le_div_iff₀ hδ_pos (sq_pos_of_pos hδ_pos)]
            nlinarith only [hδ_pos, hδ_le]
          have h3 : 10 / δ ^ 2 ≤ 100 / δ ^ 2 := by
            have hinv : (0 : ℝ) ≤ 1 / δ ^ 2 := by positivity
            have ha : 10 / δ ^ 2 = 10 * (1 / δ ^ 2) := by ring
            have hb : 100 / δ ^ 2 = 100 * (1 / δ ^ 2) := by ring
            linarith only [hinv, ha, hb]
          linarith only [h2, h3, Nat.cast_nonneg (α := ℝ) C₁]
        have h2 : Real.log (10 / δ) ≤ Real.log (100 / δ ^ 2 + 100 * (C₁ : ℝ) + 100) :=
          Real.log_le_log (by positivity) h1
        have h3 : Real.log (100 / δ ^ 2 + 100 * (C₁ : ℝ) + 100) ≤ Real.log x := by
          have := le_trans (le_max_right _ _) hlb
          have h4 : 0 ≤ Real.log ((4 * M + 2 : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 4 * M + 2))
          linarith
        linarith
      have hsqrt_le : Real.log (Real.sqrt (k : ℝ)) ≤ Real.log x := by
        refine Real.log_le_log (Real.sqrt_pos.mpr (by positivity)) ?_
        have h1 : Real.sqrt (k : ℝ) ≤ (k : ℝ) + 2 := by
          have : Real.sqrt (k : ℝ) ≤ (k : ℝ) := by rw [Real.sqrt_le_iff]; exact ⟨by positivity, by nlinarith⟩
          linarith
        have h2 : (k : ℝ) + 2 ≤ x := by
          have h3 := Real.exp_le_exp.mpr hlogk2_le
          rwa [Real.exp_log (by positivity), Real.exp_log hx_pos] at h3
        linarith
      have heq : 10 * Real.sqrt (k : ℝ) / δ = (10 / δ) * Real.sqrt (k : ℝ) := by ring
      rw [heq, Real.log_mul (by positivity) (ne_of_gt (Real.sqrt_pos.mpr (by positivity)))]
      linarith
    -- Bound 2 * K₀ + 1 ≤ x^4 and 2 * K + 1 ≤ x^4
    have hk_le_x_all : (k : ℝ) ≤ x := by
      have h3 := Real.exp_le_exp.mpr hlogk2_le
      rw [Real.exp_log (by positivity), Real.exp_log hx_pos] at h3
      linarith only [h3]
    have hlog_le_x_all : Real.log x ≤ x :=
      (Real.log_le_sub_one_of_pos hx_pos).trans (sub_le_self _ zero_le_one)
    have hlogK₀_le : Real.log (2 * (K₀ : ℝ) + 1) ≤ 4 * Real.log x := by
      have hK0_ub : 2 * (K₀ : ℝ) + 1 ≤ (100 * (C₁ : ℝ) + 100 / δ ^ 2 + 100) * x ^ 2 := by
        have hM1_le : (M₁ : ℝ) ≤ (C₁ : ℝ) * x := by
          have h1 : (M₁ : ℝ) = (C₁ : ℝ) * (k : ℝ) := by simp only [M₁, Nat.cast_mul]
          rw [h1]
          exact mul_le_mul_of_nonneg_left hk_le_x_all (Nat.cast_nonneg C₁)
        have hM2_le : (M₂ : ℝ) ≤ (4 / δ ^ 2) * x ^ 2 + 2 := by
          have h3 : (k : ℝ) * Real.log x ≤ x ^ 2 := by
            nlinarith only [hk_le_x_all, hlog_le_x_all, hlogx_ge10, hx100, hk_ge99]
          have h4 : (4 / δ ^ 2) * ((k : ℝ) * Real.log x) ≤ (4 / δ ^ 2) * x ^ 2 :=
            mul_le_mul_of_nonneg_left h3 (by positivity)
          have h5 : (4 / δ ^ 2) * (k : ℝ) * Real.log x = (4 / δ ^ 2) * ((k : ℝ) * Real.log x) := by ring
          linarith only [hM2_ub, h4, h5]
        have hK0_cast : (K₀ : ℝ) = max (2 * (M₁ : ℝ)) (2 * (M₂ : ℝ) + 1) := by
          simp only [K₀, Nat.cast_max, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
        rw [hK0_cast]
        have hC1_nn : (0 : ℝ) ≤ (C₁ : ℝ) := Nat.cast_nonneg C₁
        have hd_nn : (0 : ℝ) ≤ 1 / δ ^ 2 := by positivity
        have hx2_ge : x ≤ x ^ 2 := by nlinarith only [hx100]
        have hx2_1 : (1 : ℝ) ≤ x ^ 2 := by nlinarith only [hx100]
        have hmax_le : max (2 * (M₁ : ℝ)) (2 * (M₂ : ℝ) + 1) ≤ (10 * (C₁ : ℝ) + 10 / δ ^ 2 + 10) * x ^ 2 := by
          refine max_le ?_ ?_
          · have h1 : 2 * (M₁ : ℝ) ≤ 2 * (C₁ : ℝ) * x ^ 2 := by
              have := mul_le_mul_of_nonneg_left hx2_ge (by positivity : (0 : ℝ) ≤ 2 * (C₁ : ℝ))
              linarith only [hM1_le, this]
            have h2 : (0 : ℝ) ≤ (8 * (C₁ : ℝ) + 10 / δ ^ 2 + 10) * x ^ 2 := by positivity
            linarith only [h1, h2]
          · have h1 : 2 * (M₂ : ℝ) + 1 ≤ (8 / δ ^ 2) * x ^ 2 + 5 := by
              have hring : 2 * ((4 / δ ^ 2) * x ^ 2 + 2) + 1 = (8 / δ ^ 2) * x ^ 2 + 5 := by ring
              linarith only [hM2_le, hring]
            have h2 : (8 / δ ^ 2) * x ^ 2 + 5 ≤ (10 * (C₁ : ℝ) + 10 / δ ^ 2 + 10) * x ^ 2 := by
              have hA : (0 : ℝ) ≤ (10 * (C₁ : ℝ) + 2 / δ ^ 2) * x ^ 2 := by positivity
              have hB : (5 : ℝ) ≤ 10 * x ^ 2 := by linarith only [hx2_1]
              have hC : (10 * (C₁ : ℝ) + 10 / δ ^ 2 + 10) * x ^ 2 =
                  (8 / δ ^ 2) * x ^ 2 + (10 * (C₁ : ℝ) + 2 / δ ^ 2) * x ^ 2 + 10 * x ^ 2 := by ring
              linarith only [hA, hB, hC]
            linarith only [h1, h2]
        have hrest : (0 : ℝ) ≤ (80 * (C₁ : ℝ) + 80 / δ ^ 2 + 79) * x ^ 2 := by positivity
        have hsum : (100 * (C₁ : ℝ) + 100 / δ ^ 2 + 100) * x ^ 2 =
            2 * ((10 * (C₁ : ℝ) + 10 / δ ^ 2 + 10) * x ^ 2) +
            (80 * (C₁ : ℝ) + 80 / δ ^ 2 + 79) * x ^ 2 + x ^ 2 := by ring
        linarith only [hmax_le, hrest, hx2_1, hsum]
      calc Real.log (2 * (K₀ : ℝ) + 1)
          ≤ Real.log ((100 * (C₁ : ℝ) + 100 / δ ^ 2 + 100) * x ^ 2) :=
            Real.log_le_log (by positivity) hK0_ub
        _ = Real.log (100 * (C₁ : ℝ) + 100 / δ ^ 2 + 100) + 2 * Real.log x := by
            rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]; norm_num
        _ ≤ Real.log x + 2 * Real.log x := by
            have := le_trans (le_max_right _ _) hlb
            have h4 : 0 ≤ Real.log ((4 * M + 2 : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 4 * M + 2))
            have hcomm : 100 * (C₁ : ℝ) + 100 / δ ^ 2 + 100 = 100 / δ ^ 2 + 100 * (C₁ : ℝ) + 100 := by ring
            rw [hcomm]; linarith only [this, h4]
        _ ≤ 4 * Real.log x := by linarith only [hlogx_ge10]
    have hℓ_ub : (ℓ : ℝ) ≤ (4 * (k : ℝ) / δ ^ 2) * (2 * (k : ℝ) * Real.log x + 1) + 2 := by
      have h1 : (ℓ : ℝ) < (4 * (k : ℝ) / δ ^ 2) * ((k : ℝ) * Real.log (10 * Real.sqrt (k : ℝ) / δ) + 1) + 2 := by
        simp only [ℓ, Nat.cast_add, Nat.cast_one]
        have hnn : 0 ≤ (4 * (k : ℝ) / δ ^ 2) * ((k : ℝ) * Real.log (10 * Real.sqrt (k : ℝ) / δ) + 1) := by
          have h10ge : 1 ≤ 10 * Real.sqrt (k : ℝ) / δ := by
            rw [le_div_iff₀ hδ_pos]
            have : (1 : ℝ) ≤ Real.sqrt (k : ℝ) := by rw [Real.le_sqrt (by norm_num) (by positivity)]; linarith only [hk_ge99]
            linarith only [hδ_le, this]
          have : 0 ≤ Real.log (10 * Real.sqrt (k : ℝ) / δ) := Real.log_nonneg h10ge
          positivity
        linarith only [Nat.ceil_lt_add_one hnn]
      have h2 : (k : ℝ) * Real.log (10 * Real.sqrt (k : ℝ) / δ) ≤ (k : ℝ) * (2 * Real.log x) :=
        mul_le_mul_of_nonneg_left hlog10_le (by positivity)
      have h3 : (4 * (k : ℝ) / δ ^ 2) * ((k : ℝ) * Real.log (10 * Real.sqrt (k : ℝ) / δ) + 1) ≤
          (4 * (k : ℝ) / δ ^ 2) * (2 * (k : ℝ) * Real.log x + 1) :=
        mul_le_mul_of_nonneg_left (by linarith only [h2]) (by positivity)
      linarith only [h1, h3]
    have hlogK_le : Real.log (2 * (K : ℝ) + 1) ≤ 5 * Real.log x := by
      have hK_ub : 2 * (K : ℝ) + 1 ≤ (100 / δ ^ 2 + 100 * (C₁ : ℝ) + 100) * x ^ 3 := by
        have h1 : (k : ℝ) * (2 * (k : ℝ) * Real.log x + 1) ≤ 3 * x ^ 3 := by
          have h1a : 2 * (k : ℝ) * Real.log x + 1 ≤ 3 * x ^ 2 := by
            nlinarith only [hk_le_x_all, hlog_le_x_all, hlogx_ge10, hx100, hk_ge99]
          calc (k : ℝ) * (2 * (k : ℝ) * Real.log x + 1)
              ≤ x * (3 * x ^ 2) := mul_le_mul hk_le_x_all h1a (by positivity) (by linarith only [hx100])
            _ = 3 * x ^ 3 := by ring
        have h2 : (ℓ : ℝ) ≤ (12 / δ ^ 2) * x ^ 3 + 2 := by
          have h3 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 4 / δ ^ 2)
          have heq : (4 * (k : ℝ) / δ ^ 2) * (2 * (k : ℝ) * Real.log x + 1) =
              (4 / δ ^ 2) * ((k : ℝ) * (2 * (k : ℝ) * Real.log x + 1)) := by ring
          have heq2 : (4 / δ ^ 2) * (3 * x ^ 3) = (12 / δ ^ 2) * x ^ 3 := by ring
          linarith only [hℓ_ub, h3, heq, heq2]
        have hKeq : (K : ℝ) = 2 * (ℓ : ℝ) := by simp [K]
        rw [hKeq]
        have hx3_1 : (1 : ℝ) ≤ x ^ 3 := one_le_pow₀ (by linarith only [hx100] : (1 : ℝ) ≤ x)
        have hrest : (0 : ℝ) ≤ (52 / δ ^ 2 + 100 * (C₁ : ℝ) + 91) * x ^ 3 := by positivity
        have hsum : (100 / δ ^ 2 + 100 * (C₁ : ℝ) + 100) * x ^ 3 =
            4 * ((12 / δ ^ 2) * x ^ 3) + (52 / δ ^ 2 + 100 * (C₁ : ℝ) + 91) * x ^ 3 + 9 * x ^ 3 := by ring
        linarith only [h2, hx3_1, hrest, hsum]
      calc Real.log (2 * (K : ℝ) + 1)
          ≤ Real.log ((100 / δ ^ 2 + 100 * (C₁ : ℝ) + 100) * x ^ 3) :=
            Real.log_le_log (by positivity) hK_ub
        _ = Real.log (100 / δ ^ 2 + 100 * (C₁ : ℝ) + 100) + 3 * Real.log x := by
            rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]; norm_num
        _ ≤ Real.log x + 3 * Real.log x := by
            have := le_trans (le_max_right _ _) hlb
            have h4 : 0 ≤ Real.log ((4 * M + 2 : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 4 * M + 2))
            linarith
        _ ≤ 5 * Real.log x := by linarith
    -- Now check all remaining goals!
    have h2K0_lt : (2 * K₀ : ℝ) < Real.exp x := by
      have h1 : Real.log (2 * (K₀ : ℝ) + 1) < x := by
        have : 4 * Real.log x < x := by
          have h2 : Real.log x ≤ x ^ (2 / 3 : ℝ) * Real.log x :=
            le_mul_of_one_le_left (by linarith) (by linarith)
          linarith
        linarith
      have h2 := Real.exp_lt_exp.mpr h1
      rw [Real.exp_log (by positivity)] at h2
      linarith
    have h2K_lt : (2 * K : ℝ) < Real.exp x := by
      have h1 : Real.log (2 * (K : ℝ) + 1) < x := by
        have : 5 * Real.log x < x := by
          have h2 : Real.log x ≤ x ^ (2 / 3 : ℝ) * Real.log x :=
            le_mul_of_one_le_left (by linarith) (by linarith)
          linarith
        linarith
      have h2 := Real.exp_lt_exp.mpr h1
      rw [Real.exp_log (by positivity)] at h2
      linarith
    have hbad1_log : (k : ℝ) * Real.log (2 * (K₀ : ℝ) + 1) + 1 < x := by
      have h1 : (k : ℝ) * Real.log (2 * (K₀ : ℝ) + 1) ≤ 4 * x ^ (2 / 3 : ℝ) * Real.log x := by
        calc (k : ℝ) * Real.log (2 * (K₀ : ℝ) + 1)
            ≤ x ^ (2 / 3 : ℝ) * (4 * Real.log x) :=
              mul_le_mul hk_le_x23 hlogK₀_le (Real.log_nonneg (by linarith)) (le_of_lt hx23_pos)
          _ = 4 * x ^ (2 / 3 : ℝ) * Real.log x := by ring
      linarith
    have hL1 : 1 ≤ L := by
      have harg_ge : 1 ≤ x * ((m : ℝ) / ((m : ℝ) + 1)) - (k : ℝ) * Real.log (2 * (K : ℝ) + 1) - 2 := by
        have hm_half : (1 / 2 : ℝ) ≤ (m : ℝ) / ((m : ℝ) + 1) := by
          rw [div_le_div_iff₀ (by norm_num) (by positivity)]
          have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
          linarith
        have h1 : x / 2 ≤ x * ((m : ℝ) / ((m : ℝ) + 1)) := by nlinarith
        have h2 : (k : ℝ) * Real.log (2 * (K : ℝ) + 1) ≤ 5 * x ^ (2 / 3 : ℝ) * Real.log x := by
          calc (k : ℝ) * Real.log (2 * (K : ℝ) + 1)
              ≤ x ^ (2 / 3 : ℝ) * (5 * Real.log x) :=
                mul_le_mul hk_le_x23 hlogK_le (Real.log_nonneg (by linarith)) (le_of_lt hx23_pos)
            _ = 5 * x ^ (2 / 3 : ℝ) * Real.log x := by ring
        linarith
      have hexp1 : (1 : ℝ) ≤ Real.exp (x * ((m : ℝ) / ((m : ℝ) + 1)) - (k : ℝ) * Real.log (2 * (K : ℝ) + 1) - 2) :=
        le_trans (by linarith only [Real.add_one_le_exp (1 : ℝ)]) (Real.exp_le_exp.mpr harg_ge)
      exact Nat.le_floor (by simpa using hexp1)
    have hT_log : x / ((m : ℝ) + 1) + (k : ℝ) * Real.log (2 * (K : ℝ) + 1) + 3 +
        (k : ℝ) * Real.log (10 * Real.sqrt (k : ℝ) / δ) +
        (ℓ : ℝ) * (δ ^ 2 / (k : ℝ)) ≤ C_bound * x ^ (2 / 3 : ℝ) * Real.log x := by
      -- Term 1: x / (m + 1) ≤ (8 / δ) * x^(2/3)
      have hterm1 : x / ((m : ℝ) + 1) ≤ (8 / δ) * x ^ (2 / 3 : ℝ) := by
        have hm1_ge : (δ / 4) * Real.sqrt (k : ℝ) ≤ (m : ℝ) + 1 :=
          le_of_lt (Nat.lt_floor_add_one _)
        have hsqrt_ge : x ^ (1 / 3 : ℝ) / 2 ≤ Real.sqrt (k : ℝ) := by
          rw [Real.le_sqrt (by positivity) (by positivity), div_pow, ← Real.rpow_natCast (x ^ (1 / 3 : ℝ)) 2,
            ← Real.rpow_mul (le_of_lt hx_pos)]
          norm_num; linarith only [hk_ge_half, hx23_pos]
        have hden : (δ / 8) * x ^ (1 / 3 : ℝ) ≤ (m : ℝ) + 1 := by
          have h1 : (δ / 4) * (x ^ (1 / 3 : ℝ) / 2) ≤ (δ / 4) * Real.sqrt (k : ℝ) :=
            mul_le_mul_of_nonneg_left hsqrt_ge (by positivity)
          have h2 : (δ / 8) * x ^ (1 / 3 : ℝ) = (δ / 4) * (x ^ (1 / 3 : ℝ) / 2) := by ring
          linarith only [hm1_ge, h1, h2]
        calc x / ((m : ℝ) + 1) ≤ x / ((δ / 8) * x ^ (1 / 3 : ℝ)) :=
              div_le_div_of_nonneg_left (le_of_lt hx_pos) (by positivity) hden
          _ = (8 / δ) * x ^ (2 / 3 : ℝ) := by
              have hxmul : x = x ^ (2 / 3 : ℝ) * x ^ (1 / 3 : ℝ) := by
                rw [← Real.rpow_add hx_pos]; norm_num
              conv_lhs => arg 1; rw [hxmul]
              have hne : x ^ (1 / 3 : ℝ) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hx_pos _)
              field_simp [hne, ne_of_gt hδ_pos]
      -- Term 2: k * log(2K+1) ≤ 5 x^(2/3) log x
      have hterm2 : (k : ℝ) * Real.log (2 * (K : ℝ) + 1) ≤ 5 * x ^ (2 / 3 : ℝ) * Real.log x := by
        have hlogK_nn : 0 ≤ Real.log (2 * (K : ℝ) + 1) :=
          Real.log_nonneg (by linarith only [Nat.cast_nonneg (α := ℝ) K])
        calc (k : ℝ) * Real.log (2 * (K : ℝ) + 1)
            ≤ x ^ (2 / 3 : ℝ) * (5 * Real.log x) :=
              mul_le_mul hk_le_x23 hlogK_le hlogK_nn (le_of_lt hx23_pos)
          _ = 5 * x ^ (2 / 3 : ℝ) * Real.log x := by ring
      -- Term 3: k * log(10 √k / δ) ≤ 2 x^(2/3) log x
      have hterm3 : (k : ℝ) * Real.log (10 * Real.sqrt (k : ℝ) / δ) ≤ 2 * x ^ (2 / 3 : ℝ) * Real.log x := by
        have h10ge : 1 ≤ 10 * Real.sqrt (k : ℝ) / δ := by
          rw [le_div_iff₀ hδ_pos]
          have h1 : (1 : ℝ) ≤ Real.sqrt (k : ℝ) := by
            rw [Real.le_sqrt (by norm_num) (by positivity)]; linarith only [hk_ge99]
          linarith only [hδ_le, h1]
        calc (k : ℝ) * Real.log (10 * Real.sqrt (k : ℝ) / δ)
            ≤ x ^ (2 / 3 : ℝ) * (2 * Real.log x) :=
              mul_le_mul hk_le_x23 hlog10_le (Real.log_nonneg h10ge) (le_of_lt hx23_pos)
          _ = 2 * x ^ (2 / 3 : ℝ) * Real.log x := by ring
      -- Term 4: ℓ * (δ^2 / k) ≤ 10 x^(2/3) log x
      have hterm4 : (ℓ : ℝ) * (δ ^ 2 / (k : ℝ)) ≤ 10 * x ^ (2 / 3 : ℝ) * Real.log x := by
        have hmul := mul_le_mul_of_nonneg_right hℓ_ub (by positivity : (0 : ℝ) ≤ δ ^ 2 / (k : ℝ))
        have hsimp : ((4 * (k : ℝ) / δ ^ 2) * (2 * (k : ℝ) * Real.log x + 1) + 2) * (δ ^ 2 / (k : ℝ)) =
            8 * (k : ℝ) * Real.log x + 4 + 2 * δ ^ 2 / (k : ℝ) := by
          have hk_ne : (k : ℝ) ≠ 0 := by linarith only [hk_ge99]
          field_simp [ne_of_gt hδ_pos, hk_ne]; ring
        have h2δk : 2 * δ ^ 2 / (k : ℝ) ≤ 1 := by
          rw [div_le_one (by linarith only [hk_ge99])]
          have : δ ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ (le_of_lt hδ_pos) hδ_le 2
          linarith only [this, hk_ge99]
        have hklog : (k : ℝ) * Real.log x ≤ x ^ (2 / 3 : ℝ) * Real.log x :=
          mul_le_mul_of_nonneg_right hk_le_x23 (by linarith only [hlogx_ge10])
        have hx23_ge99 : (99 : ℝ) ≤ x ^ (2 / 3 : ℝ) := by linarith only [hk_ge99, hk_le_x23]
        have h5_le : (5 : ℝ) ≤ 2 * x ^ (2 / 3 : ℝ) * Real.log x := by
          nlinarith only [hx23_ge99, hlogx_ge10]
        linarith only [hmul, hsimp, h2δk, hklog, h5_le]
      -- Combine all terms using C_bound = 100 / δ + 100 and log x ≥ 10
      have hx23_ge99 : (99 : ℝ) ≤ x ^ (2 / 3 : ℝ) := by linarith only [hk_ge99, hk_le_x23]
      have hcomb_1 : (8 / δ) * x ^ (2 / 3 : ℝ) ≤ (8 / δ) * x ^ (2 / 3 : ℝ) * Real.log x := by
        have h1 : (0 : ℝ) ≤ (8 / δ) * x ^ (2 / 3 : ℝ) := by positivity
        nlinarith only [h1, hlogx_ge10]
      have hcomb_3 : (3 : ℝ) ≤ x ^ (2 / 3 : ℝ) * Real.log x := by
        nlinarith only [hx23_ge99, hlogx_ge10]
      have hrest : (0 : ℝ) ≤ (92 / δ + 82) * (x ^ (2 / 3 : ℝ) * Real.log x) := by
        have hxl_nn : (0 : ℝ) ≤ x ^ (2 / 3 : ℝ) * Real.log x := by
          nlinarith only [hx23_ge99, hlogx_ge10]
        positivity
      have hCb_eq : C_bound * x ^ (2 / 3 : ℝ) * Real.log x =
          (8 / δ) * x ^ (2 / 3 : ℝ) * Real.log x + 18 * (x ^ (2 / 3 : ℝ) * Real.log x) +
          (92 / δ + 82) * (x ^ (2 / 3 : ℝ) * Real.log x) := by
        rw [hC_bound_eq]; ring
      linarith only [hterm1, hterm2, hterm3, hterm4, hcomb_1, hcomb_3, hrest, hCb_eq]
    have hCb_eps : C_bound * x ^ (2 / 3 : ℝ) * Real.log x + 1 ≤ x ^ (2 / 3 + ε : ℝ) := by
      have hx23_ge99 : (99 : ℝ) ≤ x ^ (2 / 3 : ℝ) := by linarith only [hk_ge99, hk_le_x23]
      have h1 : (1 : ℝ) ≤ 20 * x ^ (2 / 3 : ℝ) * Real.log x := by nlinarith only [hx23_ge99, hlogx_ge10]
      linarith only [hlo, h1]
    have h4M2 : ((4 * M + 2 : ℕ) : ℝ) ≤ Real.exp (x ^ (2 / 3 + ε : ℝ)) := by
      have h1 : Real.log ((4 * M + 2 : ℕ) : ℝ) ≤ Real.log x := by
        have hlb' := le_trans (le_max_right _ _) hlb
        have harg1 : (1 : ℝ) ≤ 100 / δ ^ 2 + 100 * (C₁ : ℝ) + 100 := by
          have : (0 : ℝ) ≤ 100 / δ ^ 2 + 100 * (C₁ : ℝ) := by positivity
          linarith only [this]
        have hnn : 0 ≤ Real.log (100 / δ ^ 2 + 100 * (C₁ : ℝ) + 100) := Real.log_nonneg harg1
        linarith only [hlb', hnn]
      have h2 : Real.log x ≤ x ^ (2 / 3 + ε : ℝ) := by
        have hx23_ge99 : (99 : ℝ) ≤ x ^ (2 / 3 : ℝ) := by linarith only [hk_ge99, hk_le_x23]
        have hCb1 : (1 : ℝ) ≤ C_bound := by
          rw [hC_bound_eq]
          have : (0 : ℝ) ≤ 100 / δ := by positivity
          linarith only [this]
        have hmul1 : Real.log x ≤ C_bound * x ^ (2 / 3 : ℝ) * Real.log x := by
          have h1a : (1 : ℝ) ≤ C_bound * x ^ (2 / 3 : ℝ) := by nlinarith only [hCb1, hx23_ge99]
          nlinarith only [h1a, hlogx_ge10]
        linarith only [hmul1, hCb_eps]
      have h3 := Real.exp_le_exp.mpr (h1.trans h2)
      rwa [Real.exp_log (by exact_mod_cast (by omega : 0 < 4 * M + 2))] at h3
    exact ⟨hx100, hk2, hm1, h2mk, hmk1, hk_C1, hM2_γ, h2K0_lt, h2K_lt, hbad1_log, hL1, hT_log, hCb_eps, h4M2⟩

set_option maxHeartbeats 400000 in
/--
It is known that $A + A$ need not contain an arithmetic progression of length
$\sim \exp(c (\log N)^{2/3 + \varepsilon})$, for any $\varepsilon > 0$ [Ruz91].
-/
theorem green_51.upper_ap :
    ∀ (α : ℝ), 0 < α → α < 1/2 → ∀ (ε : ℝ), 0 < ε → ∃ c > 0,
      ∀ᶠ (N : ℕ) in atTop,
        guaranteedMaxAPLength N α ≤ exp (c * log (N : ℝ) ^ (2/3 + ε : ℝ)) := by
  intro α hα0 hα1 ε hε
  refine ⟨1, by norm_num, ?_⟩
  -- Fix constants depending only on α
  set γ : ℝ := (1 / 2 - α) / 4
  have hγ_pos : 0 < γ := by positivity
  have hγ_lt : γ < 1 / 8 := by simp only [γ]; linarith
  set M : ℕ := Nat.ceil (1 / γ) + 2
  have hM_pos : 1 ≤ M := by omega
  have hM_ge : 1 / γ ≤ (M : ℝ) := by
    have h1 : (Nat.ceil (1 / γ) : ℝ) ≤ (M : ℝ) := by simp only [M, Nat.cast_add]; linarith
    exact (Nat.le_ceil _).trans h1
  set C₁ : ℕ := Nat.ceil (40 / γ ^ 2) + 1
  have hC₁_pos : 1 ≤ C₁ := by omega
  have hC₁_γ : 16 / γ ^ 2 ≤ 2 * (C₁ : ℝ) / 5 := by
    have h1 : 40 / γ ^ 2 ≤ (C₁ : ℝ) := by
      have h2 : (Nat.ceil (40 / γ ^ 2) : ℝ) ≤ (C₁ : ℝ) := by simp only [C₁, Nat.cast_add]; linarith
      exact (Nat.le_ceil _).trans h2
    have hmul := mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 2 / 5)
    have hsimp : (2 / 5 : ℝ) * (40 / γ ^ 2) = 16 / γ ^ 2 := by ring
    linarith
  set δ : ℝ := min 1 (1 / Real.sqrt (2 * (C₁ : ℝ)))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ_le : δ ≤ 1 := min_le_left _ _
  have hC₁_δ : (C₁ : ℝ) * δ ^ 2 ≤ 1 / 2 := by
    have h1 : δ ≤ 1 / Real.sqrt (2 * (C₁ : ℝ)) := min_le_right _ _
    have h2 : δ ^ 2 ≤ (1 / Real.sqrt (2 * (C₁ : ℝ))) ^ 2 :=
      pow_le_pow_left₀ (le_of_lt hδ_pos) h1 2
    rw [div_pow, one_pow, Real.sq_sqrt (by positivity)] at h2
    have hmul := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ (C₁ : ℝ))
    have hsimp : (C₁ : ℝ) * (1 / (2 * (C₁ : ℝ))) = 1 / 2 := by
      have hne : (C₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hne]
    linarith
  set C_bound : ℝ := 100 / δ + 100
  have hC_bound_pos : 0 < C_bound := by positivity
  have hev_x := eventually_ruzsa_params (M := M) (C₁ := C₁) hγ_pos hδ_pos hδ_le hε rfl
  -- Extract threshold X₀ from hev_x
  rw [Filter.eventually_atTop] at hev_x
  obtain ⟨X₀, hX₀⟩ := hev_x
  -- Choose N₀ so that N / (2 * M) ≥ exp (max X₀ 100) + 10
  set N₀ : ℕ := (2 * M + 2) * (Nat.ceil (Real.exp (max X₀ 100)) + 10)
  rw [Filter.eventually_atTop]
  refine ⟨N₀, fun N hN => ?_⟩
  -- Apply Bertrand's postulate to m₀ = N / (2 * M)
  set m₀ : ℕ := N / (2 * M)
  have hm₀_ge : Nat.ceil (Real.exp (max X₀ 100)) + 10 ≤ m₀ := by
    refine (Nat.le_div_iff_mul_le (by omega : 0 < 2 * M)).mpr ?_
    have h1 : (Nat.ceil (Real.exp (max X₀ 100)) + 10) * (2 * M) ≤ N₀ := by
      simp only [N₀]; nlinarith
    omega
  have hm₀_ne : m₀ ≠ 0 := by omega
  obtain ⟨p, hp_prime, hm₀_lt_p, hp_le_2m₀⟩ := Nat.exists_prime_lt_and_le_two_mul m₀ hm₀_ne
  have : Fact p.Prime := ⟨hp_prime⟩
  have hp_le_NM : p * M ≤ N := by
    have h1 : 2 * m₀ * M = m₀ * (2 * M) := by ring
    have h2 : m₀ * (2 * M) ≤ N := Nat.div_mul_le_self N (2 * M)
    nlinarith
  have hp_le_N : p ≤ N := le_trans (Nat.le_mul_of_pos_right p (by omega)) hp_le_NM
  have hp_ge_exp : Real.exp (max X₀ 100) ≤ (p : ℝ) := by
    have h1 : (Nat.ceil (Real.exp (max X₀ 100)) : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : Nat.ceil (Real.exp (max X₀ 100)) ≤ p)
    exact (Nat.le_ceil _).trans h1
  have hx_ge : max X₀ 100 ≤ Real.log (p : ℝ) := by
    have h1 := Real.log_le_log (Real.exp_pos _) hp_ge_exp
    rwa [Real.log_exp] at h1
  have hspec := hX₀ (Real.log (p : ℝ)) (le_trans (le_max_left _ _) hx_ge)
  rcases hspec with ⟨hx100, hk2, hm1, h2mk, hmk1, hk_C1, hM2_γ, h2K0_lt, h2K_lt, hbad1_log, hL1, hT_log, hCb_eps, h4M2⟩
  have hexp_p : Real.exp (Real.log (p : ℝ)) = (p : ℝ) := Real.exp_log (Nat.cast_pos.mpr hp_prime.pos)
  rw [hexp_p] at h2K0_lt h2K_lt
  obtain ⟨B, hB_card, T₀, hT₀_pos, hT₀_ub, hnoAP⟩ :=
    main_upper_ap_for_prime hγ_pos hγ_lt hδ_pos hδ_le C₁ hC₁_pos hC₁_γ hC₁_δ
      C_bound hC_bound_pos (fun x hx => by
        subst hx
        exact ⟨hx100, hk2, hm1, h2mk, hmk1, hk_C1, hM2_γ, by exact_mod_cast h2K0_lt,
          by exact_mod_cast h2K_lt, hbad1_log, hL1, hT_log⟩)
  -- Check density condition for lift
  have hdens : α * (N : ℝ) ≤ ((N : ℝ) / (p : ℝ) - 1) * (B.card : ℝ) := by
    have hp_posR : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_prime.pos
    have hpM_R : (p : ℝ) * (M : ℝ) ≤ (N : ℝ) := by exact_mod_cast hp_le_NM
    have h1sub : (1 - γ) * (N : ℝ) / (p : ℝ) ≤ (N : ℝ) / (p : ℝ) - 1 := by
      have h1 : (p : ℝ) ≤ γ * (N : ℝ) := by
        have hM_inv : 1 ≤ (M : ℝ) * γ := (div_le_iff₀ hγ_pos).mp hM_ge
        nlinarith only [hpM_R, hM_inv, hp_posR, hγ_pos]
      rw [le_sub_iff_add_le, div_add_one (ne_of_gt hp_posR), div_le_div_iff_of_pos_right hp_posR]
      linarith only [h1]
    have hnonneg_B : 0 ≤ (1 / 2 - 2 * γ) * (p : ℝ) := by nlinarith only [hγ_lt, hp_posR]
    have hnonneg_fac : 0 ≤ (N : ℝ) / (p : ℝ) - 1 := by
      have h1 : (p : ℝ) ≤ (N : ℝ) := by exact_mod_cast hp_le_N
      rw [sub_nonneg, one_le_div hp_posR]; exact h1
    calc α * (N : ℝ) = (1 / 2 - 4 * γ) * (N : ℝ) := by simp only [γ]; ring
      _ ≤ (1 - γ) * (1 / 2 - 2 * γ) * (N : ℝ) := by
          have hcoef : 1 / 2 - 4 * γ ≤ (1 - γ) * (1 / 2 - 2 * γ) := by nlinarith only [hγ_pos, hγ_lt]
          exact mul_le_mul_of_nonneg_right hcoef (Nat.cast_nonneg N)
      _ = ((1 - γ) * (N : ℝ) / (p : ℝ)) * ((1 / 2 - 2 * γ) * (p : ℝ)) := by
          field_simp [ne_of_gt hp_posR]
      _ ≤ ((N : ℝ) / (p : ℝ) - 1) * (B.card : ℝ) :=
          mul_le_mul h1sub hB_card hnonneg_B hnonneg_fac
  have hmax_le := guaranteedMaxAPLength_le_of_zmod B hT₀_pos hdens hnoAP
  -- Show max T₀ (2 * N / p + 2) ≤ exp(1 * (log N)^(2/3 + ε))
  have hlogp_le_logN : Real.log (p : ℝ) ≤ Real.log (N : ℝ) :=
    Real.log_le_log (Nat.cast_pos.mpr hp_prime.pos) (by exact_mod_cast hp_le_N)
  have hrpow_mono : (Real.log (p : ℝ)) ^ (2 / 3 + ε : ℝ) ≤ (Real.log (N : ℝ)) ^ (2 / 3 + ε : ℝ) :=
    Real.rpow_le_rpow (by linarith) hlogp_le_logN (by positivity)
  have h2Np_le : 2 * N / p + 2 ≤ 4 * M + 2 := by
    have hN_lt : N < (m₀ + 1) * (2 * M) := by
      have := Nat.lt_div_mul_add (by omega : 0 < 2 * M) (a := N)
      simpa [m₀, add_mul, one_mul] using this
    have h2N_le : 2 * N ≤ p * (4 * M) := by
      have hm1_le : m₀ + 1 ≤ p := hm₀_lt_p
      nlinarith only [hN_lt, hm1_le]
    have : 2 * N / p ≤ 4 * M := Nat.div_le_of_le_mul h2N_le
    omega
  have hT₀_le_exp : (T₀ : ℝ) ≤ Real.exp ((Real.log (N : ℝ)) ^ (2 / 3 + ε : ℝ)) := by
    have h1 : Real.exp (C_bound * (Real.log (p : ℝ)) ^ (2 / 3 : ℝ) * Real.log (Real.log (p : ℝ))) + 1 ≤
        Real.exp (C_bound * (Real.log (p : ℝ)) ^ (2 / 3 : ℝ) * Real.log (Real.log (p : ℝ)) + 1) := by
      have hpos : 1 ≤ Real.exp (C_bound * (Real.log (p : ℝ)) ^ (2 / 3 : ℝ) * Real.log (Real.log (p : ℝ))) := by
        have hlogp_pos : 0 < Real.log (p : ℝ) := by linarith only [hx100]
        have hll_nn : 0 ≤ Real.log (Real.log (p : ℝ)) := Real.log_nonneg (by linarith only [hx100])
        exact Real.one_le_exp (mul_nonneg (mul_nonneg (le_of_lt hC_bound_pos) (Real.rpow_nonneg (le_of_lt hlogp_pos) _)) hll_nn)
      have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      rw [Real.exp_add]
      nlinarith
    exact hT₀_ub.trans (h1.trans (Real.exp_le_exp.mpr (hCb_eps.trans hrpow_mono)))
  have h2Np_le_exp : ((2 * N / p + 2 : ℕ) : ℝ) ≤ Real.exp ((Real.log (N : ℝ)) ^ (2 / 3 + ε : ℝ)) := by
    have h1 : ((2 * N / p + 2 : ℕ) : ℝ) ≤ ((4 * M + 2 : ℕ) : ℝ) := by exact_mod_cast h2Np_le
    exact h1.trans (h4M2.trans (Real.exp_le_exp.mpr hrpow_mono))
  have hfinal : ((max T₀ (2 * N / p + 2) : ℕ) : ℝ) ≤ Real.exp (1 * (Real.log (N : ℝ)) ^ (2 / 3 + ε : ℝ)) := by
    rw [one_mul, Nat.cast_max]
    exact max_le hT₀_le_exp h2Np_le_exp
  exact (by exact_mod_cast hmax_le : (Green51.guaranteedMaxAPLength N α : ℝ) ≤ _).trans hfinal

end Green51
