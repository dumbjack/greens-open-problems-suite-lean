module

public import Mathlib
public import GreenSuite.Common

@[expose] public section

namespace Green89

variable {n : ℕ}

/-- The proportion of the points of the linear subspace $V$ that lie in $A$. -/
noncomputable def subspaceDensity (A : Set (𝔽₂ n)) (V : Submodule (ZMod 2) (𝔽₂ n)) : ℝ :=
  ((V : Set (𝔽₂ n)) ∩ A).ncard / ((V : Set (𝔽₂ n)).ncard : ℝ)

/-- Restricting to any hyperplane of $V$ changes the density by at most $\varepsilon$. -/
def IsCodimOneStable (A : Set (𝔽₂ n)) (V : Submodule (ZMod 2) (𝔽₂ n)) (ε : ℝ) : Prop :=
  ∀ W ≤ V, Module.finrank (ZMod 2) W + 1 = Module.finrank (ZMod 2) V →
    |subspaceDensity A V - subspaceDensity A W| ≤ ε

section Proof

open scoped BigOperators Classical

private lemma zmod2_eq_zero_or_one (z : ZMod 2) : z = 0 ∨ z = 1 := by
  fin_cases z
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma succ_mul_choose_eq' (m k : ℕ) :
    (m + 1) * Nat.choose m k = (k + 1) * Nat.choose (m + 1) (k + 1) := by
  induction m generalizing k with
  | zero =>
    cases k with
    | zero => simp
    | succ k => simp [Nat.choose_eq_zero_of_lt (by omega : 1 < k + 1 + 1)]
  | succ m ih =>
    cases k with
    | zero => simp
    | succ k =>
      have h1 := ih k
      have h2 := ih (k + 1)
      have h3 : Nat.choose (m + 2) (k + 2) =
          Nat.choose (m + 1) (k + 1) + Nat.choose (m + 1) (k + 2) :=
        Nat.choose_succ_succ (m + 1) (k + 1)
      have h4 : Nat.choose (m + 1) (k + 1) = Nat.choose m k + Nat.choose m (k + 1) :=
        Nat.choose_succ_succ m k
      have h5 : (m + 2) * Nat.choose (m + 1) (k + 1) =
          (m + 1) * Nat.choose m k + (m + 1) * Nat.choose m (k + 1) +
            Nat.choose (m + 1) (k + 1) := by
        rw [h4]; ring
      have h6 : (k + 2) * Nat.choose (m + 2) (k + 2) =
          (k + 1) * Nat.choose (m + 1) (k + 1) + Nat.choose (m + 1) (k + 1) +
            (k + 2) * Nat.choose (m + 1) (k + 2) := by
        rw [h3]; ring
      linarith

private lemma central_binom_succ (r : ℕ) :
    (r + 1) * Nat.choose (2 * (r + 1)) (r + 1) = 2 * (2 * r + 1) * Nat.choose (2 * r) r := by
  have h1 : (2 * r + 2) * Nat.choose (2 * r + 1) r =
      (r + 1) * Nat.choose (2 * r + 2) (r + 1) := by
    simpa [Nat.add_assoc] using succ_mul_choose_eq' (2 * r + 1) r
  have h2 : (2 * r + 1) * Nat.choose (2 * r) r =
      (r + 1) * Nat.choose (2 * r + 1) (r + 1) := by
    simpa [Nat.add_assoc] using succ_mul_choose_eq' (2 * r) r
  have hsym : Nat.choose (2 * r + 1) (r + 1) = Nat.choose (2 * r + 1) r := by
    have h := Nat.choose_symm (by omega : r + 1 ≤ 2 * r + 1)
    have hsub : 2 * r + 1 - (r + 1) = r := by omega
    rw [hsub] at h
    exact h.symm
  have h4 : (r + 1) * Nat.choose (2 * r + 1) r = (2 * r + 1) * Nat.choose (2 * r) r := by
    rw [← hsym]
    exact h2.symm
  have h5 : 2 * (r + 1) = 2 * r + 2 := by ring
  rw [h5]
  calc
    (r + 1) * Nat.choose (2 * r + 2) (r + 1)
        = 2 * ((r + 1) * Nat.choose (2 * r + 1) r) := by linarith
    _ = 2 * ((2 * r + 1) * Nat.choose (2 * r) r) := by rw [h4]
    _ = 2 * (2 * r + 1) * Nat.choose (2 * r) r := by ring

private lemma central_binom_sq_bound (r : ℕ) :
    16 ^ r ≤ (4 * r + 1) * (Nat.choose (2 * r) r) ^ 2 := by
  induction r with
  | zero => norm_num
  | succ r ih =>
    have hrec : ((r + 1 : ℕ) : ℝ) * (Nat.choose (2 * (r + 1)) (r + 1) : ℝ) =
        2 * (2 * (r : ℝ) + 1) * (Nat.choose (2 * r) r : ℝ) := by
      exact_mod_cast central_binom_succ r
    have ihR : (16 : ℝ) ^ r ≤ (4 * (r : ℝ) + 1) * (Nat.choose (2 * r) r : ℝ) ^ 2 := by
      exact_mod_cast ih
    have hgoalR : (16 : ℝ) ^ (r + 1) ≤
        (4 * ((r + 1 : ℕ) : ℝ) + 1) * (Nat.choose (2 * (r + 1)) (r + 1) : ℝ) ^ 2 := by
      have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg r
      have hsq : ((r : ℝ) + 1) ^ 2 * (Nat.choose (2 * (r + 1)) (r + 1) : ℝ) ^ 2 =
          4 * (2 * (r : ℝ) + 1) ^ 2 * (Nat.choose (2 * r) r : ℝ) ^ 2 := by
        have hrec' : ((r : ℝ) + 1) * (Nat.choose (2 * (r + 1)) (r + 1) : ℝ) =
            2 * (2 * (r : ℝ) + 1) * (Nat.choose (2 * r) r : ℝ) := by
          simpa [Nat.cast_add, Nat.cast_one] using hrec
        calc
          ((r : ℝ) + 1) ^ 2 * (Nat.choose (2 * (r + 1)) (r + 1) : ℝ) ^ 2
              = (((r : ℝ) + 1) * (Nat.choose (2 * (r + 1)) (r + 1) : ℝ)) ^ 2 := by ring
          _ = (2 * (2 * (r : ℝ) + 1) * (Nat.choose (2 * r) r : ℝ)) ^ 2 := by rw [hrec']
          _ = 4 * (2 * (r : ℝ) + 1) ^ 2 * (Nat.choose (2 * r) r : ℝ) ^ 2 := by ring
      have hpoly : 16 * ((r : ℝ) + 1) ^ 2 * (4 * (r : ℝ) + 1) ≤
          (4 * ((r : ℝ) + 1) + 1) * (4 * (2 * (r : ℝ) + 1) ^ 2) := by
        nlinarith
      have hmul : ((r : ℝ) + 1) ^ 2 * (16 : ℝ) ^ (r + 1) ≤
          ((r : ℝ) + 1) ^ 2 * ((4 * ((r : ℝ) + 1) + 1) *
            (Nat.choose (2 * (r + 1)) (r + 1) : ℝ) ^ 2) := by
        have hc2 : (0 : ℝ) ≤ (Nat.choose (2 * r) r : ℝ) ^ 2 := sq_nonneg _
        calc
          ((r : ℝ) + 1) ^ 2 * (16 : ℝ) ^ (r + 1)
              = 16 * ((r : ℝ) + 1) ^ 2 * (16 : ℝ) ^ r := by ring
          _ ≤ 16 * ((r : ℝ) + 1) ^ 2 * ((4 * (r : ℝ) + 1) * (Nat.choose (2 * r) r : ℝ) ^ 2) := by
                gcongr
          _ = (16 * ((r : ℝ) + 1) ^ 2 * (4 * (r : ℝ) + 1)) * (Nat.choose (2 * r) r : ℝ) ^ 2 := by
                ring
          _ ≤ ((4 * ((r : ℝ) + 1) + 1) * (4 * (2 * (r : ℝ) + 1) ^ 2)) *
                (Nat.choose (2 * r) r : ℝ) ^ 2 := by
                gcongr
          _ = (4 * ((r : ℝ) + 1) + 1) *
                (4 * (2 * (r : ℝ) + 1) ^ 2 * (Nat.choose (2 * r) r : ℝ) ^ 2) := by ring
          _ = (4 * ((r : ℝ) + 1) + 1) *
                (((r : ℝ) + 1) ^ 2 * (Nat.choose (2 * (r + 1)) (r + 1) : ℝ) ^ 2) := by
                rw [← hsq]
          _ = ((r : ℝ) + 1) ^ 2 * ((4 * ((r : ℝ) + 1) + 1) *
                (Nat.choose (2 * (r + 1)) (r + 1) : ℝ) ^ 2) := by ring
      have hpos : (0 : ℝ) < ((r : ℝ) + 1) ^ 2 := by positivity
      have hdiv := le_of_mul_le_mul_left hmul hpos
      simpa [Nat.cast_add, Nat.cast_one] using hdiv
    exact_mod_cast hgoalR

private lemma choose_diff_term (d j : ℕ) (hd : 1 ≤ d) (hj1 : 1 ≤ j) (hjd : j ≤ d) :
    (2 * (j : ℝ) - (d : ℝ)) * (Nat.choose d j : ℝ) =
      (d : ℝ) * (Nat.choose (d - 1) (j - 1) : ℝ) - (d : ℝ) * (Nat.choose (d - 1) j : ℝ) := by
  have h1 : j * Nat.choose d j = d * Nat.choose (d - 1) (j - 1) := by
    have := succ_mul_choose_eq' (d - 1) (j - 1)
    rw [Nat.sub_add_cancel hd, Nat.sub_add_cancel hj1] at this
    exact this.symm
  have h2 : (d - j) * Nat.choose d j = d * Nat.choose (d - 1) j := by
    by_cases hlt : j = d
    · subst hlt
      simp [Nat.choose_eq_zero_of_lt (Nat.sub_lt hd Nat.zero_lt_one)]
    · have hjl : j < d := lt_of_le_of_ne hjd hlt
      have hsub1 : d - 1 - j = d - j - 1 := by omega
      have := succ_mul_choose_eq' (d - 1) (d - j - 1)
      rw [Nat.sub_add_cancel hd, Nat.sub_add_cancel (by omega : 1 ≤ d - j)] at this
      have hsym1 : Nat.choose d (d - j) = Nat.choose d j := Nat.choose_symm hjd
      have hsym2 : Nat.choose (d - 1) (d - j - 1) = Nat.choose (d - 1) j := by
        rw [← hsub1]
        exact Nat.choose_symm (by omega)
      rw [hsym1, hsym2] at this
      exact this.symm
  have h1R : (j : ℝ) * (Nat.choose d j : ℝ) = (d : ℝ) * (Nat.choose (d - 1) (j - 1) : ℝ) := by
    exact_mod_cast h1
  have h2R : ((d : ℝ) - (j : ℝ)) * (Nat.choose d j : ℝ) =
      (d : ℝ) * (Nat.choose (d - 1) j : ℝ) := by
    have : ((d - j : ℕ) : ℝ) * (Nat.choose d j : ℝ) = (d : ℝ) * (Nat.choose (d - 1) j : ℝ) := by
      exact_mod_cast h2
    rw [Nat.cast_sub hjd] at this
    exact this
  linarith

private lemma telescope_Icc (f : ℕ → ℝ) (m u : ℕ) (hmu : m ≤ u) :
    ∑ j ∈ Finset.Icc (m + 1) u, (f (j - 1) - f j) = f m - f u := by
  induction u with
  | zero =>
    have hm : m = 0 := Nat.le_zero.mp hmu
    subst hm
    simp
  | succ u ih =>
    by_cases h : m = u + 1
    · subst h
      simp
    · have hle : m ≤ u := by omega
      have hIcc : Finset.Icc (m + 1) (u + 1) = insert (u + 1) (Finset.Icc (m + 1) u) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      rw [hIcc, Finset.sum_insert (by simp), ih hle]
      simp only [Nat.add_sub_cancel]
      ring

private lemma choose_tail_sum (d : ℕ) (hd : 1 ≤ d) :
    ∑ j ∈ Finset.Icc (d / 2 + 1) d, (2 * (j : ℝ) - (d : ℝ)) * (Nat.choose d j : ℝ) =
      (d : ℝ) * (Nat.choose (d - 1) (d / 2) : ℝ) := by
  have hsum : ∑ j ∈ Finset.Icc (d / 2 + 1) d, (2 * (j : ℝ) - (d : ℝ)) * (Nat.choose d j : ℝ) =
      ∑ j ∈ Finset.Icc (d / 2 + 1) d,
        ((d : ℝ) * (Nat.choose (d - 1) (j - 1) : ℝ) - (d : ℝ) * (Nat.choose (d - 1) j : ℝ)) := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mem_Icc] at hj
    exact choose_diff_term d j hd (by omega) hj.2
  rw [hsum]
  have htel := telescope_Icc (fun k => (d : ℝ) * (Nat.choose (d - 1) k : ℝ)) (d / 2) d (by omega)
  rw [htel]
  have hzero : Nat.choose (d - 1) d = 0 := Nat.choose_eq_zero_of_lt (by omega)
  simp [hzero]

private lemma choose_tail_lower (d : ℕ) (hd : 1 ≤ d) :
    Real.sqrt (d : ℝ) / 4 ≤ (d : ℝ) * (Nat.choose (d - 1) (d / 2) : ℝ) / (2 : ℝ) ^ d := by
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
  rw [le_div_iff₀ h2pos]
  have hsq_goal : (Real.sqrt (d : ℝ) / 4 * (2 : ℝ) ^ d) ^ 2 ≤
      ((d : ℝ) * (Nat.choose (d - 1) (d / 2) : ℝ)) ^ 2 := by
    have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    rw [mul_pow, div_pow, Real.sq_sqrt hd0]
    rcases Nat.even_or_odd d with ⟨k, hk⟩ | ⟨r, hr⟩
    · have hk1 : 1 ≤ k := by omega
      obtain ⟨r, rfl⟩ : ∃ r, k = r + 1 := ⟨k - 1, by omega⟩
      have hd_eq : d = 2 * r + 2 := by omega
      subst hd_eq
      have hdiv : (2 * r + 2) / 2 = r + 1 := by omega
      have hsub : 2 * r + 2 - 1 = 2 * r + 1 := by omega
      rw [hdiv, hsub]
      have hdouble : 2 * Nat.choose (2 * r + 1) (r + 1) = Nat.choose (2 * (r + 1)) (r + 1) := by
        have h1 := succ_mul_choose_eq' (2 * r + 1) r
        have hsym : Nat.choose (2 * r + 1) (r + 1) = Nat.choose (2 * r + 1) r := by
          have h := Nat.choose_symm (by omega : r + 1 ≤ 2 * r + 1)
          have hsub' : 2 * r + 1 - (r + 1) = r := by omega
          rw [hsub'] at h
          exact h.symm
        have h2 : (r + 1) * (2 * Nat.choose (2 * r + 1) (r + 1)) =
            (r + 1) * Nat.choose (2 * (r + 1)) (r + 1) := by
          rw [hsym]
          have h1' : (2 * r + 2) * Nat.choose (2 * r + 1) r =
              (r + 1) * Nat.choose (2 * r + 2) (r + 1) := by
            simpa [Nat.add_assoc] using h1
          have : 2 * (r + 1) = 2 * r + 2 := by ring
          rw [this]
          linarith
        exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos r) h2
      have hdoubleR : 2 * (Nat.choose (2 * r + 1) (r + 1) : ℝ) =
          (Nat.choose (2 * (r + 1)) (r + 1) : ℝ) := by
        exact_mod_cast hdouble
      have hcb : (16 : ℝ) ^ (r + 1) ≤
          (4 * ((r + 1 : ℕ) : ℝ) + 1) * (Nat.choose (2 * (r + 1)) (r + 1) : ℝ) ^ 2 := by
        exact_mod_cast central_binom_sq_bound (r + 1)
      have hpow : ((2 : ℝ) ^ (2 * r + 2)) ^ 2 = (16 : ℝ) ^ (r + 1) := by
        calc
          ((2 : ℝ) ^ (2 * r + 2)) ^ 2 = (2 : ℝ) ^ (4 * (r + 1)) := by
            rw [← pow_mul]
            congr 1
            ring
          _ = ((2 : ℝ) ^ 4) ^ (r + 1) := by rw [pow_mul]
          _ = (16 : ℝ) ^ (r + 1) := by norm_num
      rw [hpow]
      have hcast : ((2 * r + 2 : ℕ) : ℝ) = 2 * (r : ℝ) + 2 := by push_cast; ring
      rw [hcast]
      have hcb' : (16 : ℝ) ^ (r + 1) ≤
          (4 * (r : ℝ) + 5) * (4 * (Nat.choose (2 * r + 1) (r + 1) : ℝ) ^ 2) := by
        have hsq' : (Nat.choose (2 * (r + 1)) (r + 1) : ℝ) ^ 2 =
            4 * (Nat.choose (2 * r + 1) (r + 1) : ℝ) ^ 2 := by
          rw [← hdoubleR]
          ring
        have hlin : 4 * ((r + 1 : ℕ) : ℝ) + 1 = 4 * (r : ℝ) + 5 := by push_cast; ring
        rw [hsq', hlin] at hcb
        exact hcb
      have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
      have hc2 : (0 : ℝ) ≤ (Nat.choose (2 * r + 1) (r + 1) : ℝ) ^ 2 := sq_nonneg _
      nlinarith
    · subst hr
      have hdiv : (2 * r + 1) / 2 = r := by omega
      have hsub : 2 * r + 1 - 1 = 2 * r := by omega
      rw [hdiv, hsub]
      have hcb : (16 : ℝ) ^ r ≤ (4 * (r : ℝ) + 1) * (Nat.choose (2 * r) r : ℝ) ^ 2 := by
        exact_mod_cast central_binom_sq_bound r
      have hpow : ((2 : ℝ) ^ (2 * r + 1)) ^ 2 = 4 * (16 : ℝ) ^ r := by
        calc
          ((2 : ℝ) ^ (2 * r + 1)) ^ 2 = (2 : ℝ) ^ (4 * r + 2) := by
            rw [← pow_mul]
            congr 1
            ring
          _ = (2 : ℝ) ^ 2 * ((2 : ℝ) ^ 4) ^ r := by
            rw [pow_add, pow_mul]
            ring
          _ = 4 * (16 : ℝ) ^ r := by norm_num
      rw [hpow]
      have hcast : ((2 * r + 1 : ℕ) : ℝ) = 2 * (r : ℝ) + 1 := by push_cast; ring
      rw [hcast]
      have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
      have hc2 : (0 : ℝ) ≤ (Nat.choose (2 * r) r : ℝ) ^ 2 := sq_nonneg _
      nlinarith
  have hnonneg : 0 ≤ (d : ℝ) * (Nat.choose (d - 1) (d / 2) : ℝ) := by positivity
  nlinarith [sq_nonneg (Real.sqrt (d : ℝ) / 4 * (2 : ℝ) ^ d -
    (d : ℝ) * (Nat.choose (d - 1) (d / 2) : ℝ))]

private lemma exists_coord_equiv (V : Submodule (ZMod 2) (𝔽₂ n)) :
    ∃ P : Finset (Fin n), P.card = Module.finrank (ZMod 2) V ∧
      Function.Bijective (fun x : V => (fun i : P => (x : 𝔽₂ n) i.1)) := by
  let f : Fin n → Module.Dual (ZMod 2) V := fun i => (LinearMap.proj i).comp V.subtype
  have hspan : Submodule.span (ZMod 2) (Set.range f) = ⊤ := by
    rw [eq_top_iff]
    intro φ _
    obtain ⟨W, hW⟩ := Submodule.exists_isCompl V
    let p : 𝔽₂ n →ₗ[ZMod 2] V := V.projectionOnto W hW
    let ψ : 𝔽₂ n →ₗ[ZMod 2] ZMod 2 := φ.comp p
    have hφ : φ = ∑ i : Fin n, ψ (Pi.single i 1) • f i := by
      ext ⟨x, hx⟩
      have hpx : p x = ⟨x, hx⟩ := Submodule.projectionOnto_apply_left hW ⟨x, hx⟩
      have hxsum : x = ∑ i : Fin n, x i • Pi.single i (1 : ZMod 2) := by
        ext j
        simp [Finset.sum_apply, Pi.single_apply]
      calc
        φ ⟨x, hx⟩ = ψ x := by simp [ψ, hpx]
        _ = ψ (∑ i : Fin n, x i • Pi.single i (1 : ZMod 2)) := by rw [← hxsum]
        _ = ∑ i : Fin n, x i * ψ (Pi.single i 1) := by
              simp [map_sum, map_smul, smul_eq_mul]
        _ = (∑ i : Fin n, ψ (Pi.single i 1) • f i) ⟨x, hx⟩ := by
              simp [f, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, mul_comm]
    rw [hφ]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  obtain ⟨s, hs_sub, hs_span, hs_ind⟩ := exists_linearIndependent (ZMod 2) (Set.range f)
  have hs_top : Submodule.span (ZMod 2) s = ⊤ := hs_span.trans hspan
  have hchoose : ∀ g : s, ∃ i : Fin n, f i = g.1 := fun g => hs_sub g.2
  choose g_idx hg_idx using hchoose
  have hs_fin : s.Finite := (Set.finite_range f).subset hs_sub
  have _ : Fintype s := hs_fin.fintype
  let P : Finset (Fin n) := Finset.univ.image g_idx
  have hg_inj : Function.Injective g_idx := by
    intro a b hab
    apply Subtype.ext
    rw [← hg_idx a, ← hg_idx b, hab]
  have hPcard : P.card = Module.finrank (ZMod 2) V := by
    have h1 : P.card = Fintype.card s := Finset.card_image_of_injective _ hg_inj
    let b : Module.Basis s (ZMod 2) (Module.Dual (ZMod 2) V) :=
      Module.Basis.mk hs_ind (by rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq, hs_top])
    have h2 : Fintype.card s = Module.finrank (ZMod 2) (Module.Dual (ZMod 2) V) :=
      (Module.finrank_eq_card_basis b).symm
    have h3 : Module.finrank (ZMod 2) (Module.Dual (ZMod 2) V) = Module.finrank (ZMod 2) V :=
      Subspace.dual_finrank_eq
    omega
  refine ⟨P, hPcard, ?_⟩
  have hcard_eq : Fintype.card V = Fintype.card (P → ZMod 2) := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card, Fintype.card_fun, ZMod.card,
      Fintype.card_coe, hPcard]
  have hinj : Function.Injective (fun x : V => (fun i : P => (x : 𝔽₂ n) i.1)) := by
    intro x y hxy
    apply Subtype.ext
    ext i
    have hker : ∀ g ∈ s, g (x - y) = 0 := by
      intro g hg
      have hmem : g_idx ⟨g, hg⟩ ∈ P := Finset.mem_image_of_mem _ (Finset.mem_univ _)
      have heq : (x : 𝔽₂ n) (g_idx ⟨g, hg⟩) = (y : 𝔽₂ n) (g_idx ⟨g, hg⟩) :=
        congrFun hxy ⟨g_idx ⟨g, hg⟩, hmem⟩
      have hfg : g = f (g_idx ⟨g, hg⟩) := (hg_idx ⟨g, hg⟩).symm
      rw [hfg]
      simp [f, heq]
    have hall : ∀ g : Module.Dual (ZMod 2) V, g (x - y) = 0 := by
      intro g
      have hg : g ∈ Submodule.span (ZMod 2) s := by rw [hs_top]; trivial
      refine Submodule.span_induction (p := fun g _ => g (x - y) = 0) ?_ ?_ ?_ ?_ hg
      · exact hker
      · simp
      · intro a b _ _ ha hb; simp [ha, hb]
      · intro c a _ ha; simp [ha]
    have hi := hall (f i)
    simp only [f, LinearMap.comp_apply, Submodule.subtype_apply, LinearMap.proj_apply,
      AddSubgroupClass.coe_sub, Pi.sub_apply, sub_eq_zero] at hi
    exact hi
  exact (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, hcard_eq⟩

private lemma weight_le_of_subset {P : Finset (Fin n)} (x : 𝔽₂ n) :
    (Finset.univ.filter fun i : P => x i.1 = 1).card ≤
      (Finset.univ.filter fun i : Fin n => x i = 1).card := by
  refine Finset.card_le_card_of_injOn (fun i : P => i.1) ?_ ?_
  · intro i hi
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact hi
  · intro a _ b _ hab
    exact Subtype.ext hab

private lemma sum_max_weight_over_cube (P : Finset (Fin n)) (m : ℕ) :
    ∑ y : (P → ZMod 2), max (2 * ((Finset.univ.filter fun i : P => y i = 1).card : ℝ) - (m : ℝ)) 0 =
      ∑ j ∈ Finset.range (P.card + 1),
        (Nat.choose P.card j : ℝ) * max (2 * (j : ℝ) - (m : ℝ)) 0 := by
  let e : (P → ZMod 2) ≃ Finset P :=
    { toFun := fun y => Finset.univ.filter fun i : P => y i = 1
      invFun := fun S i => if i ∈ S then 1 else 0
      left_inv := fun y => by
        ext i
        rcases zmod2_eq_zero_or_one (y i) with h0 | h1
        · simp [h0]
        · simp [h1]
      right_inv := fun S => by
        ext i
        by_cases h : i ∈ S <;> simp [h] }
  have heq_sum :
      ∑ y : (P → ZMod 2), max (2 * ((Finset.univ.filter fun i : P => y i = 1).card : ℝ) - (m : ℝ)) 0 =
      ∑ S : Finset P, max (2 * (S.card : ℝ) - (m : ℝ)) 0 :=
    Fintype.sum_equiv e
      (fun y => max (2 * ((Finset.univ.filter fun i : P => y i = 1).card : ℝ) - (m : ℝ)) 0)
      (fun S => max (2 * (S.card : ℝ) - (m : ℝ)) 0)
      (fun _ => rfl)
  rw [heq_sum]
  have hpart : (Finset.univ : Finset (Finset P)) =
      (Finset.range (P.card + 1)).biUnion (fun j => (Finset.univ : Finset P).powersetCard j) := by
    ext S
    simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard,
      Finset.subset_univ, true_and, true_iff]
    refine ⟨S.card, ?_, rfl⟩
    have := Finset.card_le_univ S
    rw [Fintype.card_coe] at this
    omega
  rw [hpart, Finset.sum_biUnion]
  · apply Finset.sum_congr rfl
    intro j _
    have hconst : ∀ S ∈ (Finset.univ : Finset P).powersetCard j,
        max (2 * (S.card : ℝ) - (m : ℝ)) 0 = max (2 * (j : ℝ) - (m : ℝ)) 0 := by
      intro S hS
      rw [Finset.mem_powersetCard] at hS
      rw [hS.2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
  · intro i _ j _ hij
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro S hSi hSj
    rw [Finset.mem_powersetCard] at hSi hSj
    exact hij (hSi.2.symm.trans hSj.2)

private lemma stability_weight_bound (V : Submodule (ZMod 2) (𝔽₂ n)) (ε : ℝ) (hε : 0 ≤ ε)
    (hstab : IsCodimOneStable
      {x : 𝔽₂ n | n < 2 * (Finset.univ.filter fun i ↦ x i = 1).card} V ε) :
    (∑ x : V, max (2 * ((Finset.univ.filter fun i : Fin n => (x : 𝔽₂ n) i = 1).card : ℝ) -
      (n : ℝ)) 0) / (Fintype.card V : ℝ) ≤ (n : ℝ) * ε := by
  let A : Set (𝔽₂ n) := {x | n < 2 * (Finset.univ.filter fun i ↦ x i = 1).card}
  let I₁ : Finset (Fin n) := Finset.univ.filter fun i : Fin n => ∃ x ∈ V, x i = 1
  have hVcard_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by positivity
  have hVncard : ((V : Set (𝔽₂ n)).ncard : ℝ) = (Fintype.card V : ℝ) := by
    have : (V : Set (𝔽₂ n)).ncard = Fintype.card V := by
      change Nat.card V = Fintype.card V
      exact Nat.card_eq_fintype_card
    exact_mod_cast this
  have hstep : ∀ i ∈ I₁,
      (((Finset.univ.filter fun x : V => (x : 𝔽₂ n) ∈ A ∧ (x : 𝔽₂ n) i = 1).card : ℝ) -
        ((Finset.univ.filter fun x : V => (x : 𝔽₂ n) ∈ A ∧ (x : 𝔽₂ n) i = 0).card : ℝ)) /
          (Fintype.card V : ℝ) ≤ ε := by
    intro i hi
    rw [Finset.mem_filter] at hi
    obtain ⟨x₀, hx₀V, hx₀i⟩ := hi.2
    let φ : V →ₗ[ZMod 2] ZMod 2 := (LinearMap.proj i).comp V.subtype
    have hφne : φ ≠ 0 := by
      intro h0
      have := LinearMap.congr_fun h0 ⟨x₀, hx₀V⟩
      simp [φ, hx₀i] at this
    let W : Submodule (ZMod 2) (𝔽₂ n) := (LinearMap.ker φ).map V.subtype
    have hWV : W ≤ V := by
      intro x hx
      rcases hx with ⟨y, _, rfl⟩
      exact y.2
    have hWrank : Module.finrank (ZMod 2) W + 1 = Module.finrank (ZMod 2) V := by
      have hker := Module.Dual.finrank_ker_add_one_of_ne_zero hφne
      have hmap : Module.finrank (ZMod 2) W = Module.finrank (ZMod 2) (LinearMap.ker φ) :=
        Submodule.finrank_map_subtype_eq V (LinearMap.ker φ)
      omega
    have hWmem : ∀ x : 𝔽₂ n, x ∈ W ↔ x ∈ V ∧ x i = 0 := by
      intro x
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨y.2, hy⟩
      · rintro ⟨hxV, hxi⟩
        exact ⟨⟨x, hxV⟩, hxi, rfl⟩
    have hWcard : (W : Set (𝔽₂ n)).ncard * 2 = Fintype.card V := by
      have h1 : (W : Set (𝔽₂ n)).ncard = 2 ^ Module.finrank (ZMod 2) W := by
        change Nat.card W = _
        rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_eq_fintype_card, ZMod.card]
      have h2 : Fintype.card V = 2 ^ Module.finrank (ZMod 2) V := by
        rw [Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card]
      rw [h1, h2, ← hWrank, pow_succ]
    have hVA : ((V : Set (𝔽₂ n)) ∩ A).ncard =
        (Finset.univ.filter fun x : V => (x : 𝔽₂ n) ∈ A).card := by
      let S : Finset (𝔽₂ n) :=
        (Finset.univ.filter fun x : V => (x : 𝔽₂ n) ∈ A).map ⟨Subtype.val, Subtype.val_injective⟩
      have hS : (S : Set (𝔽₂ n)) = (V : Set (𝔽₂ n)) ∩ A := by
        ext x
        simp only [S, Finset.coe_map, Function.Embedding.coeFn_mk, Set.mem_image,
          Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_inter_iff,
          SetLike.mem_coe]
        constructor
        · rintro ⟨y, hy, rfl⟩; exact ⟨y.2, hy⟩
        · rintro ⟨hxV, hxA⟩; exact ⟨⟨x, hxV⟩, hxA, rfl⟩
      rw [← hS, Set.ncard_coe_finset, Finset.card_map]
    have hWA : ((W : Set (𝔽₂ n)) ∩ A).ncard =
        (Finset.univ.filter fun x : V => (x : 𝔽₂ n) ∈ A ∧ (x : 𝔽₂ n) i = 0).card := by
      let S : Finset (𝔽₂ n) :=
        (Finset.univ.filter fun x : V => (x : 𝔽₂ n) ∈ A ∧ (x : 𝔽₂ n) i = 0).map
          ⟨Subtype.val, Subtype.val_injective⟩
      have hS : (S : Set (𝔽₂ n)) = (W : Set (𝔽₂ n)) ∩ A := by
        ext x
        simp only [S, Finset.coe_map, Function.Embedding.coeFn_mk, Set.mem_image,
          Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_inter_iff,
          SetLike.mem_coe, hWmem]
        constructor
        · rintro ⟨y, ⟨hyA, hy0⟩, rfl⟩; exact ⟨⟨y.2, hy0⟩, hyA⟩
        · rintro ⟨⟨hxV, hx0⟩, hxA⟩; exact ⟨⟨x, hxV⟩, ⟨hxA, hx0⟩, rfl⟩
      rw [← hS, Set.ncard_coe_finset, Finset.card_map]
    have hsplit : (Finset.univ.filter fun x : V => (x : 𝔽₂ n) ∈ A).card =
        (Finset.univ.filter fun x : V => (x : 𝔽₂ n) ∈ A ∧ (x : 𝔽₂ n) i = 1).card +
        (Finset.univ.filter fun x : V => (x : 𝔽₂ n) ∈ A ∧ (x : 𝔽₂ n) i = 0).card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
        constructor
        · intro hxA
          rcases zmod2_eq_zero_or_one ((x : 𝔽₂ n) i) with h0 | h1
          · exact Or.inr ⟨hxA, h0⟩
          · exact Or.inl ⟨hxA, h1⟩
        · rintro (⟨hxA, _⟩ | ⟨hxA, _⟩) <;> exact hxA
      · rw [Finset.disjoint_left]
        intro x h1 h0
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h0
        have : (1 : ZMod 2) = 0 := h1.2.symm.trans h0.2
        exact one_ne_zero this
    have hdens : subspaceDensity A V - subspaceDensity A W =
        (((Finset.univ.filter fun x : V => (x : 𝔽₂ n) ∈ A ∧ (x : 𝔽₂ n) i = 1).card : ℝ) -
          ((Finset.univ.filter fun x : V => (x : 𝔽₂ n) ∈ A ∧ (x : 𝔽₂ n) i = 0).card : ℝ)) /
            (Fintype.card V : ℝ) := by
      unfold subspaceDensity
      rw [hVncard, hVA, hWA]
      have hWcardR : ((W : Set (𝔽₂ n)).ncard : ℝ) = (Fintype.card V : ℝ) / 2 := by
        have : ((W : Set (𝔽₂ n)).ncard : ℝ) * 2 = (Fintype.card V : ℝ) := by
          exact_mod_cast hWcard
        linarith
      rw [hWcardR]
      have hsplitR : ((Finset.univ.filter fun x : V => (x : 𝔽₂ n) ∈ A).card : ℝ) =
          ((Finset.univ.filter fun x : V => (x : 𝔽₂ n) ∈ A ∧ (x : 𝔽₂ n) i = 1).card : ℝ) +
          ((Finset.univ.filter fun x : V => (x : 𝔽₂ n) ∈ A ∧ (x : 𝔽₂ n) i = 0).card : ℝ) := by
        exact_mod_cast hsplit
      rw [hsplitR]
      field_simp [hVcard_pos.ne']
      ring
    have habs := hstab W hWV hWrank
    rw [← hdens]
    exact le_trans (le_abs_self _) habs
  have hsum_le : ∑ i ∈ I₁,
      (((Finset.univ.filter fun x : V => (x : 𝔽₂ n) ∈ A ∧ (x : 𝔽₂ n) i = 1).card : ℝ) -
        ((Finset.univ.filter fun x : V => (x : 𝔽₂ n) ∈ A ∧ (x : 𝔽₂ n) i = 0).card : ℝ)) /
          (Fintype.card V : ℝ) ≤ (n : ℝ) * ε := by
    calc
      ∑ i ∈ I₁, _ ≤ ∑ _i ∈ I₁, ε := Finset.sum_le_sum hstep
      _ = (I₁.card : ℝ) * ε := by simp
      _ ≤ (n : ℝ) * ε := by
        gcongr
        have : I₁.card ≤ Fintype.card (Fin n) := Finset.card_le_univ I₁
        simpa using this
  have hswap : ∑ i ∈ I₁,
      (((Finset.univ.filter fun x : V => (x : 𝔽₂ n) ∈ A ∧ (x : 𝔽₂ n) i = 1).card : ℝ) -
        ((Finset.univ.filter fun x : V => (x : 𝔽₂ n) ∈ A ∧ (x : 𝔽₂ n) i = 0).card : ℝ)) =
      ∑ x : V, if (x : 𝔽₂ n) ∈ A then
        (2 * ((Finset.univ.filter fun i : Fin n => (x : 𝔽₂ n) i = 1).card : ℝ) - (I₁.card : ℝ))
      else 0 := by
    have h1 : ∀ i ∈ I₁,
        (((Finset.univ.filter fun x : V => (x : 𝔽₂ n) ∈ A ∧ (x : 𝔽₂ n) i = 1).card : ℝ) -
          ((Finset.univ.filter fun x : V => (x : 𝔽₂ n) ∈ A ∧ (x : 𝔽₂ n) i = 0).card : ℝ)) =
        ∑ x : V, if (x : 𝔽₂ n) ∈ A then
          (if (x : 𝔽₂ n) i = 1 then (1 : ℝ) else (-1 : ℝ))
        else 0 := by
      intro i _
      have ha : ((Finset.univ.filter fun x : V => (x : 𝔽₂ n) ∈ A ∧ (x : 𝔽₂ n) i = 1).card : ℝ) =
          ∑ x : V, if (x : 𝔽₂ n) ∈ A ∧ (x : 𝔽₂ n) i = 1 then (1 : ℝ) else 0 := by
        simp [Finset.sum_boole]
      have hb : ((Finset.univ.filter fun x : V => (x : 𝔽₂ n) ∈ A ∧ (x : 𝔽₂ n) i = 0).card : ℝ) =
          ∑ x : V, if (x : 𝔽₂ n) ∈ A ∧ (x : 𝔽₂ n) i = 0 then (1 : ℝ) else 0 := by
        simp [Finset.sum_boole]
      rw [ha, hb, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro x _
      by_cases hxA : (x : 𝔽₂ n) ∈ A
      · rcases zmod2_eq_zero_or_one ((x : 𝔽₂ n) i) with h0 | h1
        · simp [hxA, h0]
        · simp [hxA, h1]
      · simp [hxA]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hxA : (x : 𝔽₂ n) ∈ A
    · simp only [hxA, ↓reduceIte]
      have hsub_ones : (Finset.univ.filter fun i : Fin n => (x : 𝔽₂ n) i = 1) =
          I₁.filter fun i : Fin n => (x : 𝔽₂ n) i = 1 := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, I₁]
        constructor
        · intro hi; exact ⟨⟨x, x.2, hi⟩, hi⟩
        · exact And.right
      have hsum_i : ∑ i ∈ I₁, (if (x : 𝔽₂ n) i = 1 then (1 : ℝ) else (-1 : ℝ)) =
          2 * ((I₁.filter fun i : Fin n => (x : 𝔽₂ n) i = 1).card : ℝ) - (I₁.card : ℝ) := by
        have hrew : ∀ i ∈ I₁,
            (if (x : 𝔽₂ n) i = 1 then (1 : ℝ) else (-1 : ℝ)) =
              2 * (if (x : 𝔽₂ n) i = 1 then (1 : ℝ) else 0) - 1 := by
          intro i _
          split_ifs <;> ring
        rw [Finset.sum_congr rfl hrew, Finset.sum_sub_distrib, ← Finset.mul_sum,
          Finset.sum_boole, Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [hsum_i, ← hsub_ones]
    · simp [hxA]
  have hterm_le : ∀ x : V,
      max (2 * ((Finset.univ.filter fun i : Fin n => (x : 𝔽₂ n) i = 1).card : ℝ) - (n : ℝ)) 0 ≤
        if (x : 𝔽₂ n) ∈ A then
          (2 * ((Finset.univ.filter fun i : Fin n => (x : 𝔽₂ n) i = 1).card : ℝ) - (I₁.card : ℝ))
        else 0 := by
    intro x
    have hI1le : (I₁.card : ℝ) ≤ (n : ℝ) := by
      have : I₁.card ≤ Fintype.card (Fin n) := Finset.card_le_univ I₁
      exact_mod_cast (by simpa using this : I₁.card ≤ n)
    by_cases hxA : (x : 𝔽₂ n) ∈ A
    · simp only [hxA, ↓reduceIte]
      have hgt : (n : ℝ) < 2 * ((Finset.univ.filter fun i : Fin n => (x : 𝔽₂ n) i = 1).card : ℝ) := by
        exact_mod_cast hxA
      rw [max_eq_left (by linarith)]
      linarith
    · simp only [hxA, ↓reduceIte]
      have hle : 2 * ((Finset.univ.filter fun i : Fin n => (x : 𝔽₂ n) i = 1).card : ℝ) ≤ (n : ℝ) := by
        have : ¬ n < 2 * (Finset.univ.filter fun i : Fin n => (x : 𝔽₂ n) i = 1).card := hxA
        exact_mod_cast (not_lt.mp this)
      rw [max_eq_right (by linarith)]
  calc
    (∑ x : V, max (2 * ((Finset.univ.filter fun i : Fin n => (x : 𝔽₂ n) i = 1).card : ℝ) -
        (n : ℝ)) 0) / (Fintype.card V : ℝ)
        ≤ (∑ x : V, if (x : 𝔽₂ n) ∈ A then
            (2 * ((Finset.univ.filter fun i : Fin n => (x : 𝔽₂ n) i = 1).card : ℝ) -
              (I₁.card : ℝ))
          else 0) / (Fintype.card V : ℝ) := by
          gcongr
          exact hterm_le _
    _ = (∑ i ∈ I₁,
          (((Finset.univ.filter fun x : V => (x : 𝔽₂ n) ∈ A ∧ (x : 𝔽₂ n) i = 1).card : ℝ) -
            ((Finset.univ.filter fun x : V => (x : 𝔽₂ n) ∈ A ∧ (x : 𝔽₂ n) i = 0).card : ℝ))) /
          (Fintype.card V : ℝ) := by rw [← hswap]
    _ = ∑ i ∈ I₁,
          (((Finset.univ.filter fun x : V => (x : 𝔽₂ n) ∈ A ∧ (x : 𝔽₂ n) i = 1).card : ℝ) -
            ((Finset.univ.filter fun x : V => (x : 𝔽₂ n) ∈ A ∧ (x : 𝔽₂ n) i = 0).card : ℝ)) /
          (Fintype.card V : ℝ) := by rw [Finset.sum_div]
    _ ≤ (n : ℝ) * ε := hsum_le

private lemma codim_lower_from_stability (V : Submodule (ZMod 2) (𝔽₂ n)) (ε : ℝ) (hε : 0 ≤ ε)
    (hd : 1 ≤ Module.finrank (ZMod 2) V)
    (hstab : IsCodimOneStable
      {x : 𝔽₂ n | n < 2 * (Finset.univ.filter fun i ↦ x i = 1).card} V ε) :
    Real.sqrt (Module.finrank (ZMod 2) V : ℝ) / 4 ≤
      (n : ℝ) * ε + ((n - Module.finrank (ZMod 2) V : ℕ) : ℝ) := by
  set d := Module.finrank (ZMod 2) V
  have hdn : d ≤ n := by
    have := Submodule.finrank_le V
    simpa [𝔽₂, 𝔽] using this
  obtain ⟨P, hPcard, hPbij⟩ := exists_coord_equiv V
  let e : V ≃ (P → ZMod 2) := Equiv.ofBijective _ hPbij
  have hVcard : (Fintype.card V : ℝ) = (2 : ℝ) ^ d := by
    have : Fintype.card V = 2 ^ d := by
      rw [Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card]
    exact_mod_cast this
  have hstab_bound := stability_weight_bound V ε hε hstab
  have hproj_le :
      ∑ y : (P → ZMod 2), max (2 * ((Finset.univ.filter fun i : P => y i = 1).card : ℝ) - (n : ℝ)) 0 ≤
      ∑ x : V, max (2 * ((Finset.univ.filter fun i : Fin n => (x : 𝔽₂ n) i = 1).card : ℝ) - (n : ℝ)) 0 := by
    rw [← Equiv.sum_comp e]
    apply Finset.sum_le_sum
    intro x _
    have hwt : ((Finset.univ.filter fun i : P => (x : 𝔽₂ n) i.1 = 1).card : ℝ) ≤
        ((Finset.univ.filter fun i : Fin n => (x : 𝔽₂ n) i = 1).card : ℝ) := by
      exact_mod_cast weight_le_of_subset (P := P) (x : 𝔽₂ n)
    dsimp only [e, Equiv.ofBijective_apply]
    exact max_le_max_right 0 (by linarith)
  have hcube := sum_max_weight_over_cube P n
  rw [hPcard] at hcube
  have hshift :
      ∑ j ∈ Finset.range (d + 1), (Nat.choose d j : ℝ) * max (2 * (j : ℝ) - (d : ℝ)) 0 -
        ((n - d : ℕ) : ℝ) * (2 : ℝ) ^ d ≤
      ∑ j ∈ Finset.range (d + 1), (Nat.choose d j : ℝ) * max (2 * (j : ℝ) - (n : ℝ)) 0 := by
    have hsum_choose : ∑ j ∈ Finset.range (d + 1), (Nat.choose d j : ℝ) = (2 : ℝ) ^ d := by
      exact_mod_cast Nat.sum_range_choose d
    have hsub_eq : ((n - d : ℕ) : ℝ) * (2 : ℝ) ^ d =
        ∑ j ∈ Finset.range (d + 1), (Nat.choose d j : ℝ) * ((n - d : ℕ) : ℝ) := by
      rw [← Finset.sum_mul, hsum_choose, mul_comm]
    rw [hsub_eq, ← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro j _
    have hnd : ((n - d : ℕ) : ℝ) = (n : ℝ) - (d : ℝ) := Nat.cast_sub hdn
    have hmax : max (2 * (j : ℝ) - (d : ℝ)) 0 - ((n - d : ℕ) : ℝ) ≤
        max (2 * (j : ℝ) - (n : ℝ)) 0 := by
      rw [hnd]
      by_cases h : 2 * (j : ℝ) - (d : ℝ) ≤ 0
      · rw [max_eq_right h]
        have : 0 ≤ (n : ℝ) - (d : ℝ) := by
          have : (d : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hdn
          linarith
        exact le_trans (by linarith) (le_max_right _ _)
      · rw [max_eq_left (by linarith)]
        exact le_trans (by linarith) (le_max_left _ _)
    have hc0 : (0 : ℝ) ≤ (Nat.choose d j : ℝ) := Nat.cast_nonneg _
    calc
      (Nat.choose d j : ℝ) * max (2 * (j : ℝ) - (d : ℝ)) 0 -
          (Nat.choose d j : ℝ) * ((n - d : ℕ) : ℝ)
          = (Nat.choose d j : ℝ) * (max (2 * (j : ℝ) - (d : ℝ)) 0 - ((n - d : ℕ) : ℝ)) := by ring
      _ ≤ (Nat.choose d j : ℝ) * max (2 * (j : ℝ) - (n : ℝ)) 0 := by gcongr
  have htail_le :
      ∑ j ∈ Finset.Icc (d / 2 + 1) d, (2 * (j : ℝ) - (d : ℝ)) * (Nat.choose d j : ℝ) ≤
      ∑ j ∈ Finset.range (d + 1), (Nat.choose d j : ℝ) * max (2 * (j : ℝ) - (d : ℝ)) 0 := by
    have hsub : Finset.Icc (d / 2 + 1) d ⊆ Finset.range (d + 1) := by
      intro j hj
      rw [Finset.mem_Icc] at hj
      rw [Finset.mem_range]
      omega
    calc
      ∑ j ∈ Finset.Icc (d / 2 + 1) d, (2 * (j : ℝ) - (d : ℝ)) * (Nat.choose d j : ℝ)
          = ∑ j ∈ Finset.Icc (d / 2 + 1) d,
              (Nat.choose d j : ℝ) * max (2 * (j : ℝ) - (d : ℝ)) 0 := by
            apply Finset.sum_congr rfl
            intro j hj
            rw [Finset.mem_Icc] at hj
            have hge : (d : ℝ) ≤ 2 * (j : ℝ) := by
              have : d ≤ 2 * j := by omega
              exact_mod_cast this
            rw [max_eq_left (by linarith), mul_comm]
      _ ≤ ∑ j ∈ Finset.range (d + 1),
            (Nat.choose d j : ℝ) * max (2 * (j : ℝ) - (d : ℝ)) 0 := by
          apply Finset.sum_le_sum_of_subset_of_nonneg hsub
          intro j _ _
          positivity
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
  have hlow := choose_tail_lower d hd
  rw [← choose_tail_sum d hd] at hlow
  have hchain :
      (∑ j ∈ Finset.Icc (d / 2 + 1) d, (2 * (j : ℝ) - (d : ℝ)) * (Nat.choose d j : ℝ)) / (2 : ℝ) ^ d -
        ((n - d : ℕ) : ℝ) ≤ (n : ℝ) * ε := by
    calc
      (∑ j ∈ Finset.Icc (d / 2 + 1) d, (2 * (j : ℝ) - (d : ℝ)) * (Nat.choose d j : ℝ)) / (2 : ℝ) ^ d -
          ((n - d : ℕ) : ℝ)
          = (∑ j ∈ Finset.Icc (d / 2 + 1) d, (2 * (j : ℝ) - (d : ℝ)) * (Nat.choose d j : ℝ) -
              ((n - d : ℕ) : ℝ) * (2 : ℝ) ^ d) / (2 : ℝ) ^ d := by
            field_simp [h2pos.ne']
      _ ≤ (∑ j ∈ Finset.range (d + 1), (Nat.choose d j : ℝ) * max (2 * (j : ℝ) - (d : ℝ)) 0 -
              ((n - d : ℕ) : ℝ) * (2 : ℝ) ^ d) / (2 : ℝ) ^ d := by
            gcongr
      _ ≤ (∑ j ∈ Finset.range (d + 1),
              (Nat.choose d j : ℝ) * max (2 * (j : ℝ) - (n : ℝ)) 0) / (2 : ℝ) ^ d := by
            gcongr
      _ = (∑ y : (P → ZMod 2),
              max (2 * ((Finset.univ.filter fun i : P => y i = 1).card : ℝ) - (n : ℝ)) 0) /
            (2 : ℝ) ^ d := by rw [← hcube]
      _ ≤ (∑ x : V,
              max (2 * ((Finset.univ.filter fun i : Fin n => (x : 𝔽₂ n) i = 1).card : ℝ) - (n : ℝ)) 0) /
            (Fintype.card V : ℝ) := by
            rw [hVcard]
            gcongr
      _ ≤ (n : ℝ) * ε := hstab_bound
  linarith

end Proof

/-- For arbitrarily small $\varepsilon$, the strict majority set in an odd-dimensional
binary cube forces every stable linear subspace to have codimension at least $c/\varepsilon$.
This follows from [IW23, Lemma 4.11] for affine restrictions of the majority function. -/
theorem green_89.variants.majority_lower_bound :
    ∃ c > (0 : ℝ), ∀ δ > (0 : ℝ), ∃ ε ∈ Set.Ioo (0 : ℝ) δ, ∃ n : ℕ, Odd n ∧
      ∀ V : Submodule (ZMod 2) (𝔽₂ n),
        IsCodimOneStable {x | n < 2 * (Finset.univ.filter fun i ↦ x i = 1).card} V ε →
          c / ε ≤ ((n - Module.finrank (ZMod 2) V : ℕ) : ℝ) := by
  refine ⟨(1 : ℝ) / 192, by norm_num, ?_⟩
  intro δ hδ
  obtain ⟨M₀, hM₀⟩ := exists_nat_gt (1 / (24 * δ))
  let M : ℕ := max M₀ 1
  have hM1 : 1 ≤ M := le_max_right _ _
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hMgt : 1 / (24 * δ) < (M : ℝ) := lt_of_lt_of_le hM₀ (by exact_mod_cast le_max_left M₀ 1)
  let ε : ℝ := 1 / (24 * (M : ℝ))
  have hεpos : 0 < ε := by positivity
  have hεlt : ε < δ := by
    rw [show ε = 1 / (24 * (M : ℝ)) from rfl, div_lt_iff₀ (by positivity)]
    have h1 : 1 < 24 * δ * (M : ℝ) := by
      have := (div_lt_iff₀ (by positivity : (0 : ℝ) < 24 * δ)).mp hMgt
      linarith
    linarith
  let n : ℕ := 2 * M ^ 2 + 1
  refine ⟨ε, ⟨hεpos, hεlt⟩, n, ⟨M ^ 2, rfl⟩, ?_⟩
  intro V hstab
  have hc_div : (1 : ℝ) / 192 / ε = (M : ℝ) / 8 := by
    dsimp only [ε]
    field_simp [hMpos.ne']
    ring
  rw [hc_div]
  set d := Module.finrank (ZMod 2) V
  set k := n - d
  by_cases hk : M ^ 2 < k
  · have hMle : (M : ℝ) ≤ (k : ℝ) := by
      have : M ≤ k := by
        have : M ≤ M ^ 2 := by nlinarith
        omega
      exact_mod_cast this
    linarith
  · have hkle : k ≤ M ^ 2 := not_lt.mp hk
    have hd_ge : M ^ 2 + 1 ≤ d := by omega
    have hd1 : 1 ≤ d := by omega
    have hcodim := codim_lower_from_stability V ε hεpos.le hd1 hstab
    have hsqrt : (M : ℝ) ≤ Real.sqrt (d : ℝ) := by
      rw [← Real.sqrt_sq hMpos.le]
      apply Real.sqrt_le_sqrt
      have : M ^ 2 ≤ d := by omega
      exact_mod_cast this
    have hne : (n : ℝ) * ε ≤ (M : ℝ) / 8 := by
      have hM1R : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
      have hMsq : (1 : ℝ) ≤ (M : ℝ) ^ 2 := by nlinarith
      have hnR : (n : ℝ) = 2 * (M : ℝ) ^ 2 + 1 := by
        dsimp only [n]
        push_cast
        ring
      rw [hnR]
      dsimp only [ε]
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    linarith

end Green89
