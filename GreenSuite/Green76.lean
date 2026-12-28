module

public import Mathlib

@[expose] public section

open scoped Finset

namespace Green76

/--
`HitsRichRectangles k A A'` says that every closed axis-parallel rectangle that contains at least
$k$ points of $A$ also contains a point of $A'$.

For $a = (a_1, a_2)$ and $b = (b_1, b_2)$, `Set.Icc a b` is the rectangle
$[a_1, b_1] \times [a_2, b_2]$. It is empty if $a_1 > b_1$ or $a_2 > b_2$, and it can be a segment
or a point.
-/
def HitsRichRectangles (k : ℕ) (A A' : Finset (ℝ × ℝ)) : Prop :=
  ∀ a b : ℝ × ℝ, k ≤ #{p ∈ A | p ∈ Set.Icc a b} → ∃ p ∈ A', p ∈ Set.Icc a b

section AES10

/-! ### Section 1: Reduction from `A : Finset (ℝ × ℝ)` to a permutation `π : Equiv.Perm (Fin n)` -/

private def gridRect {n : ℕ} (π : Equiv.Perm (Fin n)) (x₁ x₂ y₁ y₂ : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i => x₁ ≤ i.1 ∧ i.1 ≤ x₂ ∧ y₁ ≤ (π i).1 ∧ (π i).1 ≤ y₂

private def HitsRichGridRects {n : ℕ} (k : ℕ) (π : Equiv.Perm (Fin n)) (U : Finset (Fin n)) :
    Prop :=
  ∀ x₁ x₂ y₁ y₂ : ℕ, k ≤ #(gridRect π x₁ x₂ y₁ y₂) → ∃ i ∈ U, i ∈ gridRect π x₁ x₂ y₁ y₂

private lemma exists_grid_reduction (A : Finset (ℝ × ℝ)) :
    ∃ (eX : Fin #A ≃ A) (π : Equiv.Perm (Fin #A)),
      ∀ (k : ℕ) (U : Finset (Fin #A)),
        HitsRichGridRects k π U →
        HitsRichRectangles k A (U.image fun i => (eX i).1) := by
  classical
  let n := #A
  let AX : Finset (ℝ ×ₗ ℝ) := A.image toLex
  have hAX : #AX = n := Finset.card_image_of_injective A toLex.injective
  let isoX : Fin n ≃o AX := AX.orderIsoOfFin hAX
  let eX : Fin n ≃ A :=
    { toFun := fun i =>
        ⟨ofLex (isoX i).1, by
          have hmem := (isoX i).2
          rcases Finset.mem_image.mp hmem with ⟨p, hp, hEq⟩
          rw [← hEq]; simpa using hp⟩
      invFun := fun p =>
        isoX.symm ⟨toLex p.1, Finset.mem_image.mpr ⟨p.1, p.2, rfl⟩⟩
      left_inv := fun i => by
        apply isoX.injective
        ext
        simp
      right_inv := fun p => by
        apply Subtype.ext
        simp }
  have heX_mono : ∀ i j : Fin n, i ≤ j → (eX i).1.1 ≤ (eX j).1.1 := by
    intro i j hij
    have hlex : (isoX i).1 ≤ (isoX j).1 := isoX.monotone hij
    rcases Prod.Lex.le_iff.mp hlex with hlt | ⟨heq, _⟩
    · exact le_of_lt hlt
    · exact le_of_eq heq
  let swapLex : ℝ × ℝ → ℝ ×ₗ ℝ := fun p => toLex (p.2, p.1)
  have hswap_inj : Function.Injective swapLex := by
    intro p q h
    have h' : (p.2, p.1) = (q.2, q.1) := toLex.injective h
    exact Prod.ext (congrArg Prod.snd h') (congrArg Prod.fst h')
  let AY : Finset (ℝ ×ₗ ℝ) := A.image swapLex
  have hAY : #AY = n := Finset.card_image_of_injective A hswap_inj
  let isoY : Fin n ≃o AY := AY.orderIsoOfFin hAY
  let eY : Fin n ≃ A :=
    { toFun := fun j =>
        ⟨((ofLex (isoY j).1).2, (ofLex (isoY j).1).1), by
          have hmem := (isoY j).2
          rcases Finset.mem_image.mp hmem with ⟨p, hp, hEq⟩
          rw [← hEq]; simpa [swapLex] using hp⟩
      invFun := fun p =>
        isoY.symm ⟨swapLex p.1, Finset.mem_image.mpr ⟨p.1, p.2, rfl⟩⟩
      left_inv := fun j => by
        apply isoY.injective
        ext
        simp [swapLex]
      right_inv := fun p => by
        ext <;> simp [swapLex] }
  have heY_mono : ∀ i j : Fin n, i ≤ j → (eY i).1.2 ≤ (eY j).1.2 := by
    intro i j hij
    have hlex : (isoY i).1 ≤ (isoY j).1 := isoY.monotone hij
    rcases Prod.Lex.le_iff.mp hlex with hlt | ⟨heq, _⟩
    · exact le_of_lt hlt
    · exact le_of_eq heq
  let π : Equiv.Perm (Fin n) := eX.trans eY.symm
  have hπ_y : ∀ i : Fin n, (eY (π i)).1 = (eX i).1 := by
    intro i
    simp [π]
  refine ⟨eX, π, fun k U hU a b hcard => ?_⟩
  let Srect : Finset (ℝ × ℝ) := A.filter fun p => p ∈ Set.Icc a b
  let Irect : Finset (Fin n) := Finset.univ.filter fun i => (eX i).1 ∈ Set.Icc a b
  have hcard_eq : #Irect = #Srect := by
    refine Finset.card_bij (fun i _ => (eX i).1) ?_ ?_ ?_
    · intro i hi
      rw [Finset.mem_filter] at hi
      exact Finset.mem_filter.mpr ⟨(eX i).2, hi.2⟩
    · intro i₁ _ i₂ _ hEq
      exact eX.injective (Subtype.ext hEq)
    · intro p hp
      rw [Finset.mem_filter] at hp
      refine ⟨eX.symm ⟨p, hp.1⟩, ?_, by simp⟩
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, by simpa using hp.2⟩
  by_cases hne : Irect.Nonempty
  · let iMin : Fin n := Irect.min' hne
    let iMax : Fin n := Irect.max' hne
    have hiMin : iMin ∈ Irect := Finset.min'_mem Irect hne
    have hiMax : iMax ∈ Irect := Finset.max'_mem Irect hne
    let Jrect : Finset (Fin n) := Irect.image π
    have hJne : Jrect.Nonempty := hne.image π
    let jMin : Fin n := Jrect.min' hJne
    let jMax : Fin n := Jrect.max' hJne
    have hjMin : jMin ∈ Jrect := Finset.min'_mem Jrect hJne
    have hjMax : jMax ∈ Jrect := Finset.max'_mem Jrect hJne
    have hsub : Irect ⊆ gridRect π iMin.1 iMax.1 jMin.1 jMax.1 := by
      intro i hi
      rw [gridRect, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_, ?_, ?_, ?_⟩
      · exact Finset.min'_le Irect i hi
      · exact Finset.le_max' Irect i hi
      · exact Finset.min'_le Jrect (π i) (Finset.mem_image_of_mem π hi)
      · exact Finset.le_max' Jrect (π i) (Finset.mem_image_of_mem π hi)
    have hge : k ≤ #(gridRect π iMin.1 iMax.1 jMin.1 jMax.1) := by
      calc k ≤ #Srect := hcard
        _ = #Irect := hcard_eq.symm
        _ ≤ #(gridRect π iMin.1 iMax.1 jMin.1 jMax.1) := Finset.card_le_card hsub
    obtain ⟨i, hiU, hiG⟩ := hU iMin.1 iMax.1 jMin.1 jMax.1 hge
    rw [gridRect, Finset.mem_filter] at hiG
    rcases hiG.2 with ⟨hx1, hx2, hy1, hy2⟩
    refine ⟨(eX i).1, Finset.mem_image_of_mem _ hiU, ?_⟩
    have hiMin_Icc : (eX iMin).1 ∈ Set.Icc a b := (Finset.mem_filter.mp hiMin).2
    have hiMax_Icc : (eX iMax).1 ∈ Set.Icc a b := (Finset.mem_filter.mp hiMax).2
    rcases Finset.mem_image.mp hjMin with ⟨uMin, huMin, huMin_eq⟩
    rcases Finset.mem_image.mp hjMax with ⟨uMax, huMax, huMax_eq⟩
    have hjMin_Icc : (eY jMin).1 ∈ Set.Icc a b := by
      rw [← huMin_eq, hπ_y]; exact (Finset.mem_filter.mp huMin).2
    have hjMax_Icc : (eY jMax).1 ∈ Set.Icc a b := by
      rw [← huMax_eq, hπ_y]; exact (Finset.mem_filter.mp huMax).2
    have hax : a.1 ≤ (eX i).1.1 := le_trans hiMin_Icc.1.1 (heX_mono iMin i hx1)
    have hbx : (eX i).1.1 ≤ b.1 := le_trans (heX_mono i iMax hx2) hiMax_Icc.2.1
    have hay : a.2 ≤ (eX i).1.2 := by
      rw [← hπ_y i]
      exact le_trans hjMin_Icc.1.2 (heY_mono jMin (π i) hy1)
    have hby : (eX i).1.2 ≤ b.2 := by
      rw [← hπ_y i]
      exact le_trans (heY_mono (π i) jMax hy2) hjMax_Icc.2.2
    exact ⟨⟨hax, hay⟩, ⟨hbx, hby⟩⟩
  · -- Empty rectangle: only possible when k = 0
    have hIempty : Irect = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    have hk0 : k = 0 := by
      have hcard' : k ≤ #Srect := hcard
      have : #Srect = 0 := by rw [← hcard_eq, hIempty, Finset.card_empty]
      omega
    -- If k = 0, then A' cannot hit an empty rectangle anyway? Wait: HitsRichRectangles 0 is false,
    -- but our theorem has k = ⌈C * log (log #A)⌉₊ ≥ 1, so we never hit k = 0 when A is nonempty!
    -- Wait: if Srect = ∅ and k = 0, then gridRect 1 0 1 0 is also empty and has card ≥ 0,
    -- so hU 1 0 1 0 gives a contradiction!
    have hge0 : k ≤ #(gridRect π 1 0 1 0) := by omega
    obtain ⟨i, _, hiG⟩ := hU 1 0 1 0 hge0
    rw [gridRect, Finset.mem_filter] at hiG
    omega

/-! ### Section 2: Dyadic Bit-Split Decomposition and 3-Sided Gap Sets -/

private def prefixSet {n : ℕ} (d : ℕ) (p : Fin n) : Finset (Fin n) :=
  if (p.1 / 2 ^ d) % 2 = 0 then
    Finset.univ.filter fun q => q.1 / 2 ^ d = p.1 / 2 ^ d ∧ p.1 ≤ q.1
  else
    Finset.univ.filter fun q => q.1 / 2 ^ d = p.1 / 2 ^ d ∧ q.1 ≤ p.1

private lemma mem_prefixSet_self {n : ℕ} (d : ℕ) (p : Fin n) : p ∈ prefixSet d p := by
  unfold prefixSet
  split_ifs <;> simp

private def gapSet {n : ℕ} (π : Equiv.Perm (Fin n)) (P S : Finset (Fin n)) (p : Fin n) :
    Finset (Fin n) :=
  P.filter fun q =>
    ∀ s ∈ S, s ∈ P → ¬ (min (π p) (π q) ≤ π s ∧ π s ≤ max (π p) (π q))

private lemma exists_dyadic_split_aux {D x₁ x₂ : ℕ} (h12 : x₁ < x₂)
    (heqD : x₁ / 2 ^ D = x₂ / 2 ^ D) :
    ∃ d < D, x₁ / 2 ^ (d + 1) = x₂ / 2 ^ (d + 1) ∧
      x₁ / 2 ^ d = 2 * (x₁ / 2 ^ (d + 1)) ∧
      x₂ / 2 ^ d = 2 * (x₁ / 2 ^ (d + 1)) + 1 := by
  induction D with
  | zero => simp at heqD; omega
  | succ D ih =>
    by_cases hEq : x₁ / 2 ^ D = x₂ / 2 ^ D
    · obtain ⟨d, hdD, h1, h2, h3⟩ := ih hEq
      exact ⟨d, Nat.lt_succ_of_lt hdD, h1, h2, h3⟩
    · refine ⟨D, Nat.lt_succ_self D, heqD, ?_, ?_⟩
      · have hle : x₁ / 2 ^ D ≤ x₂ / 2 ^ D := Nat.div_le_div_right (le_of_lt h12)
        have hlt : x₁ / 2 ^ D < x₂ / 2 ^ D := lt_of_le_of_ne hle hEq
        have hd1 : (x₁ / 2 ^ D) / 2 = x₁ / 2 ^ (D + 1) := by
          rw [Nat.div_div_eq_div_mul, pow_succ]
        have hd2 : (x₂ / 2 ^ D) / 2 = x₂ / 2 ^ (D + 1) := by
          rw [Nat.div_div_eq_div_mul, pow_succ]
        omega
      · have hle : x₁ / 2 ^ D ≤ x₂ / 2 ^ D := Nat.div_le_div_right (le_of_lt h12)
        have hlt : x₁ / 2 ^ D < x₂ / 2 ^ D := lt_of_le_of_ne hle hEq
        have hd1 : (x₁ / 2 ^ D) / 2 = x₁ / 2 ^ (D + 1) := by
          rw [Nat.div_div_eq_div_mul, pow_succ]
        have hd2 : (x₂ / 2 ^ D) / 2 = x₂ / 2 ^ (D + 1) := by
          rw [Nat.div_div_eq_div_mul, pow_succ]
        omega

private lemma exists_dyadic_split {D x₁ x₂ : ℕ} (h12 : x₁ < x₂) (h2D : x₂ < 2 ^ D) :
    ∃ d < D, x₁ / 2 ^ (d + 1) = x₂ / 2 ^ (d + 1) ∧
      x₁ / 2 ^ d = 2 * (x₁ / 2 ^ (d + 1)) ∧
      x₂ / 2 ^ d = 2 * (x₁ / 2 ^ (d + 1)) + 1 :=
  exists_dyadic_split_aux h12 (by
    rw [Nat.div_eq_of_lt (lt_trans h12 h2D), Nat.div_eq_of_lt h2D])

/-! ### Section 3: Exact Finite Probability Bound on `Fin n → Fin 4` -/

private def firstR {n : ℕ} (T : Finset (Fin n)) (r : ℕ) : Finset (Fin n) :=
  (Finset.univ.filter fun j : Fin #T => j.1 < r).image fun j => (T.orderIsoOfFin rfl j).1

private def lastS {n : ℕ} (T : Finset (Fin n)) (s : ℕ) : Finset (Fin n) :=
  (Finset.univ.filter fun j : Fin #T => #T - s ≤ j.1).image fun j => (T.orderIsoOfFin rfl j).1

private lemma firstR_subset {n : ℕ} (T : Finset (Fin n)) (r : ℕ) : firstR T r ⊆ T := by
  intro x hx
  rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
  exact (T.orderIsoOfFin rfl j).2

private lemma lastS_subset {n : ℕ} (T : Finset (Fin n)) (s : ℕ) : lastS T s ⊆ T := by
  intro x hx
  rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
  exact (T.orderIsoOfFin rfl j).2

private lemma card_firstR {n : ℕ} (T : Finset (Fin n)) {r : ℕ} (hr : r ≤ #T) :
    #(firstR T r) = r := by
  unfold firstR
  rw [Finset.card_image_of_injective]
  · have hbij : #(Finset.univ.filter fun j : Fin #T => j.1 < r) = #(Finset.range r) := by
      refine Finset.card_bij (fun j _ => j.1) ?_ ?_ ?_
      · intro j hj
        exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
      · intro j₁ _ j₂ _ hEq; exact Fin.ext hEq
      · intro m hm
        have hm' : m < r := Finset.mem_range.mp hm
        exact ⟨⟨m, lt_of_lt_of_le hm' hr⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm'⟩, rfl⟩
    rw [hbij, Finset.card_range]
  · intro j₁ j₂ hEq
    exact (T.orderIsoOfFin rfl).injective (Subtype.ext hEq)

private lemma card_lastS {n : ℕ} (T : Finset (Fin n)) {s : ℕ} (hs : s ≤ #T) :
    #(lastS T s) = s := by
  unfold lastS
  rw [Finset.card_image_of_injective]
  · have hbij : #(Finset.univ.filter fun j : Fin #T => #T - s ≤ j.1) = #(Finset.range s) := by
      refine Finset.card_bij (fun j _ => j.1 - (#T - s)) ?_ ?_ ?_
      · intro j hj
        have hj' := (Finset.mem_filter.mp hj).2
        have hlt := j.2
        exact Finset.mem_range.mpr (by omega)
      · intro j₁ hj₁ j₂ hj₂ hEq
        have h1 := (Finset.mem_filter.mp hj₁).2
        have h2 := (Finset.mem_filter.mp hj₂).2
        exact Fin.ext (by omega)
      · intro m hm
        have hm' : m < s := Finset.mem_range.mp hm
        refine ⟨⟨#T - s + m, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, ?_⟩
        dsimp; omega
    rw [hbij, Finset.card_range]
  · intro j₁ j₂ hEq
    exact (T.orderIsoOfFin rfl).injective (Subtype.ext hEq)

private lemma firstR_subset_of_downward {n : ℕ} {T U : Finset (Fin n)} (hUT : U ⊆ T)
    (hdown : ∀ u ∈ U, ∀ v ∈ T, v ≤ u → v ∈ U) {r : ℕ} (hr : r ≤ #U) :
    firstR T r ⊆ U := by
  intro v hv
  rcases Finset.mem_image.mp hv with ⟨j, hj, rfl⟩
  have hjr : j.1 < r := (Finset.mem_filter.mp hj).2
  by_contra hnot
  let iso := T.orderIsoOfFin rfl
  have hlt_all : ∀ (u : Fin n) (hu : u ∈ U), (iso.symm ⟨u, hUT hu⟩).1 < j.1 := by
    intro u hu
    have hne_le : ¬ (iso j).1 ≤ u := fun hle => hnot (hdown u hu (iso j).1 (iso j).2 hle)
    have hlt : u < (iso j).1 := lt_of_not_ge hne_le
    have hlt_sub : (⟨u, hUT hu⟩ : T) < iso j := hlt
    have hlt_fin : iso.symm ⟨u, hUT hu⟩ < j := by
      have := iso.symm.strictMono hlt_sub
      simpa using this
    exact hlt_fin
  have hcard : #U ≤ #(Finset.range j.1) := by
    refine Finset.card_le_card_of_injOn (fun u => if hu : u ∈ U then (iso.symm ⟨u, hUT hu⟩).1 else 0) ?_ ?_
    · intro u hu
      simp only [Finset.mem_coe] at hu
      simp only [hu, ↓reduceDIte, Finset.mem_coe, Finset.mem_range]
      exact hlt_all u hu
    · intro u₁ hu₁ u₂ hu₂ hEq
      simp only [Finset.mem_coe] at hu₁ hu₂
      simp only [hu₁, hu₂, ↓reduceDIte] at hEq
      have hfin : iso.symm ⟨u₁, hUT hu₁⟩ = iso.symm ⟨u₂, hUT hu₂⟩ := Fin.ext hEq
      have hsub : (⟨u₁, hUT hu₁⟩ : T) = ⟨u₂, hUT hu₂⟩ := iso.symm.injective hfin
      exact congrArg Subtype.val hsub
  rw [Finset.card_range] at hcard
  omega

private lemma lastS_subset_of_upward {n : ℕ} {T V : Finset (Fin n)} (hVT : V ⊆ T)
    (hup : ∀ u ∈ V, ∀ v ∈ T, u ≤ v → v ∈ V) {s : ℕ} (hs : s ≤ #V) :
    lastS T s ⊆ V := by
  intro v hv
  rcases Finset.mem_image.mp hv with ⟨j, hj, rfl⟩
  have hjs : #T - s ≤ j.1 := (Finset.mem_filter.mp hj).2
  by_contra hnot
  let iso := T.orderIsoOfFin rfl
  have hgt_all : ∀ (u : Fin n) (hu : u ∈ V), j.1 < (iso.symm ⟨u, hVT hu⟩).1 := by
    intro u hu
    have hne_le : ¬ u ≤ (iso j).1 := fun hle => hnot (hup u hu (iso j).1 (iso j).2 hle)
    have hlt : (iso j).1 < u := lt_of_not_ge hne_le
    have hlt_sub : iso j < (⟨u, hVT hu⟩ : T) := hlt
    have hlt_fin : j < iso.symm ⟨u, hVT hu⟩ := by
      have := iso.symm.strictMono hlt_sub
      simpa using this
    exact hlt_fin
  have hcard : #V ≤ #(Finset.Ioo j.1 #T) := by
    refine Finset.card_le_card_of_injOn (fun u => if hu : u ∈ V then (iso.symm ⟨u, hVT hu⟩).1 else 0) ?_ ?_
    · intro u hu
      simp only [Finset.mem_coe] at hu
      simp only [hu, ↓reduceDIte, Finset.mem_coe, Finset.mem_Ioo]
      exact ⟨hgt_all u hu, (iso.symm ⟨u, hVT hu⟩).2⟩
    · intro u₁ hu₁ u₂ hu₂ hEq
      simp only [Finset.mem_coe] at hu₁ hu₂
      simp only [hu₁, hu₂, ↓reduceDIte] at hEq
      have hfin : iso.symm ⟨u₁, hVT hu₁⟩ = iso.symm ⟨u₂, hVT hu₂⟩ := Fin.ext hEq
      have hsub : (⟨u₁, hVT hu₁⟩ : T) = ⟨u₂, hVT hu₂⟩ := iso.symm.injective hfin
      exact congrArg Subtype.val hsub
  rw [Nat.card_Ioo] at hcard
  have hVle : #V ≤ #T := Finset.card_le_card hVT
  omega

private lemma card_avoid_subset {n : ℕ} (T : Finset (Fin n)) :
    #(Finset.univ.filter fun ω : Fin n → Fin 4 => ∀ i ∈ T, ω i ≠ 0) =
      3 ^ #T * 4 ^ (n - #T) := by
  classical
  let allowed : Fin n → Finset (Fin 4) := fun i =>
    if i ∈ T then Finset.univ.erase (0 : Fin 4) else Finset.univ
  have heq : (Finset.univ.filter fun ω : Fin n → Fin 4 => ∀ i ∈ T, ω i ≠ 0) =
      Fintype.piFinset allowed := by
    ext ω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, allowed]
    constructor
    · intro h i
      split_ifs with hi
      · exact Finset.mem_erase.mpr ⟨h i hi, Finset.mem_univ _⟩
      · exact Finset.mem_univ _
    · intro h i hi
      have := h i
      simp only [hi, ↓reduceIte, Finset.mem_erase, Finset.mem_univ, and_true] at this
      exact this
  rw [heq, Fintype.card_piFinset]
  have hcard_fn : ∀ i : Fin n, #(allowed i) = if i ∈ T then 3 else 4 := by
    intro i
    simp only [allowed]
    split_ifs <;> decide
  simp_rw [hcard_fn]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
  have h1 : #(Finset.univ.filter fun x : Fin n => x ∈ T) = #T := by
    congr 1; ext x; simp
  have h2 : #(Finset.univ.filter fun x : Fin n => x ∉ T) = n - #T := by
    have hEq : (Finset.univ.filter fun x : Fin n => x ∉ T) = Finset.univ \ T := by
      ext x; simp
    rw [hEq, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
  rw [h1, h2]

private lemma card_gap_ge_le {n : ℕ} (π : Equiv.Perm (Fin n)) (P : Finset (Fin n))
    (p : Fin n) (hpP : p ∈ P) {k₁ : ℕ} (hk₁ : 1 ≤ k₁) :
    #(Finset.univ.filter fun ω : Fin n → Fin 4 =>
      k₁ ≤ #(gapSet π P (Finset.univ.filter fun i => ω i = 0) p)) ≤
      k₁ * (3 ^ k₁ * 4 ^ (n - k₁)) := by
  classical
  let aboveY : Finset (Fin n) := (P.filter fun q => π p < π q).image π
  let belowY : Finset (Fin n) := (P.filter fun q => π q < π p).image π
  let Tset : ℕ → Finset (Fin n) := fun r =>
    {p} ∪ (firstR aboveY r).image π.symm ∪ (lastS belowY (k₁ - 1 - r)).image π.symm
  -- Whenever gapSet has size ≥ k₁, there is r < k₁ with #Tset r = k₁ and ω avoids Tset r
  have hsub : (Finset.univ.filter fun ω : Fin n → Fin 4 =>
      k₁ ≤ #(gapSet π P (Finset.univ.filter fun i => ω i = 0) p)) ⊆
      (Finset.range k₁).biUnion fun r =>
        if r ≤ #aboveY ∧ k₁ - 1 - r ≤ #belowY then
          Finset.univ.filter fun ω : Fin n → Fin 4 => ∀ i ∈ Tset r, ω i ≠ 0
        else ∅ := by
    intro ω hω
    rw [Finset.mem_filter] at hω
    let S : Finset (Fin n) := Finset.univ.filter fun i => ω i = 0
    let G : Finset (Fin n) := gapSet π P S p
    have hGk : k₁ ≤ #G := hω.2
    have hGne : G.Nonempty := Finset.card_pos.mp (lt_of_lt_of_le (by omega) hGk)
    have hp_not_S : p ∉ S := by
      rcases hGne with ⟨q, hq⟩
      intro hpS
      have hq' := (Finset.mem_filter.mp hq).2
      exact hq' p hpS hpP ⟨min_le_left _ _, le_max_left _ _⟩
    have hG_not_S : ∀ q ∈ G, q ∉ S := by
      intro q hq hqS
      have hq' := Finset.mem_filter.mp hq
      exact hq'.2 q hqS hq'.1 ⟨min_le_right _ _, le_max_right _ _⟩
    let Ga : Finset (Fin n) := (G.filter fun q => π p < π q).image π
    let Gb : Finset (Fin n) := (G.filter fun q => π q < π p).image π
    have hGa_sub : Ga ⊆ aboveY := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨q, hq, rfl⟩
      rw [Finset.mem_filter] at hq
      exact Finset.mem_image_of_mem π (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hq.1).1, hq.2⟩)
    have hGb_sub : Gb ⊆ belowY := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨q, hq, rfl⟩
      rw [Finset.mem_filter] at hq
      exact Finset.mem_image_of_mem π (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hq.1).1, hq.2⟩)
    have hG_part : #G ≤ 1 + #Ga + #Gb := by
      have hsub3 : G ⊆ {p} ∪ (G.filter fun q => π p < π q) ∪ (G.filter fun q => π q < π p) := by
        intro q hq
        rcases lt_trichotomy (π p) (π q) with hlt | heq | hgt
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hq, hlt⟩))
        · have : q = p := π.injective heq.symm
          subst this
          exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_singleton_self _))
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hq, hgt⟩)
      have h1 := Finset.card_le_card hsub3
      have h2 := Finset.card_union_le ({p} ∪ (G.filter fun q => π p < π q)) (G.filter fun q => π q < π p)
      have h3 := Finset.card_union_le {p} (G.filter fun q => π p < π q)
      rw [Finset.card_singleton] at h3
      have hGa_eq : #Ga = #(G.filter fun q => π p < π q) := Finset.card_image_of_injective _ π.injective
      have hGb_eq : #Gb = #(G.filter fun q => π q < π p) := Finset.card_image_of_injective _ π.injective
      omega
    let r : ℕ := min #Ga (k₁ - 1)
    have hr_lt : r < k₁ := by omega
    have hr_le_Ga : r ≤ #Ga := min_le_left _ _
    have hs_le_Gb : k₁ - 1 - r ≤ #Gb := by omega
    have hr_le_ab : r ≤ #aboveY := le_trans hr_le_Ga (Finset.card_le_card hGa_sub)
    have hs_le_be : k₁ - 1 - r ≤ #belowY := le_trans hs_le_Gb (Finset.card_le_card hGb_sub)
    have hGa_down : ∀ u ∈ Ga, ∀ v ∈ aboveY, v ≤ u → v ∈ Ga := by
      intro u hu v hv hvu
      rcases Finset.mem_image.mp hu with ⟨qu, hqu, rfl⟩
      rcases Finset.mem_image.mp hv with ⟨qv, hqv, rfl⟩
      rw [Finset.mem_filter] at hqu hqv
      refine Finset.mem_image_of_mem π (Finset.mem_filter.mpr ⟨?_, hqv.2⟩)
      simp only [G, gapSet, Finset.mem_filter]
      refine ⟨hqv.1, fun s hsS hsP hbtw => ?_⟩
      have hqu_gap := (Finset.mem_filter.mp hqu.1).2
      apply hqu_gap s hsS hsP
      have h1 : min (π p) (π qu) = π p := min_eq_left (le_of_lt hqu.2)
      have h2 : max (π p) (π qu) = π qu := max_eq_right (le_of_lt hqu.2)
      have h3 : min (π p) (π qv) = π p := min_eq_left (le_of_lt hqv.2)
      have h4 : max (π p) (π qv) = π qv := max_eq_right (le_of_lt hqv.2)
      rw [h3, h4] at hbtw
      rw [h1, h2]
      exact ⟨hbtw.1, le_trans hbtw.2 hvu⟩
    have hGb_up : ∀ u ∈ Gb, ∀ v ∈ belowY, u ≤ v → v ∈ Gb := by
      intro u hu v hv huv
      rcases Finset.mem_image.mp hu with ⟨qu, hqu, rfl⟩
      rcases Finset.mem_image.mp hv with ⟨qv, hqv, rfl⟩
      rw [Finset.mem_filter] at hqu hqv
      refine Finset.mem_image_of_mem π (Finset.mem_filter.mpr ⟨?_, hqv.2⟩)
      simp only [G, gapSet, Finset.mem_filter]
      refine ⟨hqv.1, fun s hsS hsP hbtw => ?_⟩
      have hqu_gap := (Finset.mem_filter.mp hqu.1).2
      apply hqu_gap s hsS hsP
      have h1 : min (π p) (π qu) = π qu := min_eq_right (le_of_lt hqu.2)
      have h2 : max (π p) (π qu) = π p := max_eq_left (le_of_lt hqu.2)
      have h3 : min (π p) (π qv) = π qv := min_eq_right (le_of_lt hqv.2)
      have h4 : max (π p) (π qv) = π p := max_eq_left (le_of_lt hqv.2)
      rw [h3, h4] at hbtw
      rw [h1, h2]
      exact ⟨le_trans huv hbtw.1, hbtw.2⟩
    have hfr_sub : firstR aboveY r ⊆ Ga := firstR_subset_of_downward hGa_sub hGa_down hr_le_Ga
    have hls_sub : lastS belowY (k₁ - 1 - r) ⊆ Gb := lastS_subset_of_upward hGb_sub hGb_up hs_le_Gb
    rw [Finset.mem_biUnion]
    refine ⟨r, Finset.mem_range.mpr hr_lt, ?_⟩
    simp only [hr_le_ab, hs_le_be, and_self, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and]
    intro i hi
    have hi_not_S : i ∉ S := by
      simp only [Tset, Finset.mem_union, Finset.mem_singleton, Finset.mem_image] at hi
      rcases hi with (rfl | ⟨y, hy, rfl⟩) | ⟨y, hy, rfl⟩
      · exact hp_not_S
      · have hyGa : y ∈ Ga := hfr_sub hy
        rcases Finset.mem_image.mp hyGa with ⟨q, hq, rfl⟩
        simpa using hG_not_S q (Finset.mem_filter.mp hq).1
      · have hyGb : y ∈ Gb := hls_sub hy
        rcases Finset.mem_image.mp hyGb with ⟨q, hq, rfl⟩
        simpa using hG_not_S q (Finset.mem_filter.mp hq).1
    simpa [S] using hi_not_S
  calc #(Finset.univ.filter fun ω : Fin n → Fin 4 =>
        k₁ ≤ #(gapSet π P (Finset.univ.filter fun i => ω i = 0) p))
      ≤ #((Finset.range k₁).biUnion fun r =>
          if r ≤ #aboveY ∧ k₁ - 1 - r ≤ #belowY then
            Finset.univ.filter fun ω : Fin n → Fin 4 => ∀ i ∈ Tset r, ω i ≠ 0
          else ∅) := Finset.card_le_card hsub
    _ ≤ ∑ r ∈ Finset.range k₁,
          #(if r ≤ #aboveY ∧ k₁ - 1 - r ≤ #belowY then
            Finset.univ.filter fun ω : Fin n → Fin 4 => ∀ i ∈ Tset r, ω i ≠ 0
          else ∅) := Finset.card_biUnion_le
    _ ≤ ∑ _r ∈ Finset.range k₁, (3 ^ k₁ * 4 ^ (n - k₁)) := by
        refine Finset.sum_le_sum fun r hr => ?_
        have hr_lt : r < k₁ := Finset.mem_range.mp hr
        split_ifs with hcond
        · rw [card_avoid_subset]
          have hTcard : #(Tset r) = k₁ := by
            let A1 : Finset (Fin n) := (firstR aboveY r).image π.symm
            let A2 : Finset (Fin n) := (lastS belowY (k₁ - 1 - r)).image π.symm
            have hA1 : #A1 = r := by
              rw [Finset.card_image_of_injective _ π.symm.injective, card_firstR aboveY hcond.1]
            have hA2 : #A2 = k₁ - 1 - r := by
              rw [Finset.card_image_of_injective _ π.symm.injective, card_lastS belowY hcond.2]
            have hdisj1 : Disjoint ({p} : Finset (Fin n)) A1 := by
              rw [Finset.disjoint_singleton_left]
              intro hp1
              rcases Finset.mem_image.mp hp1 with ⟨y, hy, hyEq⟩
              have hyab : y ∈ aboveY := firstR_subset aboveY r hy
              rcases Finset.mem_image.mp hyab with ⟨q, hq, rfl⟩
              have hqp : q = p := by simpa using hyEq
              subst hqp
              exact lt_irrefl _ (Finset.mem_filter.mp hq).2
            have hdisj2 : Disjoint ({p} ∪ A1) A2 := by
              rw [Finset.disjoint_left]
              intro x hx1 hx2
              rcases Finset.mem_image.mp hx2 with ⟨y2, hy2, rfl⟩
              have hy2b : y2 ∈ belowY := lastS_subset belowY _ hy2
              rcases Finset.mem_image.mp hy2b with ⟨q2, hq2, rfl⟩
              have hq2lt : π q2 < π p := (Finset.mem_filter.mp hq2).2
              simp only [Equiv.symm_apply_apply, Finset.mem_union, Finset.mem_singleton] at hx1
              rcases hx1 with rfl | hxA1
              · exact lt_irrefl _ hq2lt
              · rcases Finset.mem_image.mp hxA1 with ⟨y1, hy1, hy1Eq⟩
                have hy1a : y1 ∈ aboveY := firstR_subset aboveY r hy1
                rcases Finset.mem_image.mp hy1a with ⟨q1, hq1, rfl⟩
                have hq1gt : π p < π q1 := (Finset.mem_filter.mp hq1).2
                have : q1 = q2 := by simpa using hy1Eq
                subst this
                exact lt_asymm hq1gt hq2lt
            show #(({p} ∪ A1) ∪ A2) = k₁
            rw [Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1,
              Finset.card_singleton, hA1, hA2]
            omega
          rw [hTcard]
        · simp
    _ = k₁ * (3 ^ k₁ * 4 ^ (n - k₁)) := by
        rw [Finset.sum_const, Finset.card_range, smul_eq_mul]

/-! ### Section 4: Coverage, Averaging on `Fin n → Fin 4`, and Main Theorem -/

private lemma hitsRichGridRects_union_repair {n D k₁ : ℕ} (π : Equiv.Perm (Fin n))
    (hnD : n ≤ 2 ^ D) (hk₁ : 1 ≤ k₁) (S : Finset (Fin n)) :
    let Srep : Finset (Fin n) :=
      Finset.univ.filter fun p => ∃ d < D, k₁ ≤ #(gapSet π (prefixSet d p) S p)
    HitsRichGridRects (2 * k₁) π (S ∪ Srep) := by
  classical
  intro Srep x₁ x₂ y₁ y₂ hcard
  let R : Finset (Fin n) := gridRect π x₁ x₂ y₁ y₂
  have hcardR : 2 * k₁ ≤ #R := hcard
  by_cases hhit : ∃ i ∈ S, i ∈ R
  · rcases hhit with ⟨i, hiS, hiR⟩
    exact ⟨i, Finset.mem_union_left _ hiS, hiR⟩
  push Not at hhit
  have hRne : R.Nonempty := Finset.card_pos.mp (by omega)
  let iMin : Fin n := R.min' hRne
  let iMax : Fin n := R.max' hRne
  have hiMin : iMin ∈ R := Finset.min'_mem R hRne
  have hiMax : iMax ∈ R := Finset.max'_mem R hRne
  have hiMin_lt_iMax : iMin.1 < iMax.1 := by
    by_contra hge
    have hEq : iMin = iMax := Fin.ext (le_antisymm (Finset.min'_le R iMax hiMax) (by omega))
    have hsub : R ⊆ {iMin} := by
      intro u hu
      rw [Finset.mem_singleton]
      have h1 : iMin ≤ u := Finset.min'_le R u hu
      have h2 : u ≤ iMax := Finset.le_max' R u hu
      rw [← hEq] at h2
      exact le_antisymm h2 h1
    have hle1 : #R ≤ 1 := (Finset.card_le_card hsub).trans (by simp)
    omega
  obtain ⟨d, hdD, hdivEq, hleft, hright⟩ :=
    exists_dyadic_split hiMin_lt_iMax (lt_of_lt_of_le iMax.2 hnD)
  set q : ℕ := iMin.1 / 2 ^ (d + 1)
  let RL : Finset (Fin n) := R.filter fun i => i.1 / 2 ^ d = 2 * q
  let RR : Finset (Fin n) := R.filter fun i => i.1 / 2 ^ d = 2 * q + 1
  have hRpart : R ⊆ RL ∪ RR := by
    intro i hi
    have h1 : iMin.1 ≤ i.1 := Finset.min'_le R i hi
    have h2 : i.1 ≤ iMax.1 := Finset.le_max' R i hi
    have hdiv_ge : 2 * q ≤ i.1 / 2 ^ d := by rw [← hleft]; exact Nat.div_le_div_right h1
    have hdiv_le : i.1 / 2 ^ d ≤ 2 * q + 1 := by rw [← hright]; exact Nat.div_le_div_right h2
    rw [Finset.mem_union]
    by_cases hcase : i.1 / 2 ^ d = 2 * q
    · exact Or.inl (Finset.mem_filter.mpr ⟨hi, hcase⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨hi, by omega⟩)
  have hsum : 2 * k₁ ≤ #RL + #RR := by
    calc 2 * k₁ ≤ #R := hcard
      _ ≤ #(RL ∪ RR) := Finset.card_le_card hRpart
      _ ≤ #RL + #RR := Finset.card_union_le RL RR
  by_cases hRL : k₁ ≤ #RL
  · have hRLne : RL.Nonempty := Finset.card_pos.mp (by omega)
    let p : Fin n := RL.min' hRLne
    have hpRL : p ∈ RL := Finset.min'_mem RL hRLne
    have hpR : p ∈ R := (Finset.mem_filter.mp hpRL).1
    have hpdiv : p.1 / 2 ^ d = 2 * q := (Finset.mem_filter.mp hpRL).2
    have hRL_sub_gap : RL ⊆ gapSet π (prefixSet d p) S p := by
      intro u hu
      have huR : u ∈ R := (Finset.mem_filter.mp hu).1
      have hudiv : u.1 / 2 ^ d = 2 * q := (Finset.mem_filter.mp hu).2
      have hpu : p.1 ≤ u.1 := Finset.min'_le RL u hu
      have huP : u ∈ prefixSet d p := by
        unfold prefixSet
        have heven : (p.1 / 2 ^ d) % 2 = 0 := by rw [hpdiv]; omega
        simp only [heven, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨by rw [hudiv, hpdiv], hpu⟩
      rw [gapSet, Finset.mem_filter]
      refine ⟨huP, fun s hsS hsP hbtw => ?_⟩
      -- Show s ∈ R, contradicting hhit s hsS!
      have hsP' : s.1 / 2 ^ d = 2 * q ∧ p.1 ≤ s.1 := by
        unfold prefixSet at hsP
        have heven : (p.1 / 2 ^ d) % 2 = 0 := by rw [hpdiv]; omega
        simp only [heven, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and] at hsP
        exact ⟨by rw [hsP.1, hpdiv], hsP.2⟩
      have hs_x1 : x₁ ≤ s.1 := le_trans (Finset.mem_filter.mp hpR).2.1 hsP'.2
      have hs_x2 : s.1 ≤ x₂ := by
        have hlt_mid : s.1 < (2 * q + 1) * 2 ^ d := by
          have := Nat.lt_div_mul_add (Nat.two_pow_pos d) (a := s.1)
          rw [hsP'.1] at this
          nlinarith
        have hiMax_ge : (2 * q + 1) * 2 ^ d ≤ iMax.1 := by
          have := Nat.div_mul_le_self iMax.1 (2 ^ d)
          rw [hright] at this
          exact this
        have hiMax_x2 : iMax.1 ≤ x₂ := (Finset.mem_filter.mp hiMax).2.2.1
        omega
      have hp_y := (Finset.mem_filter.mp hpR).2.2.2
      have hu_y := (Finset.mem_filter.mp huR).2.2.2
      have hs_y1 : y₁ ≤ (π s).1 := by
        have h1 : min (π p) (π u) ≤ π s := hbtw.1
        have h2 : y₁ ≤ (min (π p) (π u)).1 := by
          rcases le_total (π p) (π u) with hle | hle
          · rw [min_eq_left hle]; exact hp_y.1
          · rw [min_eq_right hle]; exact hu_y.1
        exact le_trans h2 h1
      have hs_y2 : (π s).1 ≤ y₂ := by
        have h1 : π s ≤ max (π p) (π u) := hbtw.2
        have h2 : (max (π p) (π u)).1 ≤ y₂ := by
          rcases le_total (π p) (π u) with hle | hle
          · rw [max_eq_right hle]; exact hu_y.2
          · rw [max_eq_left hle]; exact hp_y.2
        exact le_trans h1 h2
      exact hhit s hsS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs_x1, hs_x2, hs_y1, hs_y2⟩)
    have hpSrep : p ∈ Srep := by
      simp only [Srep, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨d, hdD, le_trans hRL (Finset.card_le_card hRL_sub_gap)⟩
    exact ⟨p, Finset.mem_union_right _ hpSrep, hpR⟩
  · have hRR : k₁ ≤ #RR := by omega
    have hRRne : RR.Nonempty := Finset.card_pos.mp (by omega)
    let p : Fin n := RR.max' hRRne
    have hpRR : p ∈ RR := Finset.max'_mem RR hRRne
    have hpR : p ∈ R := (Finset.mem_filter.mp hpRR).1
    have hpdiv : p.1 / 2 ^ d = 2 * q + 1 := (Finset.mem_filter.mp hpRR).2
    have hRR_sub_gap : RR ⊆ gapSet π (prefixSet d p) S p := by
      intro u hu
      have huR : u ∈ R := (Finset.mem_filter.mp hu).1
      have hudiv : u.1 / 2 ^ d = 2 * q + 1 := (Finset.mem_filter.mp hu).2
      have hup : u.1 ≤ p.1 := Finset.le_max' RR u hu
      have huP : u ∈ prefixSet d p := by
        unfold prefixSet
        have hodd : ¬ (p.1 / 2 ^ d) % 2 = 0 := by rw [hpdiv]; omega
        simp only [hodd, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨by rw [hudiv, hpdiv], hup⟩
      rw [gapSet, Finset.mem_filter]
      refine ⟨huP, fun s hsS hsP hbtw => ?_⟩
      have hsP' : s.1 / 2 ^ d = 2 * q + 1 ∧ s.1 ≤ p.1 := by
        unfold prefixSet at hsP
        have hodd : ¬ (p.1 / 2 ^ d) % 2 = 0 := by rw [hpdiv]; omega
        simp only [hodd, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and] at hsP
        exact ⟨by rw [hsP.1, hpdiv], hsP.2⟩
      have hs_x2 : s.1 ≤ x₂ := le_trans hsP'.2 (Finset.mem_filter.mp hpR).2.2.1
      have hs_x1 : x₁ ≤ s.1 := by
        have hge_mid : (2 * q + 1) * 2 ^ d ≤ s.1 := by
          have := Nat.div_mul_le_self s.1 (2 ^ d)
          rw [hsP'.1] at this
          exact this
        have hiMin_lt : iMin.1 < (2 * q + 1) * 2 ^ d := by
          have := Nat.lt_div_mul_add (Nat.two_pow_pos d) (a := iMin.1)
          rw [hleft] at this
          nlinarith
        have hiMin_x1 : x₁ ≤ iMin.1 := (Finset.mem_filter.mp hiMin).2.1
        omega
      have hp_y := (Finset.mem_filter.mp hpR).2.2.2
      have hu_y := (Finset.mem_filter.mp huR).2.2.2
      have hs_y1 : y₁ ≤ (π s).1 := by
        have h1 : min (π p) (π u) ≤ π s := hbtw.1
        have h2 : y₁ ≤ (min (π p) (π u)).1 := by
          rcases le_total (π p) (π u) with hle | hle
          · rw [min_eq_left hle]; exact hp_y.1
          · rw [min_eq_right hle]; exact hu_y.1
        exact le_trans h2 h1
      have hs_y2 : (π s).1 ≤ y₂ := by
        have h1 : π s ≤ max (π p) (π u) := hbtw.2
        have h2 : (max (π p) (π u)).1 ≤ y₂ := by
          rcases le_total (π p) (π u) with hle | hle
          · rw [max_eq_right hle]; exact hu_y.2
          · rw [max_eq_left hle]; exact hp_y.2
        exact le_trans h1 h2
      exact hhit s hsS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs_x1, hs_x2, hs_y1, hs_y2⟩)
    have hpSrep : p ∈ Srep := by
      simp only [Srep, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨d, hdD, le_trans hRR (Finset.card_le_card hRR_sub_gap)⟩
    exact ⟨p, Finset.mem_union_right _ hpSrep, hpR⟩

private lemma exists_grid_net_of_prob_bound {n D k₁ : ℕ} (π : Equiv.Perm (Fin n))
    (hnD : n ≤ 2 ^ D) (hk₁ : 1 ≤ k₁) (hk₁n : k₁ ≤ n)
    (hprob : (D : ℝ) * (k₁ : ℝ) * (3 / 4 : ℝ) ^ k₁ ≤ 1 / 4) :
    ∃ U : Finset (Fin n), #U ≤ n / 2 ∧ HitsRichGridRects (2 * k₁) π U := by
  classical
  let Sfn : (Fin n → Fin 4) → Finset (Fin n) := fun ω => Finset.univ.filter fun i => ω i = 0
  let Srep : (Fin n → Fin 4) → Finset (Fin n) := fun ω =>
    Finset.univ.filter fun p => ∃ d < D, k₁ ≤ #(gapSet π (prefixSet d p) (Sfn ω) p)
  let Ufn : (Fin n → Fin 4) → Finset (Fin n) := fun ω => Sfn ω ∪ Srep ω
  -- Bound ∑ ω, #(Sfn ω) = n * 4^(n-1)
  have hsum_S : ∑ ω : Fin n → Fin 4, #(Sfn ω) = n * 4 ^ (n - 1) := by
    have h1 : ∑ ω : Fin n → Fin 4, #(Sfn ω) =
        ∑ i : Fin n, #(Finset.univ.filter fun ω : Fin n → Fin 4 => ω i = 0) := by
      simp only [Sfn, Finset.card_filter]
      rw [Finset.sum_comm]
    rw [h1]
    have h2 : ∀ i : Fin n, #(Finset.univ.filter fun ω : Fin n → Fin 4 => ω i = 0) = 4 ^ (n - 1) := by
      intro i
      let allowed : Fin n → Finset (Fin 4) := fun j => if j = i then {0} else Finset.univ
      have heq : (Finset.univ.filter fun ω : Fin n → Fin 4 => ω i = 0) = Fintype.piFinset allowed := by
        ext ω
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, allowed]
        constructor
        · intro h j
          split_ifs with hj
          · subst hj; simp [h]
          · exact Finset.mem_univ _
        · intro h; have := h i; simpa using this
      rw [heq, Fintype.card_piFinset]
      have hc : ∀ j : Fin n, #(allowed j) = if j = i then 1 else 4 := by
        intro j; simp only [allowed]; split_ifs <;> decide
      simp_rw [hc]
      rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, one_pow, one_mul]
      have hcard_ne : #(Finset.univ.filter fun j : Fin n => j ≠ i) = n - 1 := by
        have hEq : (Finset.univ.filter fun j : Fin n => j ≠ i) = Finset.univ \ {i} := by
          ext j; simp
        rw [hEq, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
          Finset.card_singleton]
      rw [hcard_ne]
    simp_rw [h2]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  -- Bound ∑ ω, #(Srep ω) ≤ n * D * k₁ * (3^k₁ * 4^(n - k₁))
  have hsum_Srep : ∑ ω : Fin n → Fin 4, #(Srep ω) ≤ n * D * (k₁ * (3 ^ k₁ * 4 ^ (n - k₁))) := by
    have h1 : ∑ ω : Fin n → Fin 4, #(Srep ω) =
        ∑ p : Fin n, #(Finset.univ.filter fun ω : Fin n → Fin 4 =>
          ∃ d < D, k₁ ≤ #(gapSet π (prefixSet d p) (Sfn ω) p)) := by
      simp only [Srep, Finset.card_filter]
      rw [Finset.sum_comm]
    rw [h1]
    calc ∑ p : Fin n, #(Finset.univ.filter fun ω : Fin n → Fin 4 =>
            ∃ d < D, k₁ ≤ #(gapSet π (prefixSet d p) (Sfn ω) p))
        ≤ ∑ p : Fin n, ∑ d ∈ Finset.range D,
            #(Finset.univ.filter fun ω : Fin n → Fin 4 =>
              k₁ ≤ #(gapSet π (prefixSet d p) (Sfn ω) p)) := by
          refine Finset.sum_le_sum fun p _ => ?_
          have hsub : (Finset.univ.filter fun ω : Fin n → Fin 4 =>
              ∃ d < D, k₁ ≤ #(gapSet π (prefixSet d p) (Sfn ω) p)) ⊆
              (Finset.range D).biUnion fun d =>
                Finset.univ.filter fun ω : Fin n → Fin 4 =>
                  k₁ ≤ #(gapSet π (prefixSet d p) (Sfn ω) p) := by
            intro ω hω
            rcases (Finset.mem_filter.mp hω).2 with ⟨d, hd, hgap⟩
            exact Finset.mem_biUnion.mpr ⟨d, Finset.mem_range.mpr hd,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgap⟩⟩
          exact (Finset.card_le_card hsub).trans Finset.card_biUnion_le
      _ ≤ ∑ _p : Fin n, ∑ _d ∈ Finset.range D, (k₁ * (3 ^ k₁ * 4 ^ (n - k₁))) := by
          refine Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun d _ => ?_
          exact card_gap_ge_le π (prefixSet d p) p (mem_prefixSet_self d p) hk₁
      _ = n * D * (k₁ * (3 ^ k₁ * 4 ^ (n - k₁))) := by
          simp [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_assoc]
  -- Combine in ℝ to get ∑ ω, (#(Ufn ω) : ℝ) ≤ ((n : ℝ) / 2) * 4 ^ n
  have hsum_U : ∑ ω : Fin n → Fin 4, (#(Ufn ω) : ℝ) ≤ ((n : ℝ) / 2) * (4 : ℝ) ^ n := by
    have hle_nat : ∑ ω : Fin n → Fin 4, #(Ufn ω) ≤
        n * 4 ^ (n - 1) + n * D * (k₁ * (3 ^ k₁ * 4 ^ (n - k₁))) := by
      calc ∑ ω : Fin n → Fin 4, #(Ufn ω)
          ≤ ∑ ω : Fin n → Fin 4, (#(Sfn ω) + #(Srep ω)) :=
            Finset.sum_le_sum fun ω _ => Finset.card_union_le _ _
        _ = (∑ ω, #(Sfn ω)) + (∑ ω, #(Srep ω)) := Finset.sum_add_distrib
        _ ≤ n * 4 ^ (n - 1) + n * D * (k₁ * (3 ^ k₁ * 4 ^ (n - k₁))) := by
            rw [hsum_S]; exact Nat.add_le_add_left hsum_Srep _
    have hle_R : ∑ ω : Fin n → Fin 4, (#(Ufn ω) : ℝ) ≤
        (n : ℝ) * (4 : ℝ) ^ (n - 1) +
        (n : ℝ) * (D : ℝ) * ((k₁ : ℝ) * ((3 : ℝ) ^ k₁ * (4 : ℝ) ^ (n - k₁))) := by
      exact_mod_cast hle_nat
    have hn_pos : 1 ≤ n := le_trans hk₁ hk₁n
    have h4_1 : (4 : ℝ) ^ (n - 1) = (1 / 4 : ℝ) * (4 : ℝ) ^ n := by
      have hpow : (4 : ℝ) ^ n = (4 : ℝ) * (4 : ℝ) ^ (n - 1) := by
        conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ, mul_comm]
      linarith
    have h4_k1 : (3 : ℝ) ^ k₁ * (4 : ℝ) ^ (n - k₁) = (3 / 4 : ℝ) ^ k₁ * (4 : ℝ) ^ n := by
      have hpow : (4 : ℝ) ^ n = (4 : ℝ) ^ k₁ * (4 : ℝ) ^ (n - k₁) := by
        rw [← pow_add, show k₁ + (n - k₁) = n by omega]
      rw [hpow, div_pow]
      have hne : (4 : ℝ) ^ k₁ ≠ 0 := by positivity
      field_simp [hne]
    rw [h4_1, h4_k1] at hle_R
    have hmul : (n : ℝ) * ((D : ℝ) * (k₁ : ℝ) * (3 / 4 : ℝ) ^ k₁) * (4 : ℝ) ^ n ≤
        (n : ℝ) * (1 / 4 : ℝ) * (4 : ℝ) ^ n := by
      have hnn : (0 : ℝ) ≤ (n : ℝ) * (4 : ℝ) ^ n := by positivity
      have := mul_le_mul_of_nonneg_left hprob hnn
      linarith
    linarith
  -- Averaging: there exists ω with (#(Ufn ω) : ℝ) ≤ (n : ℝ) / 2
  have hex : ∃ ω : Fin n → Fin 4, (#(Ufn ω) : ℝ) ≤ (n : ℝ) / 2 := by
    by_contra hall
    push Not at hall
    have hlt : ∑ _ω : Fin n → Fin 4, ((n : ℝ) / 2) < ∑ ω : Fin n → Fin 4, (#(Ufn ω) : ℝ) :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun ω _ => hall ω
    have hcard_univ : #(Finset.univ : Finset (Fin n → Fin 4)) = 4 ^ n := by
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    rw [Finset.sum_const, hcard_univ, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat] at hlt
    linarith
  obtain ⟨ω, hω⟩ := hex
  have hcard_nat : #(Ufn ω) ≤ n / 2 := by
    have h2 : (2 * #(Ufn ω) : ℝ) ≤ (n : ℝ) := by linarith
    have h2N : 2 * #(Ufn ω) ≤ n := by exact_mod_cast h2
    omega
  exact ⟨Ufn ω, hcard_nat, hitsRichGridRects_union_repair π hnD hk₁ (Sfn ω)⟩

private lemma prob_bound_for_C1000 {n : ℕ} (hn3 : 3 ≤ n)
    (hk_le_n : ⌈(1000 : ℝ) * Real.log (Real.log (n : ℝ))⌉₊ ≤ n) :
    let D := Nat.clog 2 n
    let k₁ := ⌈(1000 : ℝ) * Real.log (Real.log (n : ℝ))⌉₊ / 2
    1 ≤ k₁ ∧ k₁ ≤ n ∧ (D : ℝ) * (k₁ : ℝ) * (3 / 4 : ℝ) ^ k₁ ≤ 1 / 4 := by
  intro D k₁
  set k := ⌈(1000 : ℝ) * Real.log (Real.log (n : ℝ))⌉₊
  -- Step 1: log 3 > 1.09 => log (log 3) > 0.08 => k ≥ 80 => n ≥ 80
  have hlog3_gt : (1.09 : ℝ) < Real.log 3 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    have h1 : Real.exp (0.545 : ℝ) < 1.73 := by
      have hb := Real.exp_bound (x := (0.545 : ℝ)) (by norm_num : |(0.545 : ℝ)| ≤ 1) (n := 5) (by norm_num)
      rw [abs_le] at hb
      simp [Finset.sum_range_succ, Nat.factorial] at hb
      linarith
    have h2 : Real.exp (1.09 : ℝ) = Real.exp (0.545 : ℝ) * Real.exp (0.545 : ℝ) := by
      rw [← Real.exp_add]; norm_num
    rw [h2]
    nlinarith [Real.exp_pos (0.545 : ℝ)]
  have hlogn_ge_log3 : Real.log 3 ≤ Real.log (n : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hn3)
  have hll3_gt : (0.08 : ℝ) < Real.log (Real.log (n : ℝ)) := by
    have h1 : Real.log (1.09 : ℝ) < Real.log (Real.log (n : ℝ)) :=
      Real.log_lt_log (by norm_num) (lt_of_lt_of_le hlog3_gt hlogn_ge_log3)
    have h2 : (0.08 : ℝ) < Real.log (1.09 : ℝ) := by
      rw [Real.lt_log_iff_exp_lt (by norm_num)]
      have hb := Real.exp_bound (x := (0.08 : ℝ)) (by norm_num : |(0.08 : ℝ)| ≤ 1) (n := 3) (by norm_num)
      rw [abs_le] at hb
      simp [Finset.sum_range_succ, Nat.factorial] at hb
      linarith
    linarith
  have hk_ge_80 : 80 ≤ k := by
    have h1 : (80 : ℝ) < (1000 : ℝ) * Real.log (Real.log (n : ℝ)) := by linarith
    have h2 : (80 : ℝ) < (k : ℝ) := lt_of_lt_of_le h1 (Nat.le_ceil _)
    exact_mod_cast le_of_lt h2
  have hn_ge_80 : 80 ≤ n := le_trans hk_ge_80 hk_le_n
  -- Step 2: n ≥ 80 => log n ≥ 4 => log(log n) ≥ 1 => k ≥ 1000 => k₁ ≥ 500
  have hlogn_ge_4 : (4 : ℝ) ≤ Real.log (n : ℝ) := by
    rw [Real.le_log_iff_exp_le (by exact_mod_cast (by omega : 0 < n))]
    have h1 : Real.exp (1 : ℝ) < 2.75 := by
      have hb := Real.exp_bound (x := (1 : ℝ)) (by norm_num : |(1 : ℝ)| ≤ 1) (n := 5) (by norm_num)
      rw [abs_le] at hb
      simp [Finset.sum_range_succ, Nat.factorial] at hb
      linarith
    have h4 : Real.exp (4 : ℝ) = (Real.exp 1) ^ 4 := by
      rw [← Real.exp_nat_mul]; norm_num
    have hpow : (Real.exp 1) ^ 4 < 2.75 ^ 4 :=
      pow_lt_pow_left₀ h1 (le_of_lt (Real.exp_pos 1)) (by norm_num)
    have hn80R : (80 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge_80
    rw [h4]; norm_num at hpow; linarith
  have hll_ge_1 : (1 : ℝ) ≤ Real.log (Real.log (n : ℝ)) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have h1 : Real.exp (1 : ℝ) < 2.75 := by
      have hb := Real.exp_bound (x := (1 : ℝ)) (by norm_num : |(1 : ℝ)| ≤ 1) (n := 5) (by norm_num)
      rw [abs_le] at hb
      simp [Finset.sum_range_succ, Nat.factorial] at hb
      linarith
    linarith
  have hk_ge_1000 : 1000 ≤ k := by
    have h1 : (1000 : ℝ) ≤ (1000 : ℝ) * Real.log (Real.log (n : ℝ)) := by linarith
    have h2 : (1000 : ℝ) ≤ (k : ℝ) := h1.trans (Nat.le_ceil _)
    exact_mod_cast h2
  have hk1_ge_1 : 1 ≤ k₁ := by change 1 ≤ k / 2; omega
  have hk1_le_n : k₁ ≤ n := le_trans (Nat.div_le_self k 2) hk_le_n
  refine ⟨hk1_ge_1, hk1_le_n, ?_⟩
  -- Step 3: D ≤ 3 * log n
  have hD_le : (D : ℝ) ≤ 3 * Real.log (n : ℝ) := by
    have hclog_le : D ≤ Nat.ceil (2 * Real.log (n : ℝ)) := by
      refine Nat.clog_le_of_le_pow ?_
      have h1 : Real.log (n : ℝ) ≤ (Nat.ceil (2 * Real.log (n : ℝ)) : ℝ) * Real.log 2 := by
        have hlog2 : (0.6 : ℝ) ≤ Real.log 2 := by
          have := Real.log_two_gt_d9; linarith
        have hceil : 2 * Real.log (n : ℝ) ≤ (Nat.ceil (2 * Real.log (n : ℝ)) : ℝ) := Nat.le_ceil _
        nlinarith
      have h2 := Real.exp_le_exp.mpr h1
      rw [Real.exp_log (by exact_mod_cast (by omega : 0 < n)), Real.exp_nat_mul,
        Real.exp_log (by norm_num)] at h2
      exact_mod_cast h2
    have hceil_lt : (Nat.ceil (2 * Real.log (n : ℝ)) : ℝ) < 2 * Real.log (n : ℝ) + 1 :=
      Nat.ceil_lt_add_one (by linarith)
    have hD_R : (D : ℝ) ≤ (Nat.ceil (2 * Real.log (n : ℝ)) : ℝ) := by exact_mod_cast hclog_le
    linarith
  -- Step 4: (3/4)^k₁ ≤ exp(-k₁ / 4)
  have h34_le : (3 / 4 : ℝ) ^ k₁ ≤ Real.exp (-(k₁ : ℝ) / 4) := by
    have h1 : (3 / 4 : ℝ) ≤ Real.exp (-(1 / 4 : ℝ)) := by
      rw [Real.exp_neg, le_inv_comm₀ (by norm_num) (Real.exp_pos _)]
      have hb := Real.exp_bound (x := (1 / 4 : ℝ)) (by norm_num : |(1 / 4 : ℝ)| ≤ 1) (n := 4) (by norm_num)
      rw [abs_le] at hb
      simp [Finset.sum_range_succ, Nat.factorial] at hb
      linarith
    calc (3 / 4 : ℝ) ^ k₁ ≤ (Real.exp (-(1 / 4 : ℝ))) ^ k₁ :=
          pow_le_pow_left₀ (by norm_num) h1 k₁
      _ = Real.exp ((k₁ : ℝ) * (-(1 / 4 : ℝ))) := (Real.exp_nat_mul _ _).symm
      _ = Real.exp (-(k₁ : ℝ) / 4) := by congr 1; ring
  -- Step 5: k₁ * exp(-k₁ / 8) ≤ 8
  have hk1_exp : (k₁ : ℝ) * Real.exp (-(k₁ : ℝ) / 8) ≤ 8 := by
    have h1 : (k₁ : ℝ) / 8 ≤ Real.exp ((k₁ : ℝ) / 8) := by
      linarith [Real.add_one_le_exp ((k₁ : ℝ) / 8)]
    have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg (-(k₁ : ℝ) / 8))
    have hprod : Real.exp ((k₁ : ℝ) / 8) * Real.exp (-(k₁ : ℝ) / 8) = 1 := by
      rw [← Real.exp_add]; ring_nf; simp
    rw [hprod] at h2
    linarith
  -- Step 6: k₁ / 8 ≥ 2 * log(log n) + 10 => exp(-k₁ / 8) ≤ (log n)^(-2) * exp(-10)
  have hk1_ge_arg : 2 * Real.log (Real.log (n : ℝ)) + 10 ≤ (k₁ : ℝ) / 8 := by
    have hk_ge_R : (1000 : ℝ) * Real.log (Real.log (n : ℝ)) ≤ (k : ℝ) := Nat.le_ceil _
    have hk1_ge_R : (k : ℝ) - 1 ≤ 2 * (k₁ : ℝ) := by
      have h1 : (k : ℝ) ≤ 2 * (k₁ : ℝ) + 1 := by exact_mod_cast (by omega : k ≤ 2 * k₁ + 1)
      linarith
    linarith
  have hexp_tail : Real.exp (-(k₁ : ℝ) / 8) ≤ 1 / ((Real.log (n : ℝ)) ^ 2 * Real.exp 10) := by
    have h1 : Real.exp (-(k₁ : ℝ) / 8) ≤ Real.exp (-(2 * Real.log (Real.log (n : ℝ)) + 10)) :=
      Real.exp_le_exp.mpr (by linarith)
    have h2 : Real.exp (-(2 * Real.log (Real.log (n : ℝ)) + 10)) =
        1 / ((Real.log (n : ℝ)) ^ 2 * Real.exp 10) := by
      rw [Real.exp_neg, Real.exp_add,
        show (2 : ℝ) * Real.log (Real.log (n : ℝ)) = ((2 : ℕ) : ℝ) * Real.log (Real.log (n : ℝ)) by norm_num,
        Real.exp_nat_mul, Real.exp_log (by linarith), one_div]
    linarith
  have hexp10 : (100 : ℝ) ≤ Real.exp 10 := by
    have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h2 : (2 : ℝ) ^ 10 ≤ (Real.exp 1) ^ 10 := pow_le_pow_left₀ (by norm_num) h1 10
    rw [← Real.exp_nat_mul] at h2
    norm_num at h2
    linarith
  -- Combine Steps 3, 4, 5, 6
  have hsplit : Real.exp (-(k₁ : ℝ) / 4) = Real.exp (-(k₁ : ℝ) / 8) * Real.exp (-(k₁ : ℝ) / 8) := by
    rw [← Real.exp_add]; congr 1; ring
  calc (D : ℝ) * (k₁ : ℝ) * (3 / 4 : ℝ) ^ k₁
      ≤ (3 * Real.log (n : ℝ)) * (k₁ : ℝ) * Real.exp (-(k₁ : ℝ) / 4) := by
        have h1 : (D : ℝ) * (k₁ : ℝ) ≤ (3 * Real.log (n : ℝ)) * (k₁ : ℝ) :=
          mul_le_mul_of_nonneg_right hD_le (Nat.cast_nonneg k₁)
        exact mul_le_mul h1 h34_le (by positivity) (by positivity)
    _ = (3 * Real.log (n : ℝ)) * ((k₁ : ℝ) * Real.exp (-(k₁ : ℝ) / 8)) * Real.exp (-(k₁ : ℝ) / 8) := by
        rw [hsplit]; ring
    _ ≤ (3 * Real.log (n : ℝ)) * 8 * (1 / ((Real.log (n : ℝ)) ^ 2 * Real.exp 10)) := by
        have h1 : (3 * Real.log (n : ℝ)) * ((k₁ : ℝ) * Real.exp (-(k₁ : ℝ) / 8)) ≤
            (3 * Real.log (n : ℝ)) * 8 :=
          mul_le_mul_of_nonneg_left hk1_exp (by linarith)
        exact mul_le_mul h1 hexp_tail (Real.exp_nonneg _) (by positivity)
    _ = 24 / (Real.log (n : ℝ) * Real.exp 10) := by
        have hne : Real.log (n : ℝ) ≠ 0 := by linarith
        have hne2 : Real.exp 10 ≠ 0 := ne_of_gt (Real.exp_pos 10)
        field_simp [hne, hne2]; ring
    _ ≤ 1 / 4 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith

end AES10

/--
The answer to `green_76` is yes if $1000$ is replaced by $C \log \log n$ [Gr24]. This follows
from [AES10, Theorem 2.2], which gives $\varepsilon$-nets of size
$O(\varepsilon^{-1} \log \log \varepsilon^{-1})$ for axis-parallel rectangles. These nets are
subsets of $A$. The hypothesis $n \ge 3$ ensures that $\log \log n > 0$.
-/
theorem green_76.variants.subset_log_log :
    ∃ C : ℝ, ∀ A : Finset (ℝ × ℝ), 3 ≤ #A → ∃ A' ⊆ A,
      #A' ≤ #A / 2 ∧ HitsRichRectangles ⌈C * Real.log (Real.log #A)⌉₊ A A' := by
  refine ⟨1000, fun A hA => ?_⟩
  set k := ⌈(1000 : ℝ) * Real.log (Real.log (#A : ℝ))⌉₊
  by_cases hkn : k ≤ #A
  · obtain ⟨eX, π, hred⟩ := exists_grid_reduction A
    obtain ⟨hk1, hk1n, hprob⟩ := prob_bound_for_C1000 hA hkn
    have hnD : #A ≤ 2 ^ Nat.clog 2 #A := Nat.le_pow_clog (by norm_num) #A
    obtain ⟨U, hUcard, hUhits⟩ := exists_grid_net_of_prob_bound π hnD hk1 hk1n hprob
    let A' : Finset (ℝ × ℝ) := U.image fun i => (eX i).1
    refine ⟨A', ?_, ?_, ?_⟩
    · intro p hp
      rcases Finset.mem_image.mp hp with ⟨i, _, rfl⟩
      exact (eX i).2
    · exact (Finset.card_image_le).trans hUcard
    · have hhits_2k1 : HitsRichRectangles (2 * (k / 2)) A A' := hred (2 * (k / 2)) U hUhits
      intro a b hab
      exact hhits_2k1 a b (le_trans (by omega) hab)
  · refine ⟨∅, Finset.empty_subset A, by simp, ?_⟩
    intro a b hab
    have hle : #{p ∈ A | p ∈ Set.Icc a b} ≤ #A := Finset.card_filter_le A _
    omega

end Green76
