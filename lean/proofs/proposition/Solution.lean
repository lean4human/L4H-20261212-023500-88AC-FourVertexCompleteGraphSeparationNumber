import Target

open scoped BigOperators

private def K4Choosable (a b c : ℕ) : Prop :=
  ∀ L : Fin 4 → Finset ℤ,
    (∀ v, (L v).card = a) →
    (∀ u v, u ≠ v → (L u ∩ L v).card ≤ c) →
    ∃ colors : Fin 4 → Finset ℤ,
      (∀ v, colors v ⊆ L v ∧ (colors v).card = b) ∧
        (∀ u v, u ≠ v → Disjoint (colors u) (colors v))

-- Apply Hall to one copy of the list per requested color.
private theorem k4_hall (b : ℕ) (L : Fin 4 → Finset ℤ)
    (h : ∀ S : Finset (Fin 4), S.card * b ≤ (S.biUnion L).card) :
    ∃ C : Fin 4 → Finset ℤ,
      (∀ v, C v ⊆ L v ∧ (C v).card = b) ∧
        (∀ u v, u ≠ v → Disjoint (C u) (C v)) := by
  classical
  let choices : Fin 4 × Fin b → Finset ℤ := fun k => L k.1
  have hh : ∀ S : Finset (Fin 4 × Fin b), S.card ≤ (S.biUnion choices).card := by
    intro S
    let vertices := S.image Prod.fst
    have hsub : S ⊆ vertices ×ˢ Finset.univ := by
      intro p hp
      exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hp, Finset.mem_univ _⟩
    have heq : S.biUnion choices = vertices.biUnion L := by
      ext x
      simp only [choices, vertices, Finset.mem_biUnion, Finset.mem_image]
      aesop
    have hcard := Finset.card_le_card hsub
    simpa [Finset.card_product, heq] using hcard.trans (by simpa using h vertices)
  obtain ⟨f, hf, hmem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_exists_injective choices).mp hh
  let C : Fin 4 → Finset ℤ := fun v => Finset.univ.image (fun i : Fin b => f (v, i))
  refine ⟨C, ?_, ?_⟩
  · intro v
    constructor
    · intro x hx
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
      exact hmem (v, i)
    · change (Finset.univ.image (fun i : Fin b => f (v, i))).card = b
      rw [Finset.card_image_of_injective]
      · simp
      · intro i j eq
        exact congrArg Prod.snd (hf eq)
  · intro u v huv
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨i, -, eqi⟩ := Finset.mem_image.mp hx
    obtain ⟨j, -, eqj⟩ := Finset.mem_image.mp hy
    exact huv (congrArg Prod.fst (hf (eqi.trans eqj.symm)))

private theorem k4_union_lower (a c : ℕ) (L : Fin 4 → Finset ℤ)
    (ha : ∀ v, (L v).card = a)
    (hc : ∀ u v, u ≠ v → (L u ∩ L v).card ≤ c)
    (S : Finset (Fin 4)) :
    S.card * a ≤ (S.biUnion L).card + (S.card * (S.card - 1) / 2) * c := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert v S hv ih =>
    have hi : (L v ∩ S.biUnion L).card ≤ S.card * c := by
      have heq : L v ∩ S.biUnion L = S.biUnion (fun u => L v ∩ L u) := by
        ext x
        simp only [Finset.mem_inter, Finset.mem_biUnion]
        aesop
      rw [heq]
      calc
        _ ≤ ∑ u ∈ S, (L v ∩ L u).card := Finset.card_biUnion_le
        _ ≤ ∑ _u ∈ S, c := Finset.sum_le_sum fun u hu =>
          hc v u (fun he => hv (he ▸ hu))
        _ = _ := by simp
    have h := Finset.card_union_add_card_inter (L v) (S.biUnion L)
    rw [ha v] at h
    rw [Finset.biUnion_insert, Finset.card_insert_of_notMem hv, Nat.add_mul]
    have hs := Finset.card_le_univ S
    have hn : S.card ≤ 4 := by simpa using hs
    interval_cases hm : S.card <;> simp_all <;> omega

private theorem k4_card_filter (T U : Finset ℤ) (h : T ⊆ U) :
    T.card = ∑ x ∈ U, if x ∈ T then 1 else 0 := by
  classical
  rw [← Finset.sum_filter]
  have hf : U.filter (· ∈ T) = T := by
    ext x
    rw [Finset.mem_filter]
    exact ⟨And.right, fun hx => ⟨h hx, hx⟩⟩
  rw [hf]
  simp

-- Sum the membership and pair counts over the shared palette.
private theorem k4_four_bound (a c : ℕ) (L : Fin 4 → Finset ℤ)
    (ha : ∀ v, (L v).card = a)
    (hc : ∀ u v, u ≠ v → (L u ∩ L v).card ≤ c) :
    8 * a ≤ 3 * (Finset.univ.biUnion L).card + 6 * c := by
  classical
  let U := Finset.univ.biUnion L
  have hU (v : Fin 4) : L v ⊆ U :=
    fun x hx => Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ _, hx⟩
  let I (v : Fin 4) (x : ℤ) : ℕ := if x ∈ L v then 1 else 0
  let J (v w : Fin 4) (x : ℤ) : ℕ := if x ∈ L v ∩ L w then 1 else 0
  have hpoint (x : ℤ) :
      2 * (I 0 x + I 1 x + I 2 x + I 3 x) ≤
        3 + J 0 1 x + J 0 2 x + J 0 3 x + J 1 2 x + J 1 3 x + J 2 3 x := by
    simp only [I, J, Finset.mem_inter]
    by_cases h0 : x ∈ L 0 <;> by_cases h1 : x ∈ L 1 <;>
      by_cases h2 : x ∈ L 2 <;> by_cases h3 : x ∈ L 3 <;> simp [h0, h1, h2, h3]
  have htot := Finset.sum_le_sum (s := U) (fun x _ => hpoint x)
  simp only [← Finset.mul_sum, Finset.sum_add_distrib] at htot
  have hthree : ∑ _x ∈ U, (3 : ℕ) = 3 * U.card := by simp [Nat.mul_comm]
  rw [hthree] at htot
  have hI (v : Fin 4) : ∑ x ∈ U, I v x = a := by
    rw [← k4_card_filter (L v) U (hU v), ha]
  have hJ (v w : Fin 4) : ∑ x ∈ U, J v w x = (L v ∩ L w).card :=
    (k4_card_filter _ U ((Finset.inter_subset_left).trans (hU v))).symm
  simp only [hI, hJ] at htot
  have h01 := hc 0 1 (by decide)
  have h02 := hc 0 2 (by decide)
  have h03 := hc 0 3 (by decide)
  have h12 := hc 1 2 (by decide)
  have h13 := hc 1 3 (by decide)
  have h23 := hc 2 3 (by decide)
  change 8 * a ≤ 3 * U.card + 6 * c
  omega

private theorem k4_lower_one (a b : ℕ) (hab : b ≤ a) :
    K4Choosable a b (2 * (a - b) / 3) := by
  intro L ha hc
  apply k4_hall b L
  intro S
  have h := k4_union_lower _ _ L ha hc S
  have hs : S.card ≤ 4 := by simpa using Finset.card_le_univ S
  interval_cases S.card <;> simp only [Nat.reduceMul, Nat.reduceSub, Nat.reduceDiv] at h ⊢ <;>
    omega

private theorem k4_lower_two (a b : ℕ) (hb : 2 * b ≤ a) (ht : a < 3 * b) :
    K4Choosable a b ((4 * a + 1 - 6 * b) / 3) := by
  intro L ha hc
  apply k4_hall b L
  intro S
  by_cases he : S = Finset.univ
  · subst S
    have h := k4_four_bound _ _ L ha hc
    simp only [Finset.card_univ, Fintype.card_fin]
    omega
  · have hs : S.card < 4 := by
      have hin : S ⊂ Finset.univ :=
        Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, he⟩
      simpa using Finset.card_lt_card hin
    have h := k4_union_lower _ _ L ha hc S
    interval_cases S.card <;> simp only [Nat.reduceMul, Nat.reduceSub, Nat.reduceDiv] at h ⊢ <;>
      omega

private theorem k4_lower_three (a b : ℕ) (hb : 3 * b ≤ a) :
    K4Choosable a b (2 * a - 4 * b) := by
  intro L ha hc
  apply k4_hall b L
  intro S
  have hs : S.card ≤ 4 := by simpa using Finset.card_le_univ S
  by_cases hlarge : 1 < S.card
  · obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp hlarge
    have hin : L u ∪ L v ⊆ S.biUnion L := by
      intro x hx
      rcases Finset.mem_union.mp hx with hx | hx
      · exact Finset.mem_biUnion.mpr ⟨u, hu, hx⟩
      · exact Finset.mem_biUnion.mpr ⟨v, hv, hx⟩
    have hcard := Finset.card_le_card hin
    have hinter := hc u v huv
    have hu' := Finset.card_union_add_card_inter (L u) (L v)
    rw [ha, ha] at hu'
    have ht : S.card * b ≤ 4 * b := Nat.mul_le_mul_right b hs
    omega
  · have h := k4_union_lower _ _ L ha hc S
    interval_cases S.card <;> simp only [Nat.reduceMul, Nat.reduceSub, Nat.reduceDiv] at h ⊢ <;>
      omega

private theorem k4_lower_four (a b : ℕ) (hb : 4 * b ≤ a) : K4Choosable a b a := by
  intro L ha _
  apply k4_hall b L
  intro S
  by_cases he : S = ∅
  · simp [he]
  · obtain ⟨v, hv⟩ := Finset.nonempty_iff_ne_empty.mpr he
    have hin : L v ⊆ S.biUnion L := fun x hx => Finset.mem_biUnion.mpr ⟨v, hv, hx⟩
    have h := Finset.card_le_card hin
    rw [ha] at h
    have hs : S.card ≤ 4 := by simpa using Finset.card_le_univ S
    have ht : S.card * b ≤ 4 * b := Nat.mul_le_mul_right b hs
    omega

-- Assign distinct colors to the membership patterns and their multiplicities.
private def colorCode : (Σ _ : Fin 16, ℕ) ↪ ℤ where
  toFun x := ((16 * x.2 + x.1.val : ℕ) : ℤ)
  inj' := by
    intro ⟨i, x⟩ ⟨j, y⟩ h
    change ((16 * x + i.val : ℕ) : ℤ) = ((16 * y + j.val : ℕ) : ℤ) at h
    have hi := i.isLt
    have hj := j.isLt
    have hh : i = j := Fin.ext (by omega)
    have hv : x = y := by omega
    subst j
    subst y
    rfl

private def regions (w : Fin 16 → ℕ) (masks : Finset (Fin 16)) : Finset ℤ :=
  (masks.sigma (fun m => Finset.range (w m))).map colorCode

private theorem regions_card (w : Fin 16 → ℕ) (masks : Finset (Fin 16)) :
    (regions w masks).card = ∑ m ∈ masks, w m := by
  simp [regions, Finset.card_sigma]

private theorem regions_mono (w : Fin 16 → ℕ) {S T : Finset (Fin 16)} (h : S ⊆ T) :
    regions w S ⊆ regions w T := by
  intro x hx
  obtain ⟨m, hm, rfl⟩ := Finset.mem_map.mp hx
  exact Finset.mem_map.mpr
    ⟨m, Finset.mem_sigma.mpr ⟨h (Finset.mem_sigma.mp hm).1, (Finset.mem_sigma.mp hm).2⟩, rfl⟩

private theorem regions_inter (w : Fin 16 → ℕ) (S T : Finset (Fin 16)) :
    regions w S ∩ regions w T = regions w (S ∩ T) := by
  unfold regions
  rw [← Finset.map_inter]
  congr 1
  ext ⟨m, x⟩
  simp only [Finset.mem_sigma, Finset.mem_inter]
  tauto

private def hits (v : Fin 4) (m : Fin 16) : Prop := m.val / (2 ^ v.val) % 2 = 1

private instance (v : Fin 4) (m : Fin 16) : Decidable (hits v m) :=
  inferInstanceAs (Decidable (m.val / (2 ^ v.val) % 2 = 1))

private def vertexMasks (v : Fin 4) : Finset (Fin 16) := Finset.univ.filter (hits v)

private theorem pattern_card (w : Fin 16 → ℕ) (v : Fin 4) :
    (regions w (vertexMasks v)).card = ∑ m : Fin 16, if hits v m then w m else 0 := by
  rw [regions_card, vertexMasks, Finset.sum_filter]

private theorem pattern_overlap (w : Fin 16 → ℕ) (u v : Fin 4) :
    (regions w (vertexMasks u) ∩ regions w (vertexMasks v)).card =
      ∑ m : Fin 16, if hits u m ∧ hits v m then w m else 0 := by
  rw [regions_inter, regions_card]
  have he : vertexMasks u ∩ vertexMasks v =
      Finset.univ.filter (fun m => hits u m ∧ hits v m) := by
    ext m
    simp [vertexMasks]
  rw [he, Finset.sum_filter]

private theorem small_palette (a b c : ℕ) (w : Fin 16 → ℕ)
    (hcard : ∀ v, (regions w (vertexMasks v)).card = a)
    (hpair : ∀ u v, u ≠ v →
      (regions w (vertexMasks u) ∩ regions w (vertexMasks v)).card ≤ c)
    (hsmall : (∑ m : Fin 16, w m) < 4 * b) : ¬ K4Choosable a b c := by
  classical
  intro h
  obtain ⟨C, hC, hd⟩ := h (fun v => regions w (vertexMasks v)) hcard hpair
  have hd' : (↑(Finset.univ : Finset (Fin 4)) : Set (Fin 4)).PairwiseDisjoint C := by
    intro u _ v _ huv
    exact hd u v huv
  have hcount : (Finset.univ.biUnion C).card = 4 * b := by
    rw [Finset.card_biUnion hd']
    simp only [(hC _).2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    simp
  have hsub : Finset.univ.biUnion C ⊆ regions w Finset.univ := by
    intro x hx
    obtain ⟨v, _, hvc⟩ := Finset.mem_biUnion.mp hx
    exact regions_mono w (Finset.subset_univ _) ((hC v).1 hvc)
  have hle := Finset.card_le_card hsub
  rw [hcount, regions_card] at hle
  omega

private theorem k4_upper_one (a b : ℕ) (hab : b ≤ a) (ht : a < 2 * b) :
    ¬ K4Choosable a b (2 * (a - b) / 3 + 1) := by
  let d := a - b
  let p := 2 * d / 3
  let q := (2 * d + 1) / 3
  let r := (2 * d + 2) / 3
  let s := a - (2 * d + 1)
  let t := a - 2 * d
  let w : Fin 16 → ℕ := ![0, s, s, p + 1, t, q, r, 0, t, r, q, 0, p, 0, 0, 0]
  have hsum : p + q + r = 2 * d := by
    dsimp [p, q, r]
    have hh := Nat.mod_add_div (2 * d) 3
    have hm := Nat.mod_lt (2 * d) (by decide : 0 < 3)
    interval_cases (2 * d) % 3 <;> omega
  have hq : q ≤ p + 1 := by dsimp [p, q]; omega
  have hr : r ≤ p + 1 := by dsimp [p, r]; omega
  have hs : s + (2 * d + 1) = a := by dsimp [s, d]; omega
  have hts : t + 2 * d = a := by dsimp [t, d]; omega
  refine small_palette a b (p + 1) w ?_ ?_ ?_
  · intro v
    rw [pattern_card]
    fin_cases v <;> norm_num [Fin.sum_univ_succ, hits, w] <;> omega
  · intro i j hij
    rw [pattern_overlap]
    fin_cases i <;> fin_cases j
    all_goals try (exact (hij rfl).elim)
    all_goals norm_num [Fin.sum_univ_succ, hits, w]
    all_goals omega
  · norm_num [Fin.sum_univ_succ, w]
    dsimp [d] at *
    omega

private theorem k4_upper_two (a b : ℕ) (hb : 2 * b ≤ a) (ht : a < 3 * b) :
    ¬ K4Choosable a b ((4 * a + 1 - 6 * b) / 3 + 1) := by
  let d := a - 2 * b
  let e := 3 * b - a
  let u := (2 * e + 1) / 3
  let R := 2 * e - (u + 1)
  let p := min R u
  let q := R - p
  -- Use groups appearing on pairs and triples of vertices.
  let w : Fin 16 → ℕ := ![0, 0, 0, u, 0, p, q, d, 0, q, p, d, u - 1, d + 1, d + 1, 0]
  have hd : a = 2 * b + d := by dsimp [d]; omega
  have he : d + e = b := by dsimp [d, e]; omega
  have he' : 1 ≤ e := by dsimp [e]; omega
  have hu : 1 ≤ u := by dsimp [u]; omega
  have hR : R + u + 1 = 2 * e := by dsimp [R, u]; omega
  have hR' : R ≤ 2 * u := by dsimp [R, u]; omega
  have hp : p ≤ u := min_le_right _ _
  have hpR : p ≤ R := min_le_left _ _
  have hpq : p + q = R := by dsimp [q]; omega
  have hq : q ≤ u := by
    by_cases h : R ≤ u
    · simp [q, p, min_eq_left h]
    · simp only [q, p, min_eq_right (by omega : u ≤ R)]
      omega
  have hc : (4 * a + 1 - 6 * b) / 3 + 1 = 2 * d + u + 1 := by
    dsimp [u]
    omega
  rw [hc]
  refine small_palette a b (2 * d + u + 1) w ?_ ?_ ?_
  · intro v
    rw [pattern_card]
    fin_cases v <;> norm_num [Fin.sum_univ_succ, hits, w] <;> omega
  · intro i j hij
    rw [pattern_overlap]
    fin_cases i <;> fin_cases j
    all_goals try (exact (hij rfl).elim)
    all_goals norm_num [Fin.sum_univ_succ, hits, w]
    all_goals omega
  · norm_num [Fin.sum_univ_succ, w]
    omega

private theorem k4_upper_three (a b : ℕ) (hb : 3 * b ≤ a) (ht : a < 4 * b) :
    ¬ K4Choosable a b (2 * a - 4 * b + 1) := by
  let N := 4 * b - 1
  let m := N - a
  let s := N - 4 * m
  let w : Fin 16 → ℕ := ![0, 0, 0, 0, 0, 0, 0, m, 0, 0, 0, m, 0, m, m, s]
  have hm : m + a = N := by dsimp [m, N]; omega
  have hs : s + 4 * m = N := by dsimp [s, m, N]; omega
  have hN : N + 1 = 4 * b := by dsimp [N]; omega
  refine small_palette a b (2 * a - 4 * b + 1) w ?_ ?_ ?_
  · intro v
    rw [pattern_card]
    fin_cases v <;> norm_num [Fin.sum_univ_succ, hits, w] <;> omega
  · intro i j hij
    rw [pattern_overlap]
    fin_cases i <;> fin_cases j
    all_goals try (exact (hij rfl).elim)
    all_goals norm_num [Fin.sum_univ_succ, hits, w]
    all_goals omega
  · norm_num [Fin.sum_univ_succ, w]
    omega

private def K4Separation (a b c : ℕ) : Prop :=
  c ≤ a ∧ K4Choosable a b c ∧
    ∀ d : ℕ, d ≤ a → K4Choosable a b d → d ≤ c

private theorem separation_of_sharp (a b c : ℕ) (hca : c ≤ a)
    (h : K4Choosable a b c) (hn : ¬ K4Choosable a b (c + 1)) :
    K4Separation a b c := by
  refine ⟨hca, h, ?_⟩
  intro d _ hd
  by_contra! he
  apply hn
  intro L hcard hoverlap
  apply hd L hcard
  intro i j hij
  exact (hoverlap i j hij).trans (by omega)

theorem wishpool_solution : wishpool_target_prop := by
  change ∀ a b : ℕ, b ≤ a →
    (a < 2 * b → K4Separation a b (2 * (a - b) / 3)) ∧
    (2 * b ≤ a → a < 3 * b → K4Separation a b ((4 * a + 1 - 6 * b) / 3)) ∧
    (3 * b ≤ a → a < 4 * b → K4Separation a b (2 * a - 4 * b)) ∧
    (4 * b ≤ a → K4Separation a b a)
  intro a b hab
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ht
    exact separation_of_sharp a b _ (by omega) (k4_lower_one a b hab)
      (k4_upper_one a b hab ht)
  · intro hb ht
    exact separation_of_sharp a b _ (by omega) (k4_lower_two a b hb ht)
      (k4_upper_two a b hb ht)
  · intro hb ht
    exact separation_of_sharp a b _ (by omega) (k4_lower_three a b hb)
      (k4_upper_three a b hb ht)
  · intro hb
    exact ⟨le_rfl, k4_lower_four a b hb, fun _ h _ => h⟩
