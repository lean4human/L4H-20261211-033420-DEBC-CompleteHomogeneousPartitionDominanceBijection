import Mathlib
import Target

private def descendingList (xs : List ℕ) : Prop :=
  xs.Pairwise (fun a b => b ≤ a)

private def boundedPart (m s : ℕ) (xs : List ℕ) : Prop :=
  xs.length = m ∧ descendingList xs ∧ ∀ a ∈ xs, 0 < a ∧ a ≤ s

private abbrev IncSeq (m s : ℕ) : Type :=
  { f : Fin m → ℕ // Monotone f ∧ ∀ i, 1 ≤ f i ∧ f i ≤ s }

private abbrev BoundedPartType (m s : ℕ) : Type :=
  { xs : List ℕ // boundedPart m s xs }

private abbrev CardSubset (m n : ℕ) : Type :=
  { R : Finset (Fin m) // R.card = n }

private abbrev DisjFinsetPair (N n p : ℕ) : Type :=
  { P : Finset (Fin N) × Finset (Fin N) // P.1.card = n ∧ P.2.card = p ∧ Disjoint P.1 P.2 }

private lemma orderEmbOfFin_congr {N m : ℕ} {A B : Finset (Fin N)} (h : A = B)
    (hA : A.card = m) (hB : B.card = m) (i : Fin m) :
    A.orderEmbOfFin hA i = B.orderEmbOfFin hB i := by
  subst h
  rfl

private lemma pairwise_getElem_of_descending {xs : List ℕ} (h : descendingList xs)
    {i j : ℕ} (hi : i < xs.length) (hj : j < xs.length) (hij : i ≤ j) :
    xs[j] ≤ xs[i] := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact List.pairwise_iff_getElem.mp h i j hi hj hlt

private def bpToInc {m s : ℕ} (x : BoundedPartType m s) : IncSeq m s :=
  ⟨fun i => x.1.reverse[i.1]'(by rw [List.length_reverse, x.2.1]; exact i.2), by
    constructor
    · intro i j hij
      have hlen : x.1.length = m := x.2.1
      have hi' : m - 1 - i.1 < x.1.length := by omega
      have hj' : m - 1 - j.1 < x.1.length := by omega
      simp only [List.getElem_reverse, hlen]
      exact pairwise_getElem_of_descending x.2.2.1 hj' hi' (by omega)
    · intro i
      have hmem : x.1.reverse[i.1]'(by rw [List.length_reverse, x.2.1]; exact i.2) ∈ x.1 := by
        rw [← List.mem_reverse]
        exact List.getElem_mem _
      have hb := x.2.2.2 _ hmem
      exact ⟨hb.1, hb.2⟩⟩

private def incToBp {m s : ℕ} (f : IncSeq m s) : BoundedPartType m s :=
  ⟨(List.ofFn f.1).reverse, by
    refine ⟨by simp, ?_, ?_⟩
    · rw [descendingList, List.pairwise_iff_getElem]
      intro i j hi hj hij
      simp only [List.length_reverse, List.length_ofFn] at hi hj
      simp only [List.getElem_reverse, List.length_ofFn, List.getElem_ofFn]
      exact f.2.1 (show (⟨m - 1 - j, by omega⟩ : Fin m) ≤ ⟨m - 1 - i, by omega⟩ by
        simp only [Fin.mk_le_mk]; omega)
    · intro a ha
      rw [List.mem_reverse, List.mem_ofFn] at ha
      rcases ha with ⟨i, rfl⟩
      exact f.2.2 i⟩

private lemma incToBp_bpToInc {m s : ℕ} (x : BoundedPartType m s) :
    incToBp (bpToInc x) = x := by
  apply Subtype.ext
  change (List.ofFn (fun i : Fin m => x.1.reverse[i.1]'(by rw [List.length_reverse, x.2.1]; exact i.2))).reverse = x.1
  have hrev : List.ofFn (fun i : Fin m => x.1.reverse[i.1]'(by rw [List.length_reverse, x.2.1]; exact i.2)) = x.1.reverse := by
    apply List.ext_getElem
    · simp [x.2.1]
    · intro i h1 h2
      simp
  rw [hrev, List.reverse_reverse]

private lemma bpToInc_incToBp {m s : ℕ} (f : IncSeq m s) :
    bpToInc (incToBp f) = f := by
  apply Subtype.ext
  funext i
  simp [bpToInc, incToBp]

private lemma incToBp_perm {m s : ℕ} (f : IncSeq m s) :
    List.Perm (incToBp f).1 (List.ofFn f.1) :=
  List.reverse_perm _

private def incToCardSubset {m s : ℕ} (hs : 0 < s) (f : IncSeq m s) :
    CardSubset (m + (s - 1)) m :=
  ⟨Finset.univ.image (fun i : Fin m => ⟨f.1 i - 1 + i.1, by
      have hi := f.2.2 i
      omega⟩), by
    rw [Finset.card_image_of_injective]
    · simp
    · intro i j hij
      have hval : f.1 i - 1 + i.1 = f.1 j - 1 + j.1 := congrArg Fin.val hij
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : f.1 i ≤ f.1 j := f.2.1 (le_of_lt hlt)
        have hi := f.2.2 i
        have hj := f.2.2 j
        omega
      · have hle : f.1 j ≤ f.1 i := f.2.1 (le_of_lt hgt)
        have hi := f.2.2 i
        have hj := f.2.2 j
        omega⟩

private lemma orderEmbOfFin_incToCardSubset {m s : ℕ} (hs : 0 < s) (f : IncSeq m s) (i : Fin m) :
    ((incToCardSubset hs f).1.orderEmbOfFin (incToCardSubset hs f).2 i).1 = f.1 i - 1 + i.1 := by
  let g : Fin m → Fin (m + (s - 1)) :=
    fun k => ⟨f.1 k - 1 + k.1, by have hk := f.2.2 k; omega⟩
  have hg_strict : StrictMono g := by
    intro a b hab
    have hle : f.1 a ≤ f.1 b := f.2.1 (le_of_lt hab)
    have ha := f.2.2 a
    have hb := f.2.2 b
    change f.1 a - 1 + a.1 < f.1 b - 1 + b.1
    omega
  have hg_mem : ∀ k : Fin m, g k ∈ (incToCardSubset hs f).1 := by
    intro k
    exact Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩
  have heq : ⇑((incToCardSubset hs f).1.orderEmbOfFin (incToCardSubset hs f).2) = g :=
    (Finset.orderEmbOfFin_unique (incToCardSubset hs f).2 hg_mem hg_strict).symm
  exact congrArg Fin.val (congrFun heq i)

private def cardSubsetToInc {m s : ℕ} (hs : 0 < s) (S : CardSubset (m + (s - 1)) m) : IncSeq m s :=
  ⟨fun i => (S.1.orderEmbOfFin S.2 i).1 - i.1 + 1, by
    let e := S.1.orderEmbOfFin S.2
    have hstep : ∀ a b : Fin m, a ≤ b → (e a).1 + (b.1 - a.1) ≤ (e b).1 := by
      intro a b hab
      have hab' : a.1 ≤ b.1 := hab
      have hdiff : ∀ d : ℕ, ∀ (x : Fin m) (hx : x.1 + d < m),
          (e x).1 + d ≤ (e ⟨x.1 + d, hx⟩).1 := by
        intro d
        induction d with
        | zero => intro x _; simp
        | succ d ih =>
          intro x hx
          have hx' : x.1 + d < m := by omega
          have h1 := ih x hx'
          have hlt : (⟨x.1 + d, hx'⟩ : Fin m) < ⟨x.1 + (d + 1), hx⟩ := by
            change x.1 + d < x.1 + (d + 1); omega
          have h2 : (e ⟨x.1 + d, hx'⟩).1 < (e ⟨x.1 + (d + 1), hx⟩).1 := e.strictMono hlt
          omega
      have hsub : a.1 + (b.1 - a.1) = b.1 := by omega
      have h := hdiff (b.1 - a.1) a (by omega)
      have hfin : (⟨a.1 + (b.1 - a.1), by omega⟩ : Fin m) = b := Fin.ext hsub
      rw [hfin] at h
      exact h
    constructor
    · intro a b hab
      dsimp only
      have hab' : a.1 ≤ b.1 := hab
      have h := hstep a b hab
      have ha : a.1 ≤ (e a).1 := by
        have h0 := hstep ⟨0, by omega⟩ a (show (⟨0, by omega⟩ : Fin m) ≤ a by change 0 ≤ a.1; omega)
        change (e ⟨0, by omega⟩).1 + (a.1 - 0) ≤ (e a).1 at h0
        omega
      change (e a).1 - a.1 + 1 ≤ (e b).1 - b.1 + 1
      omega
    · intro i
      dsimp only
      change 1 ≤ (e i).1 - i.1 + 1 ∧ (e i).1 - i.1 + 1 ≤ s
      constructor
      · omega
      · have htop : (e i).1 + (m - 1 - i.1) ≤ m + (s - 1) - 1 := by
          have hi_lt : i.1 < m := i.2
          have h := hstep i ⟨m - 1, by omega⟩ (show i ≤ ⟨m - 1, by omega⟩ by
            change i.1 ≤ m - 1; omega)
          change (e i).1 + (m - 1 - i.1) ≤ (e ⟨m - 1, by omega⟩).1 at h
          have hlt := (e ⟨m - 1, by omega⟩).2
          omega
        have hi_lt : i.1 < m := i.2
        omega⟩

private def incEquivCardSubset {m s : ℕ} (hs : 0 < s) :
    IncSeq m s ≃ CardSubset (m + (s - 1)) m where
  toFun := incToCardSubset hs
  invFun := cardSubsetToInc hs
  left_inv f := by
    apply Subtype.ext
    funext i
    simp only [cardSubsetToInc]
    rw [orderEmbOfFin_incToCardSubset hs f i]
    have hi := f.2.2 i
    omega
  right_inv S := by
    apply Subtype.ext
    ext x
    simp only [incToCardSubset, cardSubsetToInc, Finset.mem_image, Finset.mem_univ, true_and]
    let e := S.1.orderEmbOfFin S.2
    have hge : ∀ i : Fin m, i.1 ≤ (e i).1 := by
      intro i
      have hdiff : ∀ d : ℕ, ∀ (hd : d < m), d ≤ (e ⟨d, hd⟩).1 := by
        intro d
        induction d with
        | zero => intro _; omega
        | succ d ih =>
          intro hd
          have h1 := ih (by omega)
          have h2 : (e ⟨d, by omega⟩).1 < (e ⟨d + 1, hd⟩).1 := e.strictMono (by
            change d < d + 1; omega)
          omega
      exact hdiff i.1 i.2
    constructor
    · rintro ⟨i, hi⟩
      have hval : (e i).1 - i.1 + 1 - 1 + i.1 = (e i).1 := by
        have := hge i; omega
      have hfeq : (⟨(e i).1 - i.1 + 1 - 1 + i.1, by
          have := (cardSubsetToInc hs S).2.2 i; omega⟩ : Fin (m + (s - 1))) = e i :=
        Fin.ext hval
      rw [← hi, hfeq]
      exact Finset.orderEmbOfFin_mem S.1 S.2 i
    · intro hx
      have hrange : x ∈ Set.range e := by
        rw [Finset.range_orderEmbOfFin]
        exact hx
      rcases hrange with ⟨i, rfl⟩
      refine ⟨i, Fin.ext ?_⟩
      have := hge i
      change (e i).1 - i.1 + 1 - 1 + i.1 = (e i).1
      omega

private def disjToUnionAndRel {N n p : ℕ} (P : DisjFinsetPair N n p) :
    CardSubset N (n + p) × CardSubset (n + p) n :=
  let U : Finset (Fin N) := P.1.1 ∪ P.1.2
  have hU : U.card = n + p := by
    rw [Finset.card_union_of_disjoint P.2.2.2, P.2.1, P.2.2.1]
  let eU := U.orderEmbOfFin hU
  let R : Finset (Fin (n + p)) := Finset.univ.filter (fun k => eU k ∈ P.1.1)
  have hR : R.card = n := by
    have himg : R.image eU = P.1.1 := by
      ext x
      simp only [R, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨k, hk, rfl⟩; exact hk
      · intro hx
        have hxU : x ∈ U := Finset.mem_union_left P.1.2 hx
        have hr : x ∈ Set.range eU := by
          rw [Finset.range_orderEmbOfFin]; exact hxU
        rcases hr with ⟨k, rfl⟩
        exact ⟨k, hx, rfl⟩
    calc R.card = (R.image eU).card := (Finset.card_image_of_injective R eU.injective).symm
      _ = P.1.1.card := by rw [himg]
      _ = n := P.2.1
  (⟨U, hU⟩, ⟨R, hR⟩)

private def unionAndRelToDisj {N n p : ℕ}
    (Q : CardSubset N (n + p) × CardSubset (n + p) n) : DisjFinsetPair N n p :=
  let eU := Q.1.1.orderEmbOfFin Q.1.2
  let S1 : Finset (Fin N) := Q.2.1.image eU
  let S2 : Finset (Fin N) := Q.2.1ᶜ.image eU
  ⟨(S1, S2), by
    refine ⟨?_, ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ eU.injective, Q.2.2]
    · rw [Finset.card_image_of_injective _ eU.injective, Finset.card_compl, Fintype.card_fin, Q.2.2]
      omega
    · rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [S1, S2, Finset.mem_image] at hx1 hx2
      rcases hx1 with ⟨a, ha, rfl⟩
      rcases hx2 with ⟨b, hb, hab⟩
      have heq := eU.injective hab
      subst heq
      exact (Finset.mem_compl.mp hb) ha⟩

private def disjEquivUnionRel (N n p : ℕ) :
    DisjFinsetPair N n p ≃ CardSubset N (n + p) × CardSubset (n + p) n where
  toFun := disjToUnionAndRel
  invFun := unionAndRelToDisj
  left_inv P := by
    apply Subtype.ext
    apply Prod.ext
    · ext x
      simp only [unionAndRelToDisj, disjToUnionAndRel, Finset.mem_image, Finset.mem_filter,
        Finset.mem_univ, true_and]
      constructor
      · rintro ⟨k, hk, rfl⟩; exact hk
      · intro hx
        have hU : (P.1.1 ∪ P.1.2).card = n + p := by
          rw [Finset.card_union_of_disjoint P.2.2.2, P.2.1, P.2.2.1]
        have hxU : x ∈ P.1.1 ∪ P.1.2 := Finset.mem_union_left P.1.2 hx
        have hr : x ∈ Set.range ((P.1.1 ∪ P.1.2).orderEmbOfFin hU) := by
          rw [Finset.range_orderEmbOfFin]; exact hxU
        rcases hr with ⟨k, rfl⟩
        exact ⟨k, hx, rfl⟩
    · ext x
      simp only [unionAndRelToDisj, disjToUnionAndRel, Finset.mem_image, Finset.mem_compl,
        Finset.mem_filter, Finset.mem_univ, true_and]
      have hU : (P.1.1 ∪ P.1.2).card = n + p := by
        rw [Finset.card_union_of_disjoint P.2.2.2, P.2.1, P.2.2.1]
      constructor
      · rintro ⟨k, hk, rfl⟩
        have hmem : (P.1.1 ∪ P.1.2).orderEmbOfFin hU k ∈ P.1.1 ∪ P.1.2 :=
          Finset.orderEmbOfFin_mem _ hU k
        rcases Finset.mem_union.mp hmem with h1 | h2
        · exact absurd h1 hk
        · exact h2
      · intro hx
        have hxU : x ∈ P.1.1 ∪ P.1.2 := Finset.mem_union_right P.1.1 hx
        have hr : x ∈ Set.range ((P.1.1 ∪ P.1.2).orderEmbOfFin hU) := by
          rw [Finset.range_orderEmbOfFin]; exact hxU
        rcases hr with ⟨k, rfl⟩
        refine ⟨k, ?_, rfl⟩
        intro h1
        exact Finset.disjoint_left.mp P.2.2.2 h1 hx
  right_inv Q := by
    rcases Q with ⟨U, R⟩
    have hunion : R.1.image (U.1.orderEmbOfFin U.2) ∪ R.1ᶜ.image (U.1.orderEmbOfFin U.2) = U.1 := by
      rw [← Finset.image_union, Finset.union_compl]
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      rw [← Set.mem_range, Finset.range_orderEmbOfFin, Finset.mem_coe]
    apply Prod.ext
    · apply Subtype.ext
      exact hunion
    · apply Subtype.ext
      ext k
      dsimp only [disjToUnionAndRel, unionAndRelToDisj]
      rw [Finset.mem_filter]
      simp only [Finset.mem_univ, true_and]
      rw [orderEmbOfFin_congr hunion _ U.2 k]
      simp only [Finset.mem_image]
      constructor
      · rintro ⟨a, ha, hab⟩
        have heq := (U.1.orderEmbOfFin U.2).injective hab
        subst heq; exact ha
      · intro hk
        exact ⟨k, hk, rfl⟩

private def disjToFirstAndComp {n p s : ℕ} (hs : 0 < s)
    (P : DisjFinsetPair (n + p + (s - 1)) n p) :
    CardSubset (n + (p + s - 1)) n × CardSubset (p + (s - 1)) p :=
  have hN1 : n + p + (s - 1) = n + (p + s - 1) := by omega
  let S1' : Finset (Fin (n + (p + s - 1))) := P.1.1.map (finCongr hN1).toEmbedding
  have hS1' : S1'.card = n := by rw [Finset.card_map, P.2.1]
  have hcomp : P.1.1ᶜ.card = p + (s - 1) := by
    rw [Finset.card_compl, Fintype.card_fin, P.2.1]; omega
  let eC := P.1.1ᶜ.orderEmbOfFin hcomp
  let T2 : Finset (Fin (p + (s - 1))) := Finset.univ.filter (fun k => eC k ∈ P.1.2)
  have hT2 : T2.card = p := by
    have himg : T2.image eC = P.1.2 := by
      ext x
      simp only [T2, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨k, hk, rfl⟩; exact hk
      · intro hx
        have hxC : x ∈ P.1.1ᶜ := Finset.mem_compl.mpr (Finset.disjoint_right.mp P.2.2.2 hx)
        have hr : x ∈ Set.range eC := by rw [Finset.range_orderEmbOfFin]; exact hxC
        rcases hr with ⟨k, rfl⟩
        exact ⟨k, hx, rfl⟩
    calc T2.card = (T2.image eC).card := (Finset.card_image_of_injective T2 eC.injective).symm
      _ = P.1.2.card := by rw [himg]
      _ = p := P.2.2.1
  (⟨S1', hS1'⟩, ⟨T2, hT2⟩)

private def firstAndCompToDisj {n p s : ℕ} (hs : 0 < s)
    (Q : CardSubset (n + (p + s - 1)) n × CardSubset (p + (s - 1)) p) :
    DisjFinsetPair (n + p + (s - 1)) n p :=
  have hN1 : n + (p + s - 1) = n + p + (s - 1) := by omega
  let S1 : Finset (Fin (n + p + (s - 1))) := Q.1.1.map (finCongr hN1).toEmbedding
  have hS1 : S1.card = n := by rw [Finset.card_map, Q.1.2]
  have hcomp : S1ᶜ.card = p + (s - 1) := by
    rw [Finset.card_compl, Fintype.card_fin, hS1]; omega
  let eC := S1ᶜ.orderEmbOfFin hcomp
  let S2 : Finset (Fin (n + p + (s - 1))) := Q.2.1.image eC
  ⟨(S1, S2), by
    refine ⟨hS1, ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ eC.injective, Q.2.2]
    · rw [Finset.disjoint_right]
      intro x hx2
      simp only [S2, Finset.mem_image] at hx2
      rcases hx2 with ⟨k, _, rfl⟩
      exact Finset.mem_compl.mp (Finset.orderEmbOfFin_mem S1ᶜ hcomp k)⟩

private def disjEquivFirstComp {n p s : ℕ} (hs : 0 < s) :
    DisjFinsetPair (n + p + (s - 1)) n p ≃
      CardSubset (n + (p + s - 1)) n × CardSubset (p + (s - 1)) p where
  toFun := disjToFirstAndComp hs
  invFun := firstAndCompToDisj hs
  left_inv P := by
    apply Subtype.ext
    have hS1 : (firstAndCompToDisj hs (disjToFirstAndComp hs P)).1.1 = P.1.1 := by
      ext x
      simp only [firstAndCompToDisj, disjToFirstAndComp, Finset.mem_map,
        Equiv.toEmbedding_apply]
      constructor
      · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
        simpa using hz
      · intro hx
        exact ⟨finCongr (by omega) x, ⟨x, hx, rfl⟩, by simp⟩
    apply Prod.ext hS1
    ext x
    simp only [firstAndCompToDisj, disjToFirstAndComp]
    have hcomp : P.1.1ᶜ.card = p + (s - 1) := by
      rw [Finset.card_compl, Fintype.card_fin, P.2.1]; omega
    have hEmb : (P.1.1.map (finCongr (by omega : n + p + (s - 1) = n + (p + s - 1))).toEmbedding |>.map
        (finCongr (by omega : n + (p + s - 1) = n + p + (s - 1))).toEmbedding)ᶜ.orderEmbOfFin
        (by rw [Finset.card_compl, Fintype.card_fin, Finset.card_map, Finset.card_map, P.2.1]; omega) =
        P.1.1ᶜ.orderEmbOfFin hcomp := by
      congr 1
      ext y
      simp only [Finset.mem_compl, Finset.mem_map, Equiv.toEmbedding_apply]
      constructor
      · intro hy hP; apply hy; exact ⟨finCongr (by omega) y, ⟨y, hP, rfl⟩, by simp⟩
      · intro hy hP; apply hy; rcases hP with ⟨a, ⟨b, hb, rfl⟩, rfl⟩; simpa using hb
    rw [Finset.mem_image]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨k, hk, hkx⟩
      rw [hEmb] at hkx
      rw [← hkx]
      exact hk
    · intro hx
      have hxC : x ∈ P.1.1ᶜ := Finset.mem_compl.mpr (Finset.disjoint_right.mp P.2.2.2 hx)
      have hr : x ∈ Set.range (P.1.1ᶜ.orderEmbOfFin hcomp) := by
        rw [Finset.range_orderEmbOfFin]; exact hxC
      rcases hr with ⟨k, rfl⟩
      refine ⟨k, hx, ?_⟩
      rw [hEmb]
  right_inv Q := by
    rcases Q with ⟨S1, T2⟩
    apply Prod.ext
    · apply Subtype.ext
      ext x
      simp only [disjToFirstAndComp, firstAndCompToDisj, Finset.mem_map, Equiv.toEmbedding_apply]
      constructor
      · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩; simpa using hz
      · intro hx; exact ⟨finCongr (by omega) x, ⟨x, hx, rfl⟩, by simp⟩
    · apply Subtype.ext
      ext k
      simp only [disjToFirstAndComp, firstAndCompToDisj, Finset.mem_filter, Finset.mem_univ,
        true_and, Finset.mem_image]
      constructor
      · rintro ⟨a, ha, hab⟩
        have heq := ((S1.1.map (finCongr (by omega : n + (p + s - 1) = n + p + (s - 1))).toEmbedding)ᶜ.orderEmbOfFin _).injective hab
        subst heq; exact ha
      · intro hk
        exact ⟨k, hk, rfl⟩

private def pairEquivIncRel (n p s : ℕ) (hs : 0 < s) :
    IncSeq (n + p) s × CardSubset (n + p) n ≃ IncSeq n (p + s) × IncSeq p s :=
  (Equiv.prodCongr (incEquivCardSubset hs) (Equiv.refl _)).trans <|
  (disjEquivUnionRel (n + p + (s - 1)) n p).symm.trans <|
  (disjEquivFirstComp hs).trans <|
  Equiv.prodCongr (incEquivCardSubset (by omega : 0 < p + s)).symm (incEquivCardSubset hs).symm

private lemma card_lt_in_finset {N m : ℕ} (S : Finset (Fin N)) (hS : S.card = m) (i : Fin m) :
    (S.filter (fun x => x < S.orderEmbOfFin hS i)).card = i.1 := by
  let e := S.orderEmbOfFin hS
  have himg : (Finset.univ.filter (fun k : Fin m => k < i)).image e =
      S.filter (fun x => x < e i) := by
    ext x
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨k, hk, rfl⟩
      exact ⟨Finset.orderEmbOfFin_mem S hS k, e.strictMono hk⟩
    · rintro ⟨hxS, hxlt⟩
      have hr : x ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hxS
      rcases hr with ⟨k, rfl⟩
      exact ⟨k, e.lt_iff_lt.mp hxlt, rfl⟩
  rw [← himg, Finset.card_image_of_injective _ e.injective]
  have hbij : (Finset.univ.filter (fun k : Fin m => k < i)).image Fin.val = Finset.range i.1 := by
    ext a
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
    constructor
    · rintro ⟨k, hk, rfl⟩; exact hk
    · intro ha; exact ⟨⟨a, lt_trans ha i.2⟩, ha, rfl⟩
  rw [← Finset.card_range i.1, ← hbij, Finset.card_image_of_injective _ Fin.val_injective]

private lemma card_lt_split {N : ℕ} (S : Finset (Fin N)) (y : Fin N) :
    (S.filter (fun x => x < y)).card + (Sᶜ.filter (fun x => x < y)).card = y.1 := by
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter disjoint_compl_right)]
  rw [← Finset.filter_union, Finset.union_compl]
  have hbij : (Finset.univ.filter (fun x : Fin N => x < y)).image Fin.val = Finset.range y.1 := by
    ext a
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact hx
    · intro ha; exact ⟨⟨a, lt_trans ha y.2⟩, ha, rfl⟩
  rw [← Finset.card_range y.1, ← hbij, Finset.card_image_of_injective _ Fin.val_injective]

private lemma pairEquivIncRel_fst {n p s : ℕ} (hs : 0 < s)
    (lam : IncSeq (n + p) s) (R : CardSubset (n + p) n) (i : Fin n) :
    (pairEquivIncRel n p s hs (lam, R)).1.1 i =
      lam.1 (R.1.orderEmbOfFin R.2 i) + ((R.1.orderEmbOfFin R.2 i).1 - i.1) := by
  let U := incToCardSubset hs lam
  let eU := U.1.orderEmbOfFin U.2
  let eR := R.1.orderEmbOfFin R.2
  let S1 := R.1.image eU
  have hS1 : S1.card = n := by rw [Finset.card_image_of_injective _ eU.injective, R.2]
  have hN1 : n + p + (s - 1) = n + (p + s - 1) := by omega
  let S1' := S1.map (finCongr hN1).toEmbedding
  have hS1' : S1'.card = n := by rw [Finset.card_map, hS1]
  let g : Fin n → Fin (n + (p + s - 1)) := fun k => finCongr hN1 (eU (eR k))
  have hg_strict : StrictMono g := by
    intro a b hab
    change (eU (eR a)).1 < (eU (eR b)).1
    exact eU.strictMono (eR.strictMono hab)
  have hg_mem : ∀ k : Fin n, g k ∈ S1' := by
    intro k
    simp only [S1', S1, g, Finset.mem_map, Finset.mem_image, Equiv.toEmbedding_apply]
    exact ⟨eU (eR k), ⟨eR k, Finset.orderEmbOfFin_mem R.1 R.2 k, rfl⟩, rfl⟩
  have heq : ⇑(S1'.orderEmbOfFin hS1') = g :=
    (Finset.orderEmbOfFin_unique hS1' hg_mem hg_strict).symm
  change (S1'.orderEmbOfFin hS1' i).1 - i.1 + 1 = _
  rw [congrArg Fin.val (congrFun heq i)]
  change (eU (eR i)).1 - i.1 + 1 = _
  have heU_val : (eU (eR i)).1 = lam.1 (eR i) - 1 + (eR i).1 :=
    orderEmbOfFin_incToCardSubset hs lam (eR i)
  have hle : i.1 ≤ (eR i).1 := by
    have h := card_lt_in_finset R.1 R.2 i
    have htot := card_lt_split R.1 (eR i)
    change (R.1.filter (fun x => x < eR i)).card = i.1 at h
    omega
  have hlam := lam.2.2 (eR i)
  change (eU (eR i)).1 - i.1 + 1 = lam.1 (eR i) + ((eR i).1 - i.1)
  omega

private lemma pairEquivIncRel_snd {n p s : ℕ} (hs : 0 < s)
    (lam : IncSeq (n + p) s) (R : CardSubset (n + p) n) (l : Fin p) :
    (pairEquivIncRel n p s hs (lam, R)).2.1 l =
      lam.1 (R.1ᶜ.orderEmbOfFin (by rw [Finset.card_compl, Fintype.card_fin, R.2]; omega) l) := by
  let U := incToCardSubset hs lam
  let eU := U.1.orderEmbOfFin U.2
  have hRc : R.1ᶜ.card = p := by rw [Finset.card_compl, Fintype.card_fin, R.2]; omega
  let eRc := R.1ᶜ.orderEmbOfFin hRc
  let S1 := R.1.image eU
  let S2 := R.1ᶜ.image eU
  have hS1 : S1.card = n := by rw [Finset.card_image_of_injective _ eU.injective, R.2]
  have hS2 : S2.card = p := by rw [Finset.card_image_of_injective _ eU.injective, hRc]
  have hcomp : S1ᶜ.card = p + (s - 1) := by
    rw [Finset.card_compl, Fintype.card_fin, hS1]; omega
  let eC := S1ᶜ.orderEmbOfFin hcomp
  let T2 := Finset.univ.filter (fun k : Fin (p + (s - 1)) => eC k ∈ S2)
  have hT2 : T2.card = p := by
    have himg : T2.image eC = S2 := by
      ext x
      simp only [T2, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨k, hk, rfl⟩; exact hk
      · intro hx
        have hxC : x ∈ S1ᶜ := by
          rw [Finset.mem_compl]
          intro hx1
          simp only [S1, S2, Finset.mem_image] at hx1 hx
          rcases hx1 with ⟨a, ha, rfl⟩
          rcases hx with ⟨b, hb, hab⟩
          have heq := eU.injective hab
          subst heq
          exact (Finset.mem_compl.mp hb) ha
        have hr : x ∈ Set.range eC := by rw [Finset.range_orderEmbOfFin]; exact hxC
        rcases hr with ⟨k, rfl⟩
        exact ⟨k, hx, rfl⟩
    calc T2.card = (T2.image eC).card := (Finset.card_image_of_injective T2 eC.injective).symm
      _ = S2.card := by rw [himg]
      _ = p := hS2
  have heC_eq : eC (T2.orderEmbOfFin hT2 l) = eU (eRc l) := by
    have h1 : ⇑(S2.orderEmbOfFin hS2) = fun k => eU (eRc k) := by
      apply (Finset.orderEmbOfFin_unique hS2 _ (fun a b hab => eU.strictMono (eRc.strictMono hab))).symm
      intro k
      exact Finset.mem_image.mpr ⟨eRc k, Finset.orderEmbOfFin_mem R.1ᶜ hRc k, rfl⟩
    have h2 : ⇑(S2.orderEmbOfFin hS2) = fun k => eC (T2.orderEmbOfFin hT2 k) := by
      apply (Finset.orderEmbOfFin_unique hS2 _
        (fun a b hab => eC.strictMono ((T2.orderEmbOfFin hT2).strictMono hab))).symm
      intro k
      have hk := Finset.orderEmbOfFin_mem T2 hT2 k
      simp only [T2, Finset.mem_filter, Finset.mem_univ, true_and] at hk
      exact hk
    exact (congrFun h2 l).symm.trans (congrFun h1 l)
  have hlt_S1c : (S1ᶜ.filter (fun x => x < eU (eRc l))).card = (T2.orderEmbOfFin hT2 l).1 := by
    rw [← heC_eq]
    exact card_lt_in_finset S1ᶜ hcomp (T2.orderEmbOfFin hT2 l)
  have hlt_S1 : (S1.filter (fun x => x < eU (eRc l))).card = (R.1.filter (fun k => k < eRc l)).card := by
    have himg : (R.1.filter (fun k => k < eRc l)).image eU = S1.filter (fun x => x < eU (eRc l)) := by
      ext x
      simp only [S1, Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨k, ⟨hkR, hklt⟩, rfl⟩
        exact ⟨⟨k, hkR, rfl⟩, eU.strictMono hklt⟩
      · rintro ⟨⟨k, hkR, rfl⟩, hxlt⟩
        exact ⟨k, ⟨hkR, eU.lt_iff_lt.mp hxlt⟩, rfl⟩
    rw [← himg, Finset.card_image_of_injective _ eU.injective]
  have hlt_totN := card_lt_split S1 (eU (eRc l))
  have hlt_totM := card_lt_split R.1 (eRc l)
  have hlt_Rc : (R.1ᶜ.filter (fun k => k < eRc l)).card = l.1 :=
    card_lt_in_finset R.1ᶜ hRc l
  change (T2.orderEmbOfFin hT2 l).1 - l.1 + 1 = lam.1 (eRc l)
  have heU_val : (eU (eRc l)).1 = lam.1 (eRc l) - 1 + (eRc l).1 :=
    orderEmbOfFin_incToCardSubset hs lam (eRc l)
  have hlam := lam.2.2 (eRc l)
  omega

private def validSplit {m : ℕ} (j : ℕ) (lam mu : Fin m → ℕ) (s : ℕ) : Prop :=
  s ≤ m ∧
  (∀ (h1 : 0 < s) (h2 : s ≤ m), mu ⟨s - 1, by omega⟩ ≤ j) ∧
  (∀ (h1 : 0 < s) (h2 : s < m),
    mu ⟨s - 1, by omega⟩ ≤ lam ⟨s, h2⟩ ∧ lam ⟨s - 1, by omega⟩ ≤ mu ⟨s, h2⟩)

private instance decValidSplit {m : ℕ} (j : ℕ) (lam mu : Fin m → ℕ) (s : ℕ) :
    Decidable (validSplit j lam mu s) := by
  unfold validSplit
  infer_instance

private def splitIdx {m j : ℕ} (lam : IncSeq m j) (mu : IncSeq m (j + 1)) : ℕ :=
  ((Finset.range (m + 1)).filter (validSplit j lam.1 mu.1)).max' (by
    refine ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩⟩
    refine ⟨Nat.zero_le m, fun h _ => by omega, fun h _ => by omega⟩)

private lemma splitIdx_valid {m j : ℕ} (lam : IncSeq m j) (mu : IncSeq m (j + 1)) :
    validSplit j lam.1 mu.1 (splitIdx lam mu) :=
  (Finset.mem_filter.mp (Finset.max'_mem _ _)).2

private lemma splitIdx_ge {m j : ℕ} (lam : IncSeq m j) (mu : IncSeq m (j + 1)) {s : ℕ}
    (hs : validSplit j lam.1 mu.1 s) : s ≤ splitIdx lam mu :=
  Finset.le_max' _ s (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := hs.1; omega), hs⟩)

private def headSwap {m j : ℕ} (P : IncSeq m j × IncSeq m (j + 1)) :
    IncSeq m j × IncSeq m (j + 1) :=
  let lam := P.1
  let mu := P.2
  let s := splitIdx lam mu
  have hs := splitIdx_valid lam mu
  have hs_le : s ≤ m := hs.1
  let lam' : IncSeq m j := ⟨fun k => if k.1 < s then mu.1 k else lam.1 k, by
    constructor
    · intro a b hab
      dsimp only
      split_ifs with ha hb hb
      · exact mu.2.1 hab
      · have hspos : 0 < s := by omega
        have hslt : s < m := by omega
        have h1 : mu.1 a ≤ mu.1 ⟨s - 1, by omega⟩ := mu.2.1 (by change a.1 ≤ s - 1; omega)
        have h2 : mu.1 ⟨s - 1, by omega⟩ ≤ lam.1 ⟨s, hslt⟩ := (hs.2.2 hspos hslt).1
        have h3 : lam.1 ⟨s, hslt⟩ ≤ lam.1 b := lam.2.1 (by change s ≤ b.1; omega)
        omega
      · exfalso; have : a.1 ≤ b.1 := hab; omega
      · exact lam.2.1 hab
    · intro k
      dsimp only
      split_ifs with hk
      · have hspos : 0 < s := by omega
        have hle : mu.1 k ≤ mu.1 ⟨s - 1, by omega⟩ := mu.2.1 (by change k.1 ≤ s - 1; omega)
        have hj : mu.1 ⟨s - 1, by omega⟩ ≤ j := hs.2.1 hspos hs_le
        exact ⟨(mu.2.2 k).1, le_trans hle hj⟩
      · exact lam.2.2 k⟩
  let mu' : IncSeq m (j + 1) := ⟨fun k => if k.1 < s then lam.1 k else mu.1 k, by
    constructor
    · intro a b hab
      dsimp only
      split_ifs with ha hb hb
      · exact lam.2.1 hab
      · have hspos : 0 < s := by omega
        have hslt : s < m := by omega
        have h1 : lam.1 a ≤ lam.1 ⟨s - 1, by omega⟩ := lam.2.1 (by change a.1 ≤ s - 1; omega)
        have h2 : lam.1 ⟨s - 1, by omega⟩ ≤ mu.1 ⟨s, hslt⟩ := (hs.2.2 hspos hslt).2
        have h3 : mu.1 ⟨s, hslt⟩ ≤ mu.1 b := mu.2.1 (by change s ≤ b.1; omega)
        omega
      · exfalso; have : a.1 ≤ b.1 := hab; omega
      · exact mu.2.1 hab
    · intro k
      dsimp only
      split_ifs with hk
      · exact ⟨(lam.2.2 k).1, le_trans (lam.2.2 k).2 (Nat.le_succ j)⟩
      · exact mu.2.2 k⟩
  (lam', mu')

private lemma splitIdx_headSwap {m j : ℕ} (P : IncSeq m j × IncSeq m (j + 1)) :
    splitIdx (headSwap P).1 (headSwap P).2 = splitIdx P.1 P.2 := by
  have hs := splitIdx_valid P.1 P.2
  have hs_le : splitIdx P.1 P.2 ≤ m := hs.1
  apply le_antisymm
  · by_contra hgt
    push Not at hgt
    set r := splitIdx (headSwap P).1 (headSwap P).2
    have hr : validSplit j (headSwap P).1.1 (headSwap P).2.1 r := splitIdx_valid _ _
    have hvalid_orig : validSplit j P.1.1 P.2.1 r := by
      refine ⟨hr.1, ?_, ?_⟩
      · intro hrpos hrle
        have h1 := hr.2.1 hrpos hrle
        have hnotlt : ¬ (r - 1 < splitIdx P.1 P.2) := by omega
        simpa [headSwap, hnotlt] using h1
      · intro hrpos hrlt
        have h1 := hr.2.2 hrpos hrlt
        have hnot1 : ¬ (r - 1 < splitIdx P.1 P.2) := by omega
        have hnot2 : ¬ (r < splitIdx P.1 P.2) := by omega
        simpa [headSwap, hnot1, hnot2] using h1
    have hle := splitIdx_ge P.1 P.2 hvalid_orig
    omega
  · apply splitIdx_ge
    refine ⟨hs_le, ?_, ?_⟩
    · intro hspos hsle
      have hlt : splitIdx P.1 P.2 - 1 < splitIdx P.1 P.2 := by omega
      have hsm : splitIdx P.1 P.2 - 1 < m := by omega
      change (if splitIdx P.1 P.2 - 1 < splitIdx P.1 P.2 then P.1.1 ⟨splitIdx P.1 P.2 - 1, hsm⟩
        else P.2.1 ⟨splitIdx P.1 P.2 - 1, hsm⟩) ≤ j
      simp only [hlt, ↓reduceIte]
      exact (P.1.2.2 ⟨splitIdx P.1 P.2 - 1, hsm⟩).2
    · intro hspos hslt
      have hlt : splitIdx P.1 P.2 - 1 < splitIdx P.1 P.2 := by omega
      have hnot : ¬ (splitIdx P.1 P.2 < splitIdx P.1 P.2) := Nat.lt_irrefl _
      have hsm : splitIdx P.1 P.2 - 1 < m := by omega
      change (if splitIdx P.1 P.2 - 1 < splitIdx P.1 P.2 then P.1.1 ⟨splitIdx P.1 P.2 - 1, hsm⟩
          else P.2.1 ⟨splitIdx P.1 P.2 - 1, hsm⟩) ≤
          (if splitIdx P.1 P.2 < splitIdx P.1 P.2 then P.2.1 ⟨splitIdx P.1 P.2, hslt⟩
          else P.1.1 ⟨splitIdx P.1 P.2, hslt⟩) ∧
        (if splitIdx P.1 P.2 - 1 < splitIdx P.1 P.2 then P.2.1 ⟨splitIdx P.1 P.2 - 1, hsm⟩
          else P.1.1 ⟨splitIdx P.1 P.2 - 1, hsm⟩) ≤
          (if splitIdx P.1 P.2 < splitIdx P.1 P.2 then P.1.1 ⟨splitIdx P.1 P.2, hslt⟩
          else P.2.1 ⟨splitIdx P.1 P.2, hslt⟩)
      simp only [hlt, hnot, ↓reduceIte]
      have hle_fin : (⟨splitIdx P.1 P.2 - 1, hsm⟩ : Fin m) ≤ ⟨splitIdx P.1 P.2, hslt⟩ := by
        change splitIdx P.1 P.2 - 1 ≤ splitIdx P.1 P.2; omega
      exact ⟨P.1.2.1 hle_fin, P.2.2.1 hle_fin⟩

private lemma headSwap_invol {m j : ℕ} (P : IncSeq m j × IncSeq m (j + 1)) :
    headSwap (headSwap P) = P := by
  have hs := splitIdx_headSwap P
  apply Prod.ext
  · apply Subtype.ext
    funext k
    change (if k.1 < splitIdx (headSwap P).1 (headSwap P).2
      then (headSwap P).2.1 k else (headSwap P).1.1 k) = P.1.1 k
    rw [hs]
    simp only [headSwap]
    split_ifs <;> rfl
  · apply Subtype.ext
    funext k
    change (if k.1 < splitIdx (headSwap P).1 (headSwap P).2
      then (headSwap P).1.1 k else (headSwap P).2.1 k) = P.2.1 k
    rw [hs]
    simp only [headSwap]
    split_ifs <;> rfl

private lemma headSwap_le_after_split {m j : ℕ} (lam : IncSeq m j) (mu : IncSeq m (j + 1))
    (k : Fin m) (hk : splitIdx lam mu ≤ k.1) : lam.1 k ≤ mu.1 k := by
  by_contra hgt
  push Not at hgt
  let bad := Finset.univ.filter (fun i : Fin m => mu.1 i < lam.1 i)
  have hne : bad.Nonempty := ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hgt⟩⟩
  let r := bad.max' hne
  have hr_mem : r ∈ bad := Finset.max'_mem bad hne
  have hr_lt : mu.1 r < lam.1 r := (Finset.mem_filter.mp hr_mem).2
  have hkr : k ≤ r := Finset.le_max' bad k (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hgt⟩)
  have hr_m : r.1 < m := r.2
  have hvalid : validSplit j lam.1 mu.1 (r.1 + 1) := by
    refine ⟨by omega, ?_, ?_⟩
    · intro _ _
      have hlam : lam.1 r ≤ j := (lam.2.2 r).2
      have hfin : (⟨r.1 + 1 - 1, by omega⟩ : Fin m) = r := Fin.ext (by simp)
      rw [hfin]
      omega
    · intro _ hrlt
      have hfin : (⟨r.1 + 1 - 1, by omega⟩ : Fin m) = r := Fin.ext (by simp)
      rw [hfin]
      have hnext_not_bad : ¬ (mu.1 ⟨r.1 + 1, hrlt⟩ < lam.1 ⟨r.1 + 1, hrlt⟩) := by
        intro hbad
        have hle := Finset.le_max' bad ⟨r.1 + 1, hrlt⟩
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbad⟩)
        change r.1 + 1 ≤ r.1 at hle
        omega
      have hlam_mono : lam.1 r ≤ lam.1 ⟨r.1 + 1, hrlt⟩ :=
        lam.2.1 (by change r.1 ≤ r.1 + 1; omega)
      omega
  have hle := splitIdx_ge lam mu hvalid
  have hkr' : k.1 ≤ r.1 := hkr
  omega

private lemma descending_take_sum_ge_finset {L : List ℕ} (hdesc : descendingList L)
    (k : ℕ) (hk : k ≤ L.length) (S : Finset (Fin L.length)) (hS : S.card = k) :
    ∑ i ∈ S, L[i.1] ≤ (L.take k).sum := by
  let I : Finset (Fin L.length) := Finset.univ.filter (fun i => i.1 < k)
  have hI_card : I.card = k := by
    have hbij : I.image Fin.val = Finset.range k := by
      ext a
      simp only [I, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact hi
      · intro ha; exact ⟨⟨a, lt_of_lt_of_le ha hk⟩, ha, rfl⟩
    rw [← Finset.card_range k, ← hbij, Finset.card_image_of_injective _ Fin.val_injective]
  have hI_sum : ∑ i ∈ I, L[i.1] = (L.take k).sum := by
    have htake : L.take k = List.ofFn (fun i : Fin k => L[i.1]'(lt_of_lt_of_le i.2 hk)) := by
      apply List.ext_getElem
      · simp [hk]
      · intro a h1 h2
        simp
    rw [htake, List.sum_ofFn]
    refine Finset.sum_bij (fun (i : Fin L.length) (hi : i ∈ I) => (⟨i.1, (Finset.mem_filter.mp hi).2⟩ : Fin k)) ?_ ?_ ?_ ?_
    · intro i _; exact Finset.mem_univ _
    · intro a _ b _ hab
      exact Fin.ext (by simpa using congrArg Fin.val hab)
    · intro j _
      exact ⟨⟨j.1, lt_of_lt_of_le j.2 hk⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, rfl⟩
    · intro i _; rfl
  rw [← hI_sum]
  rcases eq_or_lt_of_le hk with rfl | hkl
  · have hIuniv : I = Finset.univ := by
      ext i; simp [I]
    have hSuniv : S = Finset.univ :=
      Finset.eq_univ_of_card S (by rw [hS, Fintype.card_fin])
    rw [hIuniv, hSuniv]
  · have hS_split : ∑ i ∈ S, L[i.1] = ∑ i ∈ S ∩ I, L[i.1] + ∑ i ∈ S \ I, L[i.1] := by
      rw [add_comm, ← Finset.sum_union (Finset.disjoint_sdiff_inter S I), Finset.sdiff_union_inter]
    have hI_split : ∑ i ∈ I, L[i.1] = ∑ i ∈ S ∩ I, L[i.1] + ∑ i ∈ I \ S, L[i.1] := by
      rw [Finset.inter_comm S I, add_comm, ← Finset.sum_union (Finset.disjoint_sdiff_inter I S),
        Finset.sdiff_union_inter]
    rw [hS_split, hI_split]
    apply Nat.add_le_add_left
    have hcard_diff : (S \ I).card = (I \ S).card := by
      have h1 := Finset.card_sdiff_add_card_inter S I
      have h2 := Finset.card_sdiff_add_card_inter I S
      rw [Finset.inter_comm I S] at h2
      omega
    have hle1 : ∑ i ∈ S \ I, L[i.1] ≤ (S \ I).card * L[k] := by
      calc ∑ i ∈ S \ I, L[i.1]
          ≤ ∑ _i ∈ S \ I, L[k] := by
            apply Finset.sum_le_sum
            intro i hi
            have hnotI : ¬ (i.1 < k) := by
              have h := (Finset.mem_sdiff.mp hi).2
              simpa [I] using h
            exact pairwise_getElem_of_descending hdesc hkl i.2 (by omega)
        _ = (S \ I).card * L[k] := by simp
    have hle2 : (I \ S).card * L[k] ≤ ∑ i ∈ I \ S, L[i.1] := by
      calc (I \ S).card * L[k]
          = ∑ _i ∈ I \ S, L[k] := by simp
        _ ≤ ∑ i ∈ I \ S, L[i.1] := by
            apply Finset.sum_le_sum
            intro i hi
            have hinI : i.1 < k := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hi).1).2
            exact pairwise_getElem_of_descending hdesc i.2 hkl (le_of_lt hinI)
    rw [hcard_diff] at hle1
    exact le_trans hle1 hle2

private lemma descending_take_sum_eq_finset {L : List ℕ} (k : ℕ) (hk : k ≤ L.length) :
    ∃ S : Finset (Fin L.length), S.card = k ∧ ∑ i ∈ S, L[i.1] = (L.take k).sum := by
  let I : Finset (Fin L.length) := Finset.univ.filter (fun i => i.1 < k)
  refine ⟨I, ?_, ?_⟩
  · have hbij : I.image Fin.val = Finset.range k := by
      ext a
      simp only [I, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact hi
      · intro ha; exact ⟨⟨a, lt_of_lt_of_le ha hk⟩, ha, rfl⟩
    rw [← Finset.card_range k, ← hbij, Finset.card_image_of_injective _ Fin.val_injective]
  · have htake : L.take k = List.ofFn (fun i : Fin k => L[i.1]'(lt_of_lt_of_le i.2 hk)) := by
      apply List.ext_getElem
      · simp [hk]
      · intro a h1 h2; simp
    rw [htake, List.sum_ofFn]
    refine Finset.sum_bij (fun (i : Fin L.length) (hi : i ∈ I) => (⟨i.1, (Finset.mem_filter.mp hi).2⟩ : Fin k)) ?_ ?_ ?_ ?_
    · intro i _; exact Finset.mem_univ _
    · intro a _ b _ hab
      exact Fin.ext (by simpa using congrArg Fin.val hab)
    · intro j _
      exact ⟨⟨j.1, lt_of_lt_of_le j.2 hk⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, rfl⟩
    · intro i _; rfl

private lemma perm_list_sum_equiv {L1 L2 : List ℕ} (hperm : List.Perm L1 L2) :
    ∃ e : Fin L1.length ≃ Fin L2.length, ∀ i, L2[(e i).1] = L1[i.1] := by
  induction hperm with
  | nil => exact ⟨Equiv.refl _, fun i => Fin.elim0 i⟩
  | @cons x l1 l2 _ ih =>
    rcases ih with ⟨e, he⟩
    let e' : Fin (x :: l1).length ≃ Fin (x :: l2).length :=
      { toFun := fun i =>
          if h0 : i.1 = 0 then ⟨0, Nat.zero_lt_succ _⟩
          else ⟨(e ⟨i.1 - 1, by have := i.2; simp at this; omega⟩).1 + 1, by
            simp⟩
        invFun := fun j =>
          if h0 : j.1 = 0 then ⟨0, Nat.zero_lt_succ _⟩
          else ⟨(e.symm ⟨j.1 - 1, by have := j.2; simp at this; omega⟩).1 + 1, by
            simp⟩
        left_inv := fun ⟨v, hv⟩ => by
          cases v with
          | zero => apply Fin.ext; simp
          | succ w =>
            apply Fin.ext
            simp only [Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel]
            have hw : w < l1.length := by simp at hv; omega
            have h1 : e.symm (e ⟨w, hw⟩) = ⟨w, hw⟩ := e.symm_apply_apply ⟨w, hw⟩
            exact congrArg (fun z : Fin l1.length => z.1 + 1) h1
        right_inv := fun ⟨v, hv⟩ => by
          cases v with
          | zero => apply Fin.ext; simp
          | succ w =>
            apply Fin.ext
            simp only [Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel]
            have hw : w < l2.length := by simp at hv; omega
            have h1 : e (e.symm ⟨w, hw⟩) = ⟨w, hw⟩ := e.apply_symm_apply ⟨w, hw⟩
            exact congrArg (fun z : Fin l2.length => z.1 + 1) h1 }
    refine ⟨e', fun ⟨v, hv⟩ => ?_⟩
    cases v with
    | zero => simp [e']
    | succ w =>
      simp only [e', List.getElem_cons_succ]
      exact he ⟨w, by simp at hv; omega⟩
  | @swap x y l =>
    let e' : Fin (y :: x :: l).length ≃ Fin (x :: y :: l).length :=
      { toFun := fun i =>
          if h0 : i.1 = 0 then ⟨1, by simp⟩
          else if h1 : i.1 = 1 then ⟨0, by simp⟩
          else ⟨i.1, i.2⟩
        invFun := fun i =>
          if h0 : i.1 = 0 then ⟨1, by simp⟩
          else if h1 : i.1 = 1 then ⟨0, by simp⟩
          else ⟨i.1, i.2⟩
        left_inv := fun i => by
          apply Fin.ext
          by_cases h0 : i.1 = 0
          · simp [h0]
          · by_cases h1 : i.1 = 1
            · simp [h1]
            · simp [h0, h1]
        right_inv := fun i => by
          apply Fin.ext
          by_cases h0 : i.1 = 0
          · simp [h0]
          · by_cases h1 : i.1 = 1
            · simp [h1]
            · simp [h0, h1] }
    refine ⟨e', fun i => ?_⟩
    rcases i with ⟨v, hv⟩
    cases v with
    | zero => simp [e']
    | succ w =>
      cases w with
      | zero => simp [e']
      | succ u => simp [e']
  | @trans l1 l2 l3 _ _ ih1 ih2 =>
    rcases ih1 with ⟨e1, he1⟩
    rcases ih2 with ⟨e2, he2⟩
    refine ⟨e1.trans e2, fun i => ?_⟩
    exact (he2 (e1 i)).trans (he1 i)

private lemma getElem_ofFn_append {m : ℕ} (f1 f2 : Fin m → ℕ)
    (idx : Fin (List.ofFn f1 ++ List.ofFn f2).length) :
    Sum.elim f1 f2 (finSumFinEquiv.symm (finCongr (by simp) idx)) =
      (List.ofFn f1 ++ List.ofFn f2)[idx.1] := by
  rcases idx with ⟨v, hv⟩
  by_cases hvm : v < m
  · have hsum : (finSumFinEquiv.symm (finCongr (by simp) ⟨v, hv⟩) : Fin m ⊕ Fin m) =
        Sum.inl ⟨v, hvm⟩ := by
      apply finSumFinEquiv.injective
      simp
    rw [hsum, Sum.elim_inl, List.getElem_append_left (by simp [hvm])]
    simp
  · have hvm' : v - m < m := by
      simp only [List.length_append, List.length_ofFn] at hv; omega
    have hsum : (finSumFinEquiv.symm (finCongr (by simp) ⟨v, hv⟩) : Fin m ⊕ Fin m) =
        Sum.inr ⟨v - m, hvm'⟩ := by
      apply finSumFinEquiv.injective
      simp only [Equiv.apply_symm_apply, finSumFinEquiv_apply_right, Fin.natAdd_mk]
      apply Fin.ext; simp; omega
    rw [hsum, Sum.elim_inr, List.getElem_append_right (by simp; omega)]
    simp

private lemma pair_dominance {m : ℕ} (src1 src2 img1 img2 : Fin m → ℕ)
    (hpair : ∀ k : Fin m,
      (img1 k + img2 k = src1 k + src2 k) ∧
      ((img1 k = src1 k ∧ img2 k = src2 k) ∨
        (src1 k ≤ img1 k ∧ src2 k ≤ img1 k)))
    (srcList imgList : List ℕ)
    (hsrc : List.Perm srcList (List.ofFn src1 ++ List.ofFn src2))
    (himg : List.Perm imgList (List.ofFn img1 ++ List.ofFn img2))
    (_hsrc_desc : descendingList srcList)
    (himg_desc : descendingList imgList)
    (k : ℕ) :
    (srcList.take k).sum ≤ (imgList.take k).sum := by
  have hlen_src : srcList.length = m + m := by
    rw [hsrc.length_eq, List.length_append, List.length_ofFn, List.length_ofFn]
  have hlen_img : imgList.length = m + m := by
    rw [himg.length_eq, List.length_append, List.length_ofFn, List.length_ofFn]
  by_cases hk : k ≤ m + m
  · have hk_src : k ≤ srcList.length := by omega
    have hk_img : k ≤ imgList.length := by omega
    rcases descending_take_sum_eq_finset k hk_src with ⟨S0, hS0_card, hS0_sum⟩
    let fnSrc : Fin m ⊕ Fin m → ℕ := Sum.elim src1 src2
    let fnImg : Fin m ⊕ Fin m → ℕ := Sum.elim img1 img2
    rcases perm_list_sum_equiv hsrc with ⟨e1Src, he1Src⟩
    rcases perm_list_sum_equiv himg with ⟨e1Img, he1Img⟩
    let eSrc : Fin srcList.length ≃ (Fin m ⊕ Fin m) :=
      e1Src.trans ((finCongr (by simp)).trans finSumFinEquiv.symm)
    let eImg : Fin imgList.length ≃ (Fin m ⊕ Fin m) :=
      e1Img.trans ((finCongr (by simp)).trans finSumFinEquiv.symm)
    have heSrc : ∀ i, fnSrc (eSrc i) = srcList[i.1] := fun i => by
      simp only [eSrc, Equiv.trans_apply, fnSrc]
      rw [getElem_ofFn_append src1 src2 (e1Src i), he1Src i]
    have heImg : ∀ i, fnImg (eImg i) = imgList[i.1] := fun i => by
      simp only [eImg, Equiv.trans_apply, fnImg]
      rw [getElem_ofFn_append img1 img2 (e1Img i), he1Img i]
    let S : Finset (Fin m ⊕ Fin m) := S0.map eSrc.toEmbedding
    have hS_card : S.card = k := by rw [Finset.card_map, hS0_card]
    have hS_sum : ∑ x ∈ S, fnSrc x = (srcList.take k).sum := by
      rw [← hS0_sum, Finset.sum_map]
      exact Finset.sum_congr rfl (fun i _ => heSrc i)
    let pairSet (a : Fin m) : Finset (Fin m ⊕ Fin m) :=
      if Sum.inl a ∈ S ∧ Sum.inr a ∈ S then {Sum.inl a, Sum.inr a}
      else if Sum.inl a ∈ S ∨ Sum.inr a ∈ S then
        if (img1 a = src1 a ∧ img2 a = src2 a) then
          if Sum.inl a ∈ S then {Sum.inl a} else {Sum.inr a}
        else {Sum.inl a}
      else ∅
    let T : Finset (Fin m ⊕ Fin m) := Finset.univ.biUnion pairSet
    have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin m)) pairSet := by
      intro a _ b _ hab
      rw [Function.onFun, Finset.disjoint_left]
      intro x hxa hxb
      have hfst : ∀ c : Fin m, x ∈ pairSet c → x = Sum.inl c ∨ x = Sum.inr c := by
        intro c hc
        dsimp [pairSet] at hc
        split_ifs at hc <;> simp at hc <;> tauto
      rcases hfst a hxa with rfl | rfl <;> rcases hfst b hxb with h | h <;> simp at h
      · exact hab h
      · exact hab h
    have hS_biUnion : S = Finset.univ.biUnion (fun a : Fin m =>
        S.filter (fun x => x = Sum.inl a ∨ x = Sum.inr a)) := by
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
      cases x with
      | inl a => constructor <;> [intro hx; rintro ⟨_, hx, _⟩] <;> [exact ⟨a, hx, Or.inl rfl⟩; exact hx]
      | inr a => constructor <;> [intro hx; rintro ⟨_, hx, _⟩] <;> [exact ⟨a, hx, Or.inr rfl⟩; exact hx]
    have hdisjS : Set.PairwiseDisjoint (Finset.univ : Finset (Fin m))
        (fun a : Fin m => S.filter (fun x => x = Sum.inl a ∨ x = Sum.inr a)) := by
      intro a _ b _ hab
      rw [Function.onFun, Finset.disjoint_left]
      intro x hxa hxb
      simp only [Finset.mem_filter] at hxa hxb
      rcases hxa.2 with rfl | rfl <;> rcases hxb.2 with h | h <;> simp at h
      · exact hab h
      · exact hab h
    have hfilt_eq : ∀ a : Fin m, S.filter (fun x => x = Sum.inl a ∨ x = Sum.inr a) =
        if Sum.inl a ∈ S ∧ Sum.inr a ∈ S then {Sum.inl a, Sum.inr a}
        else if Sum.inl a ∈ S then {Sum.inl a}
        else if Sum.inr a ∈ S then {Sum.inr a}
        else ∅ := by
      intro a
      ext x
      split_ifs with h1 h2 h3
      · simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨_, h⟩; exact h
        · rintro (rfl | rfl); exact ⟨h1.1, Or.inl rfl⟩; exact ⟨h1.2, Or.inr rfl⟩
      · simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨hx, rfl | rfl⟩; rfl; exact absurd ⟨h2, hx⟩ h1
        · rintro rfl; exact ⟨h2, Or.inl rfl⟩
      · simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨hx, rfl | rfl⟩; exact absurd hx h2; rfl
        · rintro rfl; exact ⟨h3, Or.inr rfl⟩
      · simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        rintro hx (rfl | rfl); exact h2 hx; exact h3 hx
    have hT_card : T.card = k := by
      rw [← hS_card, hS_biUnion, Finset.card_biUnion hdisj, Finset.card_biUnion hdisjS]
      apply Finset.sum_congr rfl
      intro a _
      rw [hfilt_eq a]
      dsimp [pairSet]
      by_cases h1 : Sum.inl a ∈ S <;> by_cases h2 : Sum.inr a ∈ S <;> simp [h1, h2]
      all_goals split_ifs <;> rfl
    have hT_sum : ∑ x ∈ S, fnSrc x ≤ ∑ x ∈ T, fnImg x := by
      rw [hS_biUnion, Finset.sum_biUnion hdisjS, Finset.sum_biUnion hdisj]
      apply Finset.sum_le_sum
      intro a _
      rw [hfilt_eq a]
      dsimp [pairSet]
      have hp := hpair a
      by_cases h1 : Sum.inl a ∈ S <;> by_cases h2 : Sum.inr a ∈ S
      · simp [h1, h2, fnSrc, fnImg, hp.1]
      · simp only [h1, h2, and_false, ↓reduceIte, true_or, Finset.sum_singleton, fnSrc, fnImg,
          Sum.elim_inl]
        split_ifs with heq
        · simp [heq.1]
        · rcases hp.2 with hsame | hdom
          · exact absurd hsame heq
          · simp [hdom.1]
      · simp only [h1, h2, false_and, ↓reduceIte, or_true, Finset.sum_singleton, fnSrc, fnImg,
          Sum.elim_inr]
        split_ifs with heq
        · simp [heq.2]
        · rcases hp.2 with hsame | hdom
          · exact absurd hsame heq
          · simp [hdom.2]
      · simp [h1, h2]
    let T0 : Finset (Fin imgList.length) := T.map eImg.symm.toEmbedding
    have hT0_card : T0.card = k := by rw [Finset.card_map, hT_card]
    have hT0_sum : ∑ i ∈ T0, imgList[i.1] = ∑ x ∈ T, fnImg x := by
      rw [Finset.sum_map]
      apply Finset.sum_congr rfl
      intro x _
      have := heImg (eImg.symm x)
      simpa using this.symm
    have hle_img := descending_take_sum_ge_finset himg_desc k hk_img T0 hT0_card
    omega
  · rw [List.take_of_length_le (by omega : srcList.length ≤ k),
      List.take_of_length_le (by omega : imgList.length ≤ k)]
    rw [hsrc.sum_eq, himg.sum_eq, List.sum_append, List.sum_append,
      List.sum_ofFn, List.sum_ofFn, List.sum_ofFn, List.sum_ofFn]
    have hsum_eq : ∑ a : Fin m, (src1 a + src2 a) = ∑ a : Fin m, (img1 a + img2 a) :=
      Finset.sum_congr rfl (fun a _ => (hpair a).1.symm)
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum_eq
    omega

private lemma ofFn_coe_multiset {m : ℕ} (f : Fin m → ℕ) :
    ((List.ofFn f : List ℕ) : Multiset ℕ) = Finset.univ.val.map f := by
  have h : List.ofFn f = (List.finRange m).map f := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2; simp
  rw [h, ← Multiset.map_coe]
  rfl

private lemma perm_partition_ofFn {m n p : ℕ} (R : CardSubset m n) (hRc : R.1ᶜ.card = p)
    (g : Fin m → ℕ) :
    List.Perm (List.ofFn (fun i : Fin n => g (R.1.orderEmbOfFin R.2 i)) ++
        List.ofFn (fun l : Fin p => g (R.1ᶜ.orderEmbOfFin hRc l)))
      (List.ofFn g) := by
  rw [← Multiset.coe_eq_coe, ← Multiset.coe_add, ofFn_coe_multiset, ofFn_coe_multiset,
    ofFn_coe_multiset]
  have h1 : (Finset.univ.val.map (fun i : Fin n => g (R.1.orderEmbOfFin R.2 i))) =
      R.1.val.map g := by
    have hRimg : R.1 = Finset.univ.image (R.1.orderEmbOfFin R.2) := by
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      rw [← Set.mem_range, Finset.range_orderEmbOfFin, Finset.mem_coe]
    conv_rhs => rw [hRimg]
    rw [Finset.image_val_of_injOn (fun a _ b _ hab => (R.1.orderEmbOfFin R.2).injective hab),
      Multiset.map_map]
    rfl
  have h2 : (Finset.univ.val.map (fun l : Fin p => g (R.1ᶜ.orderEmbOfFin hRc l))) =
      R.1ᶜ.val.map g := by
    have hRcimg : R.1ᶜ = Finset.univ.image (R.1ᶜ.orderEmbOfFin hRc) := by
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      rw [← Set.mem_range, Finset.range_orderEmbOfFin, Finset.mem_coe]
    conv_rhs => rw [hRcimg]
    rw [Finset.image_val_of_injOn (fun a _ b _ hab => (R.1ᶜ.orderEmbOfFin hRc).injective hab),
      Multiset.map_map]
    rfl
  have hunion_val : R.1.val + R.1ᶜ.val = Finset.univ.val := by
    have hdu : R.1.disjUnion R.1ᶜ disjoint_compl_right = Finset.univ := by
      rw [Finset.disjUnion_eq_union, Finset.union_compl]
    exact congrArg Finset.val hdu
  rw [h1, h2, ← Multiset.map_add, hunion_val]

theorem wishpool_solution : wishpool_target_prop := by
  intro n p j w hn hp hj _hw1 _hw2
  let SrcType := {t : List ℕ × List ℕ × List ℕ //
    boundedPart n (p + j) t.1 ∧
    boundedPart p j t.2.1 ∧
    boundedPart (n + p) (j + 1) t.2.2 ∧
    (t.1 ++ t.2.1 ++ t.2.2).sum = w}
  let DstType := {t : List ℕ × List ℕ × List ℕ //
    boundedPart n (p + j + 1) t.1 ∧
    boundedPart p (j + 1) t.2.1 ∧
    boundedPart (n + p) j t.2.2 ∧
    (t.1 ++ t.2.1 ++ t.2.2).sum = w}
  let srcToTuple : (BoundedPartType n (p + j) × BoundedPartType p j × BoundedPartType (n + p) (j + 1)) ≃
      (IncSeq (n + p) j × IncSeq (n + p) (j + 1)) × CardSubset (n + p) n :=
    { toFun := fun ⟨t1, t2, t3⟩ =>
        let lr := (pairEquivIncRel n p j hj).symm (bpToInc t1, bpToInc t2)
        ((lr.1, bpToInc t3), lr.2)
      invFun := fun ⟨⟨lam, mu⟩, R⟩ =>
        let ab := pairEquivIncRel n p j hj (lam, R)
        (incToBp ab.1, incToBp ab.2, incToBp mu)
      left_inv := fun ⟨t1, t2, t3⟩ => by
        dsimp only
        rw [Prod.mk.eta, Equiv.apply_symm_apply]
        exact Prod.ext (incToBp_bpToInc t1)
          (Prod.ext (incToBp_bpToInc t2) (incToBp_bpToInc t3))
      right_inv := fun ⟨⟨lam, mu⟩, R⟩ => by
        dsimp only
        rw [bpToInc_incToBp, bpToInc_incToBp, bpToInc_incToBp, Prod.mk.eta, Equiv.symm_apply_apply] }
  let dstToTuple : (BoundedPartType n (p + j + 1) × BoundedPartType p (j + 1) × BoundedPartType (n + p) j) ≃
      (IncSeq (n + p) j × IncSeq (n + p) (j + 1)) × CardSubset (n + p) n :=
    { toFun := fun ⟨u1, u2, u3⟩ =>
        let mr := (pairEquivIncRel n p (j + 1) (Nat.succ_pos j)).symm (bpToInc u1, bpToInc u2)
        ((bpToInc u3, mr.1), mr.2)
      invFun := fun ⟨⟨lam', mu'⟩, R⟩ =>
        let ab := pairEquivIncRel n p (j + 1) (Nat.succ_pos j) (mu', R)
        (incToBp ab.1, incToBp ab.2, incToBp lam')
      left_inv := fun ⟨u1, u2, u3⟩ => by
        dsimp only
        rw [Prod.mk.eta, Equiv.apply_symm_apply]
        exact Prod.ext (incToBp_bpToInc u1)
          (Prod.ext (incToBp_bpToInc u2) (incToBp_bpToInc u3))
      right_inv := fun ⟨⟨lam', mu'⟩, R⟩ => by
        dsimp only
        rw [bpToInc_incToBp, bpToInc_incToBp, bpToInc_incToBp, Prod.mk.eta, Equiv.symm_apply_apply] }
  let swapEquiv : (IncSeq (n + p) j × IncSeq (n + p) (j + 1)) × CardSubset (n + p) n ≃
      (IncSeq (n + p) j × IncSeq (n + p) (j + 1)) × CardSubset (n + p) n :=
    { toFun := fun ⟨P, R⟩ => (headSwap P, R)
      invFun := fun ⟨P, R⟩ => (headSwap P, R)
      left_inv := fun ⟨P, R⟩ => by simp [headSwap_invol]
      right_inv := fun ⟨P, R⟩ => by simp [headSwap_invol] }
  let fullEquiv := srcToTuple.trans (swapEquiv.trans dstToTuple.symm)
  have hshift_fn : ∀ (R : CardSubset (n + p) n), ∃ d : Fin (n + p) → ℕ,
      (∀ i : Fin n, d (R.1.orderEmbOfFin R.2 i) = (R.1.orderEmbOfFin R.2 i).1 - i.1) ∧
      (∀ l : Fin p, d (R.1ᶜ.orderEmbOfFin (by rw [Finset.card_compl, Fintype.card_fin, R.2]; omega) l) = 0) := by
    intro R
    let d : Fin (n + p) → ℕ := fun k => if k ∈ R.1 then (R.1ᶜ.filter (fun x => x < k)).card else 0
    refine ⟨d, ?_, ?_⟩
    · intro i
      have hmem : R.1.orderEmbOfFin R.2 i ∈ R.1 := Finset.orderEmbOfFin_mem R.1 R.2 i
      simp only [d, hmem, ↓reduceIte]
      have hlt_R : (R.1.filter (fun x => x < R.1.orderEmbOfFin R.2 i)).card = i.1 :=
        card_lt_in_finset R.1 R.2 i
      have hlt_tot := card_lt_split R.1 (R.1.orderEmbOfFin R.2 i)
      omega
    · intro l
      have hRc : R.1ᶜ.card = p := by rw [Finset.card_compl, Fintype.card_fin, R.2]; omega
      have hmem : R.1ᶜ.orderEmbOfFin hRc l ∉ R.1 :=
        Finset.mem_compl.mp (Finset.orderEmbOfFin_mem R.1ᶜ hRc l)
      simp [d, hmem]
  have hweight_and_dom : ∀ t : BoundedPartType n (p + j) × BoundedPartType p j × BoundedPartType (n + p) (j + 1),
      let u := fullEquiv t
      (u.1.1 ++ u.2.1.1 ++ u.2.2.1).sum = (t.1.1 ++ t.2.1.1 ++ t.2.2.1).sum ∧
      ∃ srcS imgS : List ℕ,
        List.Perm (t.1.1 ++ t.2.1.1 ++ t.2.2.1) srcS ∧
        List.Perm (u.1.1 ++ u.2.1.1 ++ u.2.2.1) imgS ∧
        descendingList srcS ∧ descendingList imgS ∧
        ∀ k : ℕ, 1 ≤ k → (srcS.take k).sum ≤ (imgS.take k).sum := by
    intro t
    rcases t with ⟨t1, t2, t3⟩
    let tpl := srcToTuple (t1, t2, t3)
    let lam := tpl.1.1
    let mu := tpl.1.2
    let R := tpl.2
    have hRc : R.1ᶜ.card = p := by rw [Finset.card_compl, Fintype.card_fin, R.2]; omega
    rcases hshift_fn R with ⟨d, hdR, hdRc⟩
    let P' := headSwap (lam, mu)
    let lam' := P'.1
    let mu' := P'.2
    have ht_eq : (t1, t2, t3) = srcToTuple.symm ((lam, mu), R) :=
      (srcToTuple.left_inv (t1, t2, t3)).symm
    have ht1 : t1 = incToBp (pairEquivIncRel n p j hj (lam, R)).1 :=
      congrArg Prod.fst ht_eq
    have ht2 : t2 = incToBp (pairEquivIncRel n p j hj (lam, R)).2 :=
      congrArg (fun x => x.2.1) ht_eq
    have ht3 : t3 = incToBp mu :=
      congrArg (fun x => x.2.2) ht_eq
    let u := fullEquiv (t1, t2, t3)
    have hu1 : u.1 = incToBp (pairEquivIncRel n p (j + 1) (Nat.succ_pos j) (mu', R)).1 := rfl
    have hu2 : u.2.1 = incToBp (pairEquivIncRel n p (j + 1) (Nat.succ_pos j) (mu', R)).2 := rfl
    have hu3 : u.2.2 = incToBp lam' := rfl
    have hperm_src : List.Perm (t1.1 ++ t2.1 ++ t3.1)
        (List.ofFn (fun k : Fin (n + p) => lam.1 k + d k) ++ List.ofFn mu.1) := by
      rw [ht1, ht2, ht3]
      have h1 : List.Perm (incToBp (pairEquivIncRel n p j hj (lam, R)).1).1
          (List.ofFn (fun i : Fin n => lam.1 (R.1.orderEmbOfFin R.2 i) + d (R.1.orderEmbOfFin R.2 i))) := by
        have hp1 := incToBp_perm (pairEquivIncRel n p j hj (lam, R)).1
        convert hp1 using 2
        funext i
        rw [pairEquivIncRel_fst hj lam R i, hdR i]
      have h2 : List.Perm (incToBp (pairEquivIncRel n p j hj (lam, R)).2).1
          (List.ofFn (fun l : Fin p => lam.1 (R.1ᶜ.orderEmbOfFin hRc l) + d (R.1ᶜ.orderEmbOfFin hRc l))) := by
        have hp2 := incToBp_perm (pairEquivIncRel n p j hj (lam, R)).2
        convert hp2 using 2
        funext l
        rw [pairEquivIncRel_snd hj lam R l, hdRc l, Nat.add_zero]
      have h12 : List.Perm ((incToBp (pairEquivIncRel n p j hj (lam, R)).1).1 ++
          (incToBp (pairEquivIncRel n p j hj (lam, R)).2).1)
          (List.ofFn (fun k : Fin (n + p) => lam.1 k + d k)) :=
        (h1.append h2).trans (perm_partition_ofFn R hRc (fun k => lam.1 k + d k))
      exact h12.append (incToBp_perm mu)
    have hperm_img : List.Perm (u.1.1 ++ u.2.1.1 ++ u.2.2.1)
        (List.ofFn (fun k : Fin (n + p) => mu'.1 k + d k) ++ List.ofFn lam'.1) := by
      rw [hu1, hu2, hu3]
      have h1 : List.Perm (incToBp (pairEquivIncRel n p (j + 1) (Nat.succ_pos j) (mu', R)).1).1
          (List.ofFn (fun i : Fin n => mu'.1 (R.1.orderEmbOfFin R.2 i) + d (R.1.orderEmbOfFin R.2 i))) := by
        have hp1 := incToBp_perm (pairEquivIncRel n p (j + 1) (Nat.succ_pos j) (mu', R)).1
        convert hp1 using 2
        funext i
        rw [pairEquivIncRel_fst (Nat.succ_pos j) mu' R i, hdR i]
      have h2 : List.Perm (incToBp (pairEquivIncRel n p (j + 1) (Nat.succ_pos j) (mu', R)).2).1
          (List.ofFn (fun l : Fin p => mu'.1 (R.1ᶜ.orderEmbOfFin hRc l) + d (R.1ᶜ.orderEmbOfFin hRc l))) := by
        have hp2 := incToBp_perm (pairEquivIncRel n p (j + 1) (Nat.succ_pos j) (mu', R)).2
        convert hp2 using 2
        funext l
        rw [pairEquivIncRel_snd (Nat.succ_pos j) mu' R l, hdRc l, Nat.add_zero]
      have h12 : List.Perm ((incToBp (pairEquivIncRel n p (j + 1) (Nat.succ_pos j) (mu', R)).1).1 ++
          (incToBp (pairEquivIncRel n p (j + 1) (Nat.succ_pos j) (mu', R)).2).1)
          (List.ofFn (fun k : Fin (n + p) => mu'.1 k + d k)) :=
        (h1.append h2).trans (perm_partition_ofFn R hRc (fun k => mu'.1 k + d k))
      exact h12.append (incToBp_perm lam')
    have hpair_prop : ∀ k : Fin (n + p),
        ((mu'.1 k + d k) + lam'.1 k = (lam.1 k + d k) + mu.1 k) ∧
        (((mu'.1 k + d k) = (lam.1 k + d k) ∧ lam'.1 k = mu.1 k) ∨
          ((lam.1 k + d k) ≤ (mu'.1 k + d k) ∧ mu.1 k ≤ (mu'.1 k + d k))) := by
      intro k
      by_cases hk : k.1 < splitIdx lam mu
      · have hl' : lam'.1 k = mu.1 k := by simp [lam', P', headSwap, hk]
        have hm' : mu'.1 k = lam.1 k := by simp [mu', P', headSwap, hk]
        rw [hl', hm']
        exact ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
      · have hl' : lam'.1 k = lam.1 k := by simp [lam', P', headSwap, hk]
        have hm' : mu'.1 k = mu.1 k := by simp [mu', P', headSwap, hk]
        have hle : lam.1 k ≤ mu.1 k := headSwap_le_after_split lam mu k (by omega)
        rw [hl', hm']
        exact ⟨by omega, Or.inr ⟨by omega, by omega⟩⟩
    have hsum : (u.1.1 ++ u.2.1.1 ++ u.2.2.1).sum = (t1.1 ++ t2.1 ++ t3.1).sum := by
      rw [hperm_src.sum_eq, hperm_img.sum_eq, List.sum_append, List.sum_append,
        List.sum_ofFn, List.sum_ofFn, List.sum_ofFn, List.sum_ofFn,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun k _ => (hpair_prop k).1)
    refine ⟨hsum, ?_⟩
    let srcS := (t1.1 ++ t2.1 ++ t3.1).mergeSort (fun a b => decide (b ≤ a))
    let imgS := (u.1.1 ++ u.2.1.1 ++ u.2.2.1).mergeSort (fun a b => decide (b ≤ a))
    have hsrc_perm : List.Perm (t1.1 ++ t2.1 ++ t3.1) srcS :=
      (List.mergeSort_perm _ _).symm
    have himg_perm : List.Perm (u.1.1 ++ u.2.1.1 ++ u.2.2.1) imgS :=
      (List.mergeSort_perm _ _).symm
    have hsrc_desc : descendingList srcS := by
      have hp := List.pairwise_mergeSort (le := fun a b : ℕ => decide (b ≤ a))
        (by intro a b c hab hbc; simp only [decide_eq_true_eq] at hab hbc ⊢; exact le_trans hbc hab)
        (by intro a b; simp [le_total])
        (t1.1 ++ t2.1 ++ t3.1)
      exact hp.imp (fun h => of_decide_eq_true h)
    have himg_desc : descendingList imgS := by
      have hp := List.pairwise_mergeSort (le := fun a b : ℕ => decide (b ≤ a))
        (by intro a b c hab hbc; simp only [decide_eq_true_eq] at hab hbc ⊢; exact le_trans hbc hab)
        (by intro a b; simp [le_total])
        (u.1.1 ++ u.2.1.1 ++ u.2.2.1)
      exact hp.imp (fun h => of_decide_eq_true h)
    refine ⟨srcS, imgS, hsrc_perm, himg_perm, hsrc_desc, himg_desc, ?_⟩
    intro k _
    exact pair_dominance (fun a => lam.1 a + d a) mu.1 (fun a => mu'.1 a + d a) lam'.1
      hpair_prop srcS imgS (hsrc_perm.symm.trans hperm_src) (himg_perm.symm.trans hperm_img)
      hsrc_desc himg_desc k
  let f : SrcType → DstType := fun x =>
    let t : BoundedPartType n (p + j) × BoundedPartType p j × BoundedPartType (n + p) (j + 1) :=
      (⟨x.1.1, x.2.1⟩, ⟨x.1.2.1, x.2.2.1⟩, ⟨x.1.2.2, x.2.2.2.1⟩)
    let u := fullEquiv t
    ⟨(u.1.1, u.2.1.1, u.2.2.1), u.1.2, u.2.1.2, u.2.2.2, by
      have hw := (hweight_and_dom t).1
      rw [hw]
      exact x.2.2.2.2⟩
  let g : DstType → SrcType := fun y =>
    let u : BoundedPartType n (p + j + 1) × BoundedPartType p (j + 1) × BoundedPartType (n + p) j :=
      (⟨y.1.1, y.2.1⟩, ⟨y.1.2.1, y.2.2.1⟩, ⟨y.1.2.2, y.2.2.2.1⟩)
    let t := fullEquiv.symm u
    ⟨(t.1.1, t.2.1.1, t.2.2.1), t.1.2, t.2.1.2, t.2.2.2, by
      have hw := (hweight_and_dom t).1
      have hfu : fullEquiv t = u := fullEquiv.apply_symm_apply u
      rw [hfu] at hw
      rw [← hw]
      exact y.2.2.2.2⟩
  refine ⟨f, ?_, ?_⟩
  · refine Function.bijective_iff_has_inverse.mpr ⟨g, ?_, ?_⟩
    · intro x
      apply Subtype.ext
      have h := fullEquiv.symm_apply_apply
        (⟨x.1.1, x.2.1⟩, ⟨x.1.2.1, x.2.2.1⟩, ⟨x.1.2.2, x.2.2.2.1⟩)
      exact Prod.ext (congrArg (fun z => z.1.1) h)
        (Prod.ext (congrArg (fun z => z.2.1.1) h) (congrArg (fun z => z.2.2.1) h))
    · intro y
      apply Subtype.ext
      have h := fullEquiv.apply_symm_apply
        (⟨y.1.1, y.2.1⟩, ⟨y.1.2.1, y.2.2.1⟩, ⟨y.1.2.2, y.2.2.2.1⟩)
      exact Prod.ext (congrArg (fun z => z.1.1) h)
        (Prod.ext (congrArg (fun z => z.2.1.1) h) (congrArg (fun z => z.2.2.1) h))
  · intro x
    exact (hweight_and_dom (⟨x.1.1, x.2.1⟩, ⟨x.1.2.1, x.2.2.1⟩, ⟨x.1.2.2, x.2.2.2.1⟩)).2
