module

public import ReedPartition.Basic

@[expose] public section

namespace ReedPartition.Substitution

open SpecGate Basic Finset
open scoped BigOperators

variable {V I : Type*} [DecidableEq I] [Fintype I]

def sizes (c : V → I) (S : Finset V) (i : I) : ℕ := (fiber c S i).card

def mass {R : Type*} [Semiring R] (r : I → I → Prop) [DecidableRel r]
    (s t : I → R) : R := ∑ i, ∑ j, if r i j then s i * t j else 0

def selected {R : Type*} [Zero R] (w : I → R) (J : Finset I) (i : I) : R :=
  if i ∈ J then w i else 0

def maskCost {R : Type*} [Semiring R] (r : I → I → Prop) [DecidableRel r]
    (w : I → R) (J : Finset I) : R := mass r (selected w J) (selected w Jᶜ)

theorem group_sum (c : V → I) (S : Finset V) (g : I → ℕ) :
    (∑ x ∈ S, g (c x)) = ∑ i, sizes c S i * g i := by
  rw [← Finset.sum_fiberwise' S c g]
  simp [sizes, fiber]

theorem between_classes (r : I → I → Prop) [DecidableRel r] (c : V → I) (S U : Finset V) :
    between (fun x y => r (c x) (c y)) S U = mass r (sizes c S) (sizes c U) := by
  unfold between mass
  rw [group_sum c S (fun i => ∑ y ∈ U, if r i (c y) then 1 else 0)]
  apply sum_congr rfl
  intro i _
  rw [group_sum c U (fun j => if r i j then 1 else 0), mul_sum]
  apply sum_congr rfl
  intro j _
  by_cases h : r i j <;> simp [h]

variable [Fintype V] [LinearOrder V]

def internalCost (c : V → I) (S U : Finset V) : ℕ :=
  between (fun x y => c x = c y ∧ x < y) S U

omit [Fintype V] in
theorem forward_profile (T : Digraph I) [DecidableRel T.adj] (c : V → I) (S U : Finset V) :
    eBetween (filled T c) S U = mass T.adj (sizes c S) (sizes c U) + internalCost c S U := by
  rw [← between_classes]
  unfold internalCost between
  simp only [← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  by_cases h : c x = c y
  · simp [filled, h, T.irrefl]
  · simp [filled, h]

omit [Fintype I] [Fintype V] in
theorem missing_filled (T : Digraph I) (c : V → I) (x y : V) :
    Missing (filled T c) x y ↔ Missing T (c x) (c y) := by
  by_cases h : c x = c y
  · rcases lt_trichotomy x y with a | a | a <;> simp [Missing, filled, h, a, T.irrefl]
  · have h' : x ≠ y := fun he => h (congrArg c he)
    simp [Missing, filled, h, Ne.symm h, h']

omit [Fintype V] in
theorem holes_profile (T : Digraph I) [DecidableRel T.adj] (c : V → I) (S U : Finset V) :
    uBetween (filled T c) S U = mass (Missing T) (sizes c S) (sizes c U) := by
  rw [← between_classes]
  unfold uBetween between
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  by_cases h : Missing T (c x) (c y)
  · rw [ite_eq_left ((missing_filled T c x y).2 h), ite_eq_left h]
  · rw [ite_eq_right (fun hm => h ((missing_filled T c x y).1 hm)), ite_eq_right h]

omit [Fintype I] in
theorem sizes_compl_add (c : V → I) (S : Finset V) (i : I) :
    sizes c S i + sizes c Sᶜ i = sizes c univ i := by
  have hd : Disjoint (fiber c S i) (fiber c Sᶜ i) :=
    disjoint_left.mpr fun _ h h' => (mem_compl.mp (mem_filter.mp h').1) (mem_filter.mp h).1
  have he : fiber c S i ∪ fiber c Sᶜ i = fiber c univ i := by
    ext x
    by_cases h : x ∈ S <;> simp [fiber,h]
  simp only [sizes, ← card_union_of_disjoint hd, he]

omit [Fintype I] in
theorem internal_zero_iff (c : V → I) (S : Finset V) :
    internalCost c S Sᶜ = 0 ↔ IsSuffix c S := by
  change (∑ x ∈ S, ∑ y ∈ Sᶜ, if c x = c y ∧ x < y then (1 : ℕ) else 0) = 0 ↔ IsSuffix c S
  constructor
  · intro h x hx y he hxy
    by_contra hy
    have row := Finset.sum_eq_zero_iff.mp h x hx
    have pair := Finset.sum_eq_zero_iff.mp row y (Finset.mem_compl.mpr hy)
    simp [he,hxy] at pair
  · intro h
    apply Finset.sum_eq_zero
    intro x hx
    apply Finset.sum_eq_zero
    intro y hy
    exact ite_eq_right (fun hh => (mem_compl.mp hy) (h x hx y hh.1 hh.2))

omit [Fintype I] [Fintype V] in
theorem suffix_unique (c : V → I) {S U : Finset V} (hS : IsSuffix c S)
    (hU : IsSuffix c U) (he : SameProfile c S U) : S = U := by
  have sub {A B : Finset V} (ha : IsSuffix c A) (hb : IsSuffix c B) (hp : SameProfile c A B) :
      A ⊆ B := by
    intro x hx
    by_contra hn
    have hnot : ¬ fiber c B (c x) ⊆ fiber c A (c x) := by
      intro h
      have eq := Finset.eq_of_subset_of_card_le h (hp (c x)).le
      have mem : x ∈ fiber c B (c x) := eq.symm ▸ (mem_filter.mpr ⟨hx,rfl⟩ : x ∈ fiber c A (c x))
      exact hn (mem_filter.mp mem).1
    obtain ⟨y,hy,hy'⟩ := Finset.not_subset.mp hnot
    obtain ⟨hyB, hc⟩ := mem_filter.mp hy
    have hyA : y ∉ A := fun h => hy' (mem_filter.mpr ⟨h,hc⟩)
    rcases lt_trichotomy x y with h | h | h
    · exact hyA (ha x hx y hc.symm h)
    · exact hn (h.symm ▸ hyB)
    · exact hn (hb y hyB x hc h)
  exact Subset.antisymm (sub hS hU he) (sub hU hS fun i => (he i).symm)

omit [Fintype V] in
private theorem upper_piece (C : Finset V) (k : ℕ) (hk : k ≤ C.card) :
    ∃ B ⊆ C, B.card = k ∧ ∀ x ∈ B, ∀ y ∈ C, x < y → y ∈ B := by
  by_cases he : k = C.card
  · exact ⟨C,Subset.rfl,he.symm,fun _ _ _ hy _ => hy⟩
  have hn : C.Nonempty := card_pos.mp (by omega)
  let a := C.min' hn
  have ha : a ∈ C := C.min'_mem hn
  have hc := card_erase_of_mem ha
  obtain ⟨B,hB,hkB,hup⟩ := upper_piece (C.erase a) k (by omega)
  refine ⟨B,hB.trans (erase_subset _ _),hkB,?_⟩
  intro x hx y hy hxy
  have hmin := C.min'_le x ((erase_subset _ _) (hB hx))
  have hya : y ≠ a := ne_of_gt (lt_of_le_of_lt hmin hxy)
  exact hup x hx y (mem_erase.mpr ⟨hya, hy⟩) hxy
termination_by C.card
decreasing_by rw [card_erase_of_mem ha]; have := card_pos.mpr hn; omega

omit [Fintype I] in
theorem exists_suffix (c : V → I) (S : Finset V) :
    ∃ U, SameProfile c U S ∧ IsSuffix c U := by
  classical
  have h (i : I) : (fiber c S i).card ≤ (fiber c univ i).card :=
    card_le_card fun x hx => mem_filter.mpr ⟨mem_univ x,(mem_filter.mp hx).2⟩
  choose B hsub hcard hup using fun i => upper_piece _ _ (h i)
  let U := univ.filter (fun x => x ∈ B (c x))
  have hu (x : V) : x ∈ U ↔ x ∈ B (c x) := by simp [U]
  refine ⟨U,?_,?_⟩
  · intro i
    have he : fiber c U i = B i := by
      ext x
      constructor
      · intro hx
        obtain ⟨hxU, hi⟩ := mem_filter.mp hx
        simpa only [hi] using (hu x).mp hxU
      · intro hx
        have hi := (mem_filter.mp (hsub i hx)).2
        exact mem_filter.mpr ⟨(hu x).mpr (by simpa [hi] using hx), hi⟩
    rw [he,hcard]
  · intro x hx y hi hxy
    apply (hu y).mpr
    rw [← hi]
    exact hup _ _ ((hu x).mp hx) _ (mem_filter.mpr ⟨mem_univ _,hi.symm⟩) hxy

theorem lemma2_1 : Lemma2_1_SuffixStmt := by
  intro n k T d c _ S
  obtain ⟨U,hu,hs⟩ := exists_suffix c S
  refine ⟨U,hu,hs,?_⟩
  intro A ha
  have he : sizes c A = sizes c U := funext fun i => (ha i).trans (hu i).symm
  have he' : sizes c Aᶜ = sizes c Uᶜ := by
    funext i
    have h₁ := sizes_compl_add c A i
    have h₂ := sizes_compl_add c U i
    rw [he] at h₁
    omega
  have hz := (internal_zero_iff c U).2 hs
  refine ⟨?_,?_,?_⟩
  · simp only [uCut,holes_profile,he,he']
  · simp only [eCut,forward_profile,he,he',hz,add_zero]
    omega
  constructor
  · intro h
    simp only [eCut,forward_profile,he,he',hz,add_zero] at h
    have hh : internalCost c A Aᶜ = 0 := by omega
    exact suffix_unique c ((internal_zero_iff c A).mp hh) hs (fun i => congrFun he i)
  · rintro rfl
    rfl

omit [Fintype I] [LinearOrder V] in
theorem class_sizes (c : V → I) (J : Finset I) :
    sizes c (classUnion c J) = selected (sizes c univ) J := by
  funext i
  by_cases hi : i ∈ J
  · have h : fiber c (classUnion c J) i = fiber c univ i := by
      ext x
      by_cases hx : c x = i <;> simp [fiber,classUnion,hx,hi]
    simp [sizes,selected,hi,h]
  · have h : fiber c (classUnion c J) i = ∅ := by
      ext x
      by_cases hx : c x = i <;> simp [fiber,classUnion,hx,hi]
    simp [sizes,selected,hi,h]

@[simp] theorem class_compl (c : V → I) (J : Finset I) :
    (classUnion c J)ᶜ = classUnion c Jᶜ := by ext x; simp [classUnion]

theorem class_forward (T : Digraph I) [DecidableRel T.adj] (c : V → I) (J : Finset I) :
    eCut (filled T c) (classUnion c J) = maskCost T.adj (sizes c univ) J := by
  have hs : IsSuffix c (classUnion c J) := by
    intro x hx y h _
    simpa [classUnion, ← h] using hx
  rw [eCut,forward_profile,(internal_zero_iff _ _).2 hs,add_zero,class_compl,class_sizes,class_sizes]
  rfl

theorem class_holes (T : Digraph I) [DecidableRel T.adj] (c : V → I) (J : Finset I) :
    uCut (filled T c) (classUnion c J) = maskCost (Missing T) (sizes c univ) J := by
  rw [uCut,holes_profile,class_compl,class_sizes,class_sizes]
  rfl

/-- Two distinct coordinates of a finite product distribution. -/
theorem pair_expect {B : Type*} [Fintype B] (p : I → B → ℝ)
    (norm : ∀ k, ∑ x, p k x = 1) {i j : I} (hne : i ≠ j) (f g : B → ℝ) :
    ∑ b : I → B, (∏ k, p k (b k)) * f (b i) * g (b j) =
      (∑ x, p i x * f x) * ∑ x, p j x * g x := by
  classical
  let h (k : I) (x : B) := p k x * (if k = i then f x else 1) * (if k = j then g x else 1)
  calc
    _ = ∑ b : I → B, ∏ k, h k (b k) := by
      apply sum_congr rfl
      intro b _
      simp only [h, Finset.prod_mul_distrib, Fintype.prod_ite_eq']
    _ = ∏ k, ∑ x, h k x := (Fintype.prod_sum h).symm
    _ = ∏ k, ((if k = i then ∑ x, p i x * f x else 1) *
               (if k = j then ∑ x, p j x * g x else 1)) := by
      apply prod_congr rfl
      intro k _
      by_cases hi : k = i <;> by_cases hj : k = j <;> simp_all [h]
    _ = _ := by simp only [Finset.prod_mul_distrib, Fintype.prod_ite_eq']

def bitMask (b : I → Bool) : Finset I := univ.filter (fun i => b i = true)

theorem mask_expect (r : I → I → Prop) [DecidableRel r] (irr : ∀ i, ¬ r i i)
    (p : I → Bool → ℝ) (norm : ∀ k, ∑ x, p k x = 1) (w : I → ℝ) :
    ∑ b : I → Bool, (∏ k, p k (b k)) * maskCost r w (bitMask b) =
      mass r (fun i => p i true * w i) (fun i => p i false * w i) := by
  simp only [maskCost,mass,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  by_cases h : r i j
  · have hne : i ≠ j := fun he => irr j (he ▸ h)
    simp only [h, ite_true]
    have he := pair_expect p norm hne (fun b : Bool => if b = true then w i else 0)
      (fun b : Bool => if b = false then w j else 0)
    simpa [selected,bitMask,Fintype.sum_bool,mul_assoc] using he
  · simp [h]

omit [DecidableEq I] in
theorem cast_mass (r : I → I → Prop) [DecidableRel r] (a b : I → ℕ) :
    (mass (R := ℕ) r a b : ℝ) = mass r (fun i => (a i : ℝ)) (fun i => (b i : ℝ)) := by
  simp only [mass, Nat.cast_sum, Nat.cast_ite, Nat.cast_mul, Nat.cast_zero]

theorem cast_mask (r : I → I → Prop) [DecidableRel r] (w : I → ℕ) (J : Finset I) :
    (maskCost (R := ℕ) r w J : ℝ) = maskCost r (fun i => (w i : ℝ)) J := by
  simp only [maskCost, cast_mass]
  congr 1 <;> (funext i; by_cases hi : i ∈ J <;> simp [selected, hi])

/-- A proper vertex cut can put representatives of two different classes on opposite sides. -/
private theorem separated_labels {n k : ℕ} (c : Fin n → Fin k) (onto : Function.Surjective c)
    (hk : 2 ≤ k) {S : Finset (Fin n)} (hp : IsProperCut S) :
    ∃ x ∈ S, ∃ y ∈ Sᶜ, c x ≠ c y := by
  obtain ⟨x,hx⟩ := hp.1
  obtain ⟨y,hy⟩ := hp.2
  by_cases he : c x = c y
  · let i : Fin k := ⟨0, by omega⟩
    let j : Fin k := ⟨1, by omega⟩
    have hij : i ≠ j := fun h => by have := congrArg Fin.val h; simp [i,j] at this
    obtain ⟨l,hl⟩ : ∃ l, c x ≠ l := by
      by_cases hi : c x = i
      · exact ⟨j,by simpa [hi] using hij⟩
      · exact ⟨i,hi⟩
    obtain ⟨z,hz⟩ := onto l
    by_cases h : z ∈ S
    · exact ⟨z,h,y,hy,by simpa [hz,← he] using hl.symm⟩
    · exact ⟨x,hx,z,mem_compl.mpr h,by simpa [hz] using hl⟩
  · exact ⟨x,hx,y,hy,he⟩

/-- The mass identity keeps the external contribution exact, including for the
cut of a blowup in which the pivot locks two entire classes. -/
theorem sample_identity (T : Digraph I) [DecidableRel T.adj] (c : V → I) (S : Finset V)
    (onto : Function.Surjective c) (q : ℝ) :
    let s := sizes c S
    let t := sizes c Sᶜ
    let w := sizes c univ
    let p := fun i (b : Bool) => (if b then (s i : ℝ) else (t i : ℝ)) / w i
    (∑ b : I → Bool, (∏ i, p i (b i)) *
      ((maskCost (R := ℕ) T.adj w (bitMask b) : ℝ) - q * (maskCost (R := ℕ) (Missing T) w (bitMask b) : ℝ))) =
      (mass (R := ℕ) T.adj s t : ℝ) - q * (mass (R := ℕ) (Missing T) s t : ℝ) := by
  dsimp only
  let s := sizes c S
  let t := sizes c Sᶜ
  let w := sizes c univ
  let p (i : I) (b : Bool) : ℝ := (if b then (s i : ℝ) else t i) / w i
  have hw (i : I) : 0 < w i := by
    obtain ⟨x,hx⟩ := onto i
    exact card_pos.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,hx⟩⟩
  have nz (i : I) : (w i : ℝ) ≠ 0 := by exact_mod_cast (hw i).ne'
  have hp (i : I) : ∑ b, p i b = 1 := by
    have h : (s i : ℝ) + t i = w i := by exact_mod_cast sizes_compl_add c S i
    simp [p,← add_div,h,nz]
  have em (r : I → I → Prop) [DecidableRel r] (irr : ∀ i, ¬ r i i) :
      ∑ b : I → Bool, (∏ i, p i (b i)) * (maskCost (R := ℕ) r w (bitMask b) : ℝ) =
        (mass (R := ℕ) r s t : ℝ) := by
    simp_rw [cast_mask]
    rw [mask_expect r irr p hp,cast_mass]
    simp [p,nz]
  have h₁ := em T.adj T.irrefl
  have h₂ := em (Missing T) (fun _ h => h.1 rfl)
  change (∑ b : I → Bool, (∏ i, p i (b i)) * _) = _
  let W (b : I → Bool) := ∏ i, p i (b i)
  have mulW (b : I → Bool) (x : ℝ) : W b * (q*x) = q*(W b*x) := mul_left_comm _ _ _
  change (∑ b : I → Bool, W b * ((maskCost (R := ℕ) T.adj w (bitMask b) : ℝ) -
    q*(maskCost (R := ℕ) (Missing T) w (bitMask b) : ℝ))) = _
  simp_rw [mul_sub,mulW]
  rw [sum_sub_distrib,← mul_sum,h₁,h₂]

theorem lemma2_2 : Lemma2_2_SamplingStmt := by
  intro n k T d c onto _ q _
  let w := sizes c univ
  let E (J : Finset (Fin k)) : ℝ :=
    (maskCost (R := ℕ) T.adj w J : ℝ) - q * (maskCost (R := ℕ) (Missing T) w J : ℝ)
  have trivialCut (J : Finset (Fin k)) (hn : ¬ IsProperCut J) : E J = 0 := by
    have he : J = ∅ ∨ J = univ := by
      by_cases h : J.Nonempty
      · right
        have hc : ¬ Jᶜ.Nonempty := fun h' => hn ⟨h,h'⟩
        simpa using (Finset.not_nonempty_iff_eq_empty.mp hc)
      · exact Or.inl (Finset.not_nonempty_iff_eq_empty.mp h)
    rcases he with rfl | rfl <;> simp [E,maskCost,mass,selected]
  have bound (S : Finset (Fin n)) (hE : ∀ J, 0 ≤ E J)
      (strict : Prop) (hp : strict → IsProperCut S ∧ 2 ≤ k)
      (hpos : strict → ∀ J, IsProperCut J → 0 < E J) :
      q * (uCut (filled T c) S : ℝ) ≤ eCut (filled T c) S ∧
      (strict → q * (uCut (filled T c) S : ℝ) < eCut (filled T c) S) := by
    let s := sizes c S
    let t := sizes c Sᶜ
    let p (i : Fin k) (b : Bool) : ℝ := (if b then (s i : ℝ) else t i) / w i
    let term (b : Fin k → Bool) := (∏ i, p i (b i)) * E (bitMask b)
    have posw (i : Fin k) : 0 < w i := by
      obtain ⟨v,hv⟩ := onto i
      exact card_pos.mpr ⟨v,mem_filter.mpr ⟨mem_univ _,hv⟩⟩
    have nn (b : Fin k → Bool) : 0 ≤ term b := by
      apply mul_nonneg _ (hE _)
      apply prod_nonneg
      intro i _
      cases b i <;> exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have iden : (∑ b, term b) = (mass (R := ℕ) T.adj s t : ℝ) - q * (mass (R := ℕ) (Missing T) s t : ℝ) :=
      sample_identity T c S onto q
    have nn' := sum_nonneg (fun b (_ : b ∈ univ) => nn b)
    have forward := forward_profile T c S Sᶜ
    have hf : (eCut (filled T c) S : ℝ) = (mass (R := ℕ) T.adj s t : ℝ) + internalCost c S Sᶜ := by
      exact_mod_cast forward
    have hh : uCut (filled T c) S = mass (R := ℕ) (Missing T) s t := holes_profile T c S Sᶜ
    rw [hh,hf]
    have hcost : (0 : ℝ) ≤ internalCost c S Sᶜ := by positivity
    constructor
    · linarith
    · intro h
      obtain ⟨proper,hk⟩ := hp h
      obtain ⟨x,hx,y,hy,hxy⟩ := separated_labels c onto hk proper
      let b (i : Fin k) : Bool := decide (i ≠ c y ∧ 0 < s i)
      have sx : 0 < s (c x) := card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩
      have ty : 0 < t (c y) := card_pos.mpr ⟨y,mem_filter.mpr ⟨hy,rfl⟩⟩
      have hproper : IsProperCut (bitMask b) :=
        ⟨⟨c x,by simp [bitMask,b,hxy,sx]⟩,⟨c y,by simp [bitMask,b]⟩⟩
      have pp (i : Fin k) : 0 < p i (b i) := by
        apply div_pos _ (by exact_mod_cast posw i)
        by_cases hi : i = c y
        · subst i
          simpa [b] using (show (0 : ℝ) < t (c y) by exact_mod_cast ty)
        · by_cases hs : 0 < s i
          · simp [b,hi,hs]
          · have hadd : s i + t i = w i := sizes_compl_add c S i
            have hti : 0 < t i := by have := posw i; omega
            simpa [b,hi,hs] using (show (0 : ℝ) < t i by exact_mod_cast hti)
      have ht : 0 < term b := mul_pos (prod_pos (fun i _ => pp i)) (hpos h _ hproper)
      have hs := single_le_sum (f := term) (fun i _ => nn i) (mem_univ b)
      linarith
  constructor
  · intro H S
    apply (bound S (fun J => ?_) False False.elim False.elim).1
    simpa [E,sub_nonneg,class_holes,class_forward,w] using H J
  · intro hk H S hs
    have hstrict (J) (hj : IsProperCut J) : 0 < E J := by
      simpa [E,sub_pos,class_holes,class_forward,w] using H J hj
    have hweak J : 0 ≤ E J := by
      by_cases h : IsProperCut J
      · exact (hstrict J h).le
      · exact (trivialCut J h).ge
    exact (bound S hweak True (fun _ => ⟨hs,hk⟩) (fun _ => hstrict)).2 trivial

omit [DecidableEq I] [Fintype I] [Fintype V] in
theorem filled_threeFree (T : Digraph I) (c : V → I) (ht : IsThreeFree T) :
    IsThreeFree (filled T c) := by
  obtain ⟨anti,tri⟩ := ht
  constructor
  · rintro x y (h | ⟨e,h⟩) (k | ⟨e',k⟩)
    · exact anti _ _ h k
    · exact T.irrefl _ (e' ▸ h)
    · exact T.irrefl _ (e ▸ k)
    · exact (not_lt_of_gt h) k
  · intro x y z
    change (T.adj _ _ ∨ _ ∧ _) → (T.adj _ _ ∨ _ ∧ _) → ¬ (T.adj _ _ ∨ _ ∧ _)
    rcases eq_or_ne (c x) (c y) with h | h <;>
      rcases eq_or_ne (c y) (c z) with h' | h' <;>
      rcases eq_or_ne (c z) (c x) with h'' | h'' <;>
      simp_all [T.irrefl] <;> grind [IsOriented]

def stepAt {A : Type*} (f : A → A) (x : A) : ℕ → A
  | 0 => x
  | t + 1 => f (stepAt f x t)

omit [Fintype V] in
theorem filled_strong {k : ℕ} (T : Digraph (Fin k)) (c : V → Fin k)
    (onto : Function.Surjective c) (f : Fin k → Fin k)
    (arc : ∀ i, T.adj i (f i)) (visits : ∀ i j, ∃ t : Fin k, stepAt f i (t.val+1) = j) :
    IsStronglyConnected (filled T c) := by
  intro x y
  have path (n : ℕ) : ∀ v, c v = stepAt f (c x) (n+1) →
      Relation.ReflTransGen (filled T c).adj x v := by
    induction n with
    | zero =>
      intro v hv
      exact .single (Or.inl (by simpa [hv,stepAt] using arc (c x)))
    | succ n ih =>
      intro v hv
      obtain ⟨w,hw⟩ := onto (stepAt f (c x) (n+1))
      apply (ih w hw).tail
      exact Or.inl (by simpa [hw,hv,stepAt] using arc (stepAt f (c x) (n+1)))
  obtain ⟨t,ht⟩ := visits (c x) (c y)
  exact path t y ht.symm

theorem classUnion_proper (c : V → I) (onto : Function.Surjective c) {J : Finset I}
    (hj : IsProperCut J) : IsProperCut (classUnion c J) := by
  obtain ⟨i,hi⟩ := hj.1
  obtain ⟨j,hj'⟩ := hj.2
  obtain ⟨x,hx⟩ := onto i
  obtain ⟨y,hy⟩ := onto j
  exact ⟨⟨x,by simpa [classUnion,hx] using hi⟩,
         ⟨y,by simpa [classUnion,hy] using hj'⟩⟩

omit [Fintype I] [LinearOrder V] in
theorem onto_of_sizes {c : V → I} (h : ∀ i, 0 < sizes c univ i) :
    Function.Surjective c := by
  intro i
  obtain ⟨x,hx⟩ := card_pos.mp (h i)
  exact ⟨x,(mem_filter.mp hx).2⟩

theorem classOf_sizes {k : ℕ} (w : Fin k → ℕ) {n : ℕ} (h : (∑ i,w i) = n)
    (e : ((i : Fin k) × Fin (w i)) ≃ Fin n := finSigmaFinEquiv.trans (finCongr h)) :
    sizes (fun x => (e.symm x).1) univ = w := by
  funext i
  let C := fiber (fun x => (e.symm x).1) univ i
  let f : Fin (w i) → C := fun j => ⟨e ⟨i,j⟩,by simp [C,fiber]⟩
  have inj : Function.Injective f := by
    intro j l he
    have h' := e.injective (congrArg Subtype.val he)
    simpa using h'
  have sur : Function.Surjective f := by
    rintro ⟨x,hx⟩
    obtain ⟨⟨l,j⟩,rfl⟩ := e.surjective x
    have he : l = i := by simpa [C,fiber] using hx
    subst l
    exact ⟨j,rfl⟩
  simpa [sizes,C] using (Fintype.card_congr (Equiv.ofBijective f ⟨inj,sur⟩)).symm

/-- Deleting precisely the backward interfaces of a class order gives an
explicit feedback set. Within any retained interface the class rank increases. -/
theorem beta_le_maskOrder {n : ℕ} (T : Digraph I) [DecidableRel T.adj] (c : Fin n → I)
    (p : I → ℕ) (inj : Function.Injective p) :
    beta (filled T c) ≤ mass (fun i j => T.adj i j ∧ p j < p i)
      (sizes c univ) (sizes c univ) := by
  let r (x y : Fin n) := T.adj (c x) (c y) ∧ p (c y) < p (c x)
  let F : Finset (Fin n × Fin n) := univ.filter fun e => r e.1 e.2
  have hF : IsFeedbackSet (filled T c) F := by
    refine ⟨fun e he => Or.inl (mem_filter.mp he).2.1,?_⟩
    let key (x : Fin n) := p (c x) * n + x.val
    have rises {x y : Fin n} (he : (filled T c).adj x y ∧ (x,y) ∉ F) : key x < key y := by
      obtain ⟨h,hf⟩ := he
      rcases h with h | ⟨he,lt⟩
      · have hne : p (c x) ≠ p (c y) := fun h' => T.irrefl _ (inj h' ▸ h)
        have hle : p (c x) < p (c y) := by
          by_contra hb
          exact hf (mem_filter.mpr ⟨mem_univ _,h,lt_of_le_of_ne (le_of_not_gt hb) hne.symm⟩)
        have hm := Nat.mul_le_mul_right n (Nat.succ_le_iff.mpr hle)
        simp only [key,Nat.succ_mul] at *
        omega
      · simpa [key,he] using lt
    intro x h
    have inc {z v : Fin n} (h : Relation.TransGen
        (fun a b => (filled T c).adj a b ∧ (a,b) ∉ F) z v) : key z < key v := by
      induction h with
      | single a => exact rises a
      | tail _ a ih => exact ih.trans (rises a)
    exact (lt_irrefl _) (inc h)
  rw [Basic.beta_eq_minFeedbackArcSet,← between_classes]
  have hc : F.card = between r univ univ := by
    simp only [F, card_filter, Fintype.sum_prod_type, between]
  exact Nat.sInf_le ⟨F,hF,hc⟩

end ReedPartition.Substitution
