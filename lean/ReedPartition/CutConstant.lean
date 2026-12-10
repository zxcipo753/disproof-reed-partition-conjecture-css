module

public import ReedPartition.FiveClique
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Order.Filter.Finite

@[expose] public section

namespace ReedPartition.CutConstant

open SpecGate Basic Substitution Finset Filter
open scoped BigOperators Topology

variable {n : ℕ}

private theorem singleton_proper (hn : 2 ≤ n) (x : Fin n) : IsProperCut {x} := by
  refine ⟨⟨x,mem_singleton_self _⟩,card_pos.mp ?_⟩
  rw [card_compl, Fintype.card_fin, card_singleton]
  omega

/-- Extend arbitrary cut sums to the whole square by zero. -/
theorem between_univ {V : Type*} [Fintype V] [DecidableEq V] (r : V → V → Prop)
    [DecidableRel r] (S U : Finset V) :
    between r S U = ∑ x, ∑ y, if x ∈ S ∧ y ∈ U ∧ r x y then 1 else 0 := by
  have hs : univ.filter (fun x : V => x ∈ S) = S := by ext; simp
  have ht : univ.filter (fun x : V => x ∈ U) = U := by ext; simp
  unfold between
  conv_lhs => rw [← hs, ← ht]
  simp only [sum_filter]
  apply sum_congr rfl
  intro x _
  by_cases hx : x ∈ S
  · simp only [hx, true_and, ite_true, ite_and]
  · simp only [hx, false_and, ite_false, sum_const_zero]

/-- Count induced directed two-edge paths once by start and once by middle. -/
theorem css_cut (D : Digraph (Fin n)) [DecidableRel D.adj] (hn : 2 ≤ n) (hf : IsThreeFree D) :
    ∃ S, IsProperCut S ∧ eCut D S ≤ uCut D S := by
  classical
  let O (x : Fin n) := univ.filter (D.adj x)
  by_cases no : ∃ z, ¬ (O z).Nonempty
  · obtain ⟨z,hz⟩ := no
    have h (x : Fin n) : ¬ D.adj z x := fun ha => hz ⟨x,mem_filter.mpr ⟨mem_univ _,ha⟩⟩
    refine ⟨{z}, singleton_proper hn z, ?_⟩
    rw [eCut, eBetween, between, sum_singleton]
    simp [h]
  · push Not at no
    let P (x y z : Fin n) : ℕ := if D.adj x y ∧ D.adj y z ∧ Missing D x z then 1 else 0
    have start (x : Fin n) : eCut D (O x) = ∑ y, ∑ z, P x y z := by
      rw [eCut,eBetween,between_univ]
      apply sum_congr rfl
      intro y _
      apply sum_congr rfl
      intro z _
      have path : (D.adj x y ∧ ¬ D.adj x z ∧ D.adj y z) ↔
          (D.adj x y ∧ D.adj y z ∧ Missing D x z) := by
        constructor
        · rintro ⟨a,b,c⟩
          exact ⟨a,c,fun he => hf.1 _ _ a (he.symm ▸ c),b,hf.2 _ _ _ a c⟩
        · rintro ⟨a,b,c⟩
          exact ⟨a,c.2.1,b⟩
      simp only [P, O, mem_filter, mem_univ, true_and, mem_compl]
      by_cases h : D.adj x y ∧ ¬ D.adj x z ∧ D.adj y z
      · rw [ite_eq_left h, ite_eq_left (path.mp h)]
      · rw [ite_eq_right h, ite_eq_right (fun h' => h (path.mpr h'))]
    have middle (y : Fin n) : ∑ x, ∑ z, P x y z ≤ uCut D (O y) := by
      rw [uCut,uBetween,between_univ,sum_comm]
      apply sum_le_sum
      intro z _
      apply sum_le_sum
      intro x _
      by_cases h : D.adj x y ∧ D.adj y z ∧ Missing D x z
      · obtain ⟨a,b,c⟩ := h
        have d : Missing D z x := ⟨c.1.symm,c.2.2,c.2.1⟩
        simp [P,a,b,c,d,O,hf.1 _ _ a]
      · simp [P,h]
    have hs : ∑ x, eCut D (O x) ≤ ∑ x, uCut D (O x) := by
      simp_rw [start]
      rw [sum_comm]
      exact sum_le_sum fun i _ => middle i
    have ne : (univ : Finset (Fin n)).Nonempty := ⟨⟨0,by omega⟩,mem_univ _⟩
    obtain ⟨z,_,hz⟩ := exists_le_of_sum_le ne hs
    exact ⟨O z,⟨no z,⟨z,by simp [O,D.irrefl]⟩⟩,hz⟩

theorem ratio_le_directed {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) [DecidableRel D.adj] {S : Finset V} (hs : IsProperCut S)
    (eligible : 0 < uCut D S ∨ eCut D S = 0) :
    cutRatio D ≤ (eCut D S : ℝ) / uCut D S := by
  have he : 0 < uCut D S ∨ min (eCut D S) (eCut D Sᶜ) = 0 :=
    eligible.imp_right fun h => by simp [h]
  have hmem : ((min (eCut D S) (eCut D Sᶜ) : ℕ) / (uCut D S : ℝ)) ∈ finiteCutRatios D :=
    ⟨S,hs,he,rfl⟩
  apply (csInf_le (finiteRatios_bddBelow D) hmem).trans
  exact div_le_div_of_nonneg_right (by exact_mod_cast min_le_left (eCut D S) (eCut D Sᶜ))
    (Nat.cast_nonneg _)

theorem css_ratio (D : Digraph (Fin n)) [DecidableRel D.adj] (hn : 2 ≤ n) (hf : IsThreeFree D) :
    (finiteCutRatios D).Nonempty ∧ cutRatio D ≤ 1 := by
  obtain ⟨S,hs,h⟩ := css_cut D hn hf
  by_cases hz : uCut D S = 0
  · have he : eCut D S = 0 := Nat.eq_zero_of_le_zero (hz ▸ h)
    refine ⟨⟨0,S,hs,Or.inr (by simp [he]),by simp [he]⟩,?_⟩
    exact (ratio_le_directed D hs (Or.inr he)).trans (by simp [he])
  · have hp := Nat.pos_of_ne_zero hz
    refine ⟨⟨_,S,hs,Or.inl hp,rfl⟩,(ratio_le_directed D hs (Or.inl hp)).trans ?_⟩
    apply (div_le_iff₀ (by exact_mod_cast hp : (0:ℝ) < uCut D S)).mpr
    simpa using (show (eCut D S : ℝ) ≤ uCut D S by exact_mod_cast h)

theorem ratios_bddAbove : BddAbove threeFreeRatios := by
  refine ⟨1,?_⟩
  rintro _ ⟨n,hn,D,d,hf,rfl⟩
  let _ : DecidableRel D.adj := d
  exact (css_ratio D hn hf).2

private theorem ratios_nonempty : threeFreeRatios.Nonempty := by
  let D : Digraph (Fin 2) := ⟨fun _ _ => False,fun _ => id⟩
  let _ : DecidableRel D.adj := fun _ _ => isFalse id
  exact ⟨_,2,by decide,D,inferInstance,⟨by intro _ _ h; exact h.elim,
    by intro _ _ _ h; exact h.elim⟩,rfl⟩

theorem css_upper : cCut ≤ 1 := by
  unfold cCut
  apply csSup_le ratios_nonempty
  rintro _ ⟨n,hn,D,d,hf,rfl⟩
  let _ : DecidableRel D.adj := d
  exact (css_ratio D hn hf).2

theorem scaledMask {V : Type*} [Fintype V] [DecidableEq V] (r : V → V → Prop)
    [DecidableRel r] (w : ℕ) (J : Finset V) :
    maskCost r (fun _ => w) J = w^2 * between r J Jᶜ := by
  rw [between_univ]
  simp only [maskCost,mass,mul_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  by_cases hr : r i j <;> by_cases hi : i ∈ J <;> by_cases hj : j ∈ J <;>
    simp [hr,hi,hj,selected,pow_two]

/-- A strict obstruction on a finite base has a uniform positive excess. -/
private theorem positive_margin (D : Digraph (Fin n)) [DecidableRel D.adj] (hn : 2 ≤ n)
    {q : ℝ} (hq : 0 ≤ q) (hr : q < cutRatio D) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ J, IsProperCut J → δ ≤ (eCut D J : ℝ) - q*uCut D J := by
  classical
  let C := (univ : Finset (Finset (Fin n))).filter IsProperCut
  let f (J : Finset (Fin n)) : ℝ := (eCut D J : ℝ) - q*uCut D J
  have pos (J) (hp : IsProperCut J) : 0 < f J := by
    by_cases hz : uCut D J = 0
    · have he : 0 < eCut D J := by
        apply Nat.pos_of_ne_zero
        intro h
        have hc := ratio_le_directed D hp (Or.inr h)
        rw [hz] at hc
        simp at hc
        linarith
      simpa [f,hz] using (show (0 : ℝ) < eCut D J by exact_mod_cast he)
    · have hu := Nat.pos_of_ne_zero hz
      have hc := hr.trans_le (ratio_le_directed D hp (Or.inl hu))
      exact sub_pos.mpr ((lt_div_iff₀ (by exact_mod_cast hu : (0:ℝ) < uCut D J)).mp hc)
  have ne : C.Nonempty :=
    ⟨{⟨0,by omega⟩},mem_filter.mpr ⟨mem_univ _,singleton_proper hn _⟩⟩
  obtain ⟨J,hJ,hmin⟩ := exists_min_image C f ne
  exact ⟨f J,pos J (mem_filter.mp hJ).2,fun U hU => hmin U (mem_filter.mpr ⟨mem_univ _,hU⟩)⟩

/-- Absorbing the pivot into the left side changes no forward arc. -/
private theorem merge_pivot {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V)
    [DecidableRel D.adj] {z : V} {L R : Finset V}
    (hp : LockedPivot D z L R) :
    eCut D R = eBetween D R L ∧ uBetween D R L ≤ uCut D R := by
  obtain ⟨dis,hu,hin,_⟩ := hp
  have eq : Rᶜ = insert z L := by
    ext x
    have h := Finset.ext_iff.mp hu x
    have hd : x ∈ L → x ∉ R := fun h₁ h₂ => Finset.disjoint_left.mp dis h₁ h₂
    simp only [mem_compl,mem_insert,mem_union,mem_singleton] at *
    tauto
  have nz : z ∉ L := by
    intro h
    have h' : z ∈ ({z} : Finset V)ᶜ := hu ▸ mem_union_left R h
    exact (mem_compl.mp h') (mem_singleton_self z)
  constructor
  · rw [eCut,eq]
    unfold eBetween between
    apply sum_congr rfl
    intro x hx
    have hn : ¬ D.adj x z := fun h => disjoint_left.mp dis (hin x h) hx
    simp [sum_insert nz,hn]
  · rw [uCut,eq]
    unfold uBetween between
    apply sum_le_sum
    intro x _
    rw [sum_insert nz]
    omega

theorem blowup_transfer {μ : ℝ} (hμ : 0 ≤ μ) (ck : CKLSLockedPivotBound μ) :
    cCut ≤ 1 / (1+μ) := by
  classical
  let q : ℝ := 1 / (1+μ)
  have den : 0 < 1+μ := by linarith
  have qpos : 0 < q := one_div_pos.mpr den
  unfold cCut
  apply csSup_le ratios_nonempty
  rintro _ ⟨n,hn,D,d,hf,rfl⟩
  let _ : DecidableRel D.adj := d
  by_contra! bad
  obtain ⟨δ,hδ,margin⟩ := positive_margin D hn qpos.le bad
  obtain ⟨m,hm⟩ := exists_nat_gt (q*n/δ)
  have hmpos : 0 < m := by
    have hnn : 0 ≤ q*(n:ℝ)/δ := by positivity
    exact_mod_cast hnn.trans_lt hm
  let w := fun _ : Fin n => m
  let c := classOf w
  let G := filled D c
  have hw : sizes c univ = w := classOf_sizes w rfl finSigmaFinEquiv
  have sur : Function.Surjective c := onto_of_sizes (fun j => by rw [hw]; exact hmpos)
  have size : (∑ j, w j) = n*m := by simp [w]
  have hn' : 2 ≤ ∑ j,w j := by rw [size]; nlinarith
  have freeG : IsThreeFree G := filled_threeFree D c hf
  obtain ⟨z,L,R,hlock,hck⟩ := ck _ hn' G freeG
  have cut := merge_pivot G hlock
  have excess : (eCut G R : ℝ) - q*uCut G R ≤ q*(n*m : ℕ) := by
    have hmul : (eBetween G R L : ℝ) ≤ q*((uBetween G R L : ℝ)+(nonneighbors G z).card) := by
      change _ ≤ (1/(1+μ))*_
      rw [one_div,← div_eq_inv_mul]
      apply (le_div_iff₀ den).mpr
      linarith
    have hc : (nonneighbors G z).card ≤ n*m := by
      simpa [size] using (card_le_univ (nonneighbors G z))
    rw [cut.1]
    have hh : (uBetween G R L : ℝ) ≤ uCut G R := by exact_mod_cast cut.2
    have hc' : ((nonneighbors G z).card : ℝ) ≤ n*m := by exact_mod_cast hc
    push_cast
    nlinarith [mul_nonneg qpos.le (sub_nonneg.mpr hh),mul_nonneg qpos.le (sub_nonneg.mpr hc')]
  let i := c z
  have exN (J : Finset (Fin n)) (hp : IsProperCut J) : 0 < eCut D J := by
    have h := margin J hp
    have hh : 0 ≤ q*(uCut D J : ℝ) := by positivity
    exact_mod_cast (show (0:ℝ) < eCut D J by linarith)
  obtain ⟨a,ha⟩ : ∃ a, D.adj i a := by
    by_contra! no
    have h := exN {i} (singleton_proper hn i)
    rw [eCut, eBetween, between] at h
    simp [no] at h
  obtain ⟨b,hb⟩ : ∃ b, D.adj b i := by
    by_contra! no
    have h := exN {i}ᶜ (proper_compl (singleton_proper hn i))
    rw [eCut, eBetween, between, compl_compl] at h
    have hz : ∀ x ∈ ({i}ᶜ : Finset (Fin n)), (Finset.filter (fun y => D.adj x y) {i}).card = 0 := by
      intro x _
      simp [Finset.filter_singleton, no]
    simp [Finset.sum_eq_zero hz] at h
  let s := sizes c R
  let t := sizes c Rᶜ
  have ta : t a = 0 := by
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨hnx,he⟩ := mem_filter.mp hx
    exact mem_compl.mp hnx (hlock.2.2.2 x (Or.inl (he.symm ▸ ha)))
  have sb : s b = 0 := by
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨hr,he⟩ := mem_filter.mp hx
    exact disjoint_left.mp hlock.1 (hlock.2.2.1 x (Or.inl (he.symm ▸ hb))) hr
  let p (j : Fin n) (v : Bool) : ℝ := (if v then (s j : ℝ) else t j) / m
  let W (v : Fin n → Bool) : ℝ := ∏ j, p j (v j)
  have Wnon v : 0 ≤ W v := by
    apply prod_nonneg
    intro j _
    cases v j <;> exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have norm : (∑ v, W v) = 1 := by
    change (∑ v : Fin n → Bool, ∏ j, p j (v j)) = _
    rw [← Fintype.prod_sum]
    apply prod_eq_one
    intro j _
    have hj := sizes_compl_add c R j
    rw [hw] at hj
    have hh : (s j : ℝ) + t j = m := by exact_mod_cast hj
    simp [p,← add_div,hh,hmpos.ne']
  have hproper v (hW : W v ≠ 0) : IsProperCut (bitMask v) := by
    have hp' j : p j (v j) ≠ 0 := fun h => hW (prod_eq_zero (mem_univ j) h)
    have va : v a = true := by
      cases h : v a <;> first | rfl | exact False.elim ((hp' a) (by simp [p,h,ta]))
    have vb : v b = false := by
      cases h : v b <;> first | rfl | exact False.elim ((hp' b) (by simp [p,h,sb]))
    exact ⟨⟨a,by simp [bitMask,va]⟩,⟨b,by simp [bitMask,vb]⟩⟩
  let E (J : Finset (Fin n)) : ℝ := (maskCost (R := ℕ) D.adj w J : ℝ) - q*(maskCost (R := ℕ) (Missing D) w J : ℝ)
  have em : (∑ v, W v*E (bitMask v)) = (mass (R := ℕ) D.adj s t : ℝ) - q*(mass (R := ℕ) (Missing D) s t : ℝ) := by
    simpa only [hw] using sample_identity D c R sur q
  have lb : (m : ℝ)^2*δ ≤ ∑ v, W v*E (bitMask v) := by
    calc
      _ = ∑ v, W v*((m:ℝ)^2*δ) := by rw [← sum_mul,norm,one_mul]
      _ ≤ _ := by
        apply sum_le_sum
        intro v _
        by_cases h : W v = 0
        · simp [h]
        apply mul_le_mul_of_nonneg_left _ (Wnon v)
        have h' := margin (bitMask v) (hproper v h)
        unfold E
        simp only [w,scaledMask,Nat.cast_mul,Nat.cast_pow]
        change _ ≤ (m:ℝ)^2*eCut D (bitMask v) - q*((m:ℝ)^2*uCut D (bitMask v))
        nlinarith [mul_nonneg (sq_nonneg (m:ℝ)) (sub_nonneg.mpr h')]
  rw [em] at lb
  have fe := forward_profile D c R Rᶜ
  have ho := holes_profile D c R Rᶜ
  change eCut G R = mass D.adj s t + _ at fe
  change uCut G R = mass (Missing D) s t at ho
  rw [fe,ho] at excess
  push_cast at excess
  have x := (div_lt_iff₀ hδ).mp hm
  have mp : (0:ℝ) < m := by exact_mod_cast hmpos
  have hn0 : (0:ℝ) ≤ internalCost c R Rᶜ := by positivity
  nlinarith [mul_pos mp (sub_pos.mpr x)]


private def weights {R : Type*} [One R] (x y : R) : Fin 7 → R := ![1,1,x,x,y,1,1]

private theorem scale_mask {I : Type*} [DecidableEq I] [Fintype I] {R : Type*} [CommSemiring R]
    (r : I → I → Prop) [DecidableRel r] (w : I → R) (k : R) (J : Finset I) :
    maskCost r (fun i => k*w i) J = k^2*maskCost r w J := by
  simp only [maskCost,mass,mul_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  by_cases he : r i j <;> by_cases hi : i ∈ J <;> by_cases hj : j ∈ J <;>
    simp [he,hi,hj,selected]
  ring

private theorem normalized (a b c : ℕ) (ha : 0 < a) (r : Fin 7 → Fin 7 → Prop)
    [DecidableRel r] (J : Finset (Fin 7)) :
    (maskCost (R := ℕ) r (fiveWeights a b c) J : ℝ) =
      (a:ℝ)^2 * maskCost r (weights ((b:ℝ)/a) ((c:ℝ)/a)) J := by
  have hn : (a:ℝ) ≠ 0 := by exact_mod_cast ha.ne'
  have cancel (z : ℝ) : (a : ℝ) * (z / a) = z := by
    rw [mul_comm, div_mul_cancel₀ _ hn]
  have scaled : (fun i => (fiveWeights a b c i : ℝ)) =
      fun i => (a:ℝ)*weights ((b:ℝ)/a) ((c:ℝ)/a) i := by
    funext i
    fin_cases i <;> simp [fiveWeights, weights, cancel]
  rw [cast_mask, scaled, scale_mask]

private theorem radical :
    rStar^2 = (3+Real.sqrt 3)/18 ∧ 54*rStar^4-18*rStar^2+1 = 0 ∧
    51272/100000 < rStar ∧ rStar < 513/1000 ∧
    1538/1000 < 3*rStar ∧ 3*rStar < 1539/1000 ∧
    888/1000 < Real.sqrt 3*rStar ∧ Real.sqrt 3*rStar < 889/1000 := by
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  have hs0 := Real.sqrt_nonneg (3:ℝ)
  have hsL : 1732050/1000000 < Real.sqrt 3 := (sq_lt_sq₀ (by norm_num) hs0).mp (by linarith)
  have hsU : Real.sqrt 3 < 1732051/1000000 := (sq_lt_sq₀ hs0 (by norm_num)).mp (by linarith)
  have h := Real.sq_sqrt (show 0 ≤ (3+Real.sqrt 3)/18 by positivity)
  change rStar^2 = _ at h
  have r0 : 0 ≤ rStar := Real.sqrt_nonneg _
  have q : 54*rStar^4-18*rStar^2+1 = 0 := by
    have e := congrArg (fun x : ℝ => x^2) h
    nlinarith only [h,hs,e]
  refine ⟨h,q,(sq_lt_sq₀ (by norm_num) r0).mp (by linarith),
    (sq_lt_sq₀ r0 (by norm_num)).mp (by linarith),
    (sq_lt_sq₀ (by norm_num) (by positivity)).mp (by nlinarith),
    (sq_lt_sq₀ (by positivity) (by norm_num)).mp (by nlinarith),?_,?_⟩
  · apply (sq_lt_sq₀ (by norm_num) (mul_nonneg hs0 r0)).mp
    rw [mul_pow,hs]
    linarith
  · apply (sq_lt_sq₀ (mul_nonneg hs0 r0) (by norm_num)).mp
    rw [mul_pow,hs]
    linarith

private theorem four_masks (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    ∃ J : Finset (Fin 7), IsProperCut J ∧
      0 < maskCost (Missing fiveTemplate) (weights x y) J ∧
      maskCost fiveTemplate.adj (weights x y) J ≤
        rStar*maskCost (Missing fiveTemplate) (weights x y) J := by
  obtain ⟨_,quart,rl,_,_,_,_,_⟩ := radical
  let F := maskCost fiveTemplate.adj (weights x y)
  let H := maskCost (Missing fiveTemplate) (weights x y)
  have test (J : Finset (Fin 7)) (hp : IsProperCut J) (h : 0 < H J ∧ F J ≤ rStar*H J) :
      ∃ J : Finset (Fin 7), IsProperCut J ∧ 0 < H J ∧ F J ≤ rStar*H J := ⟨J,hp,h⟩
  change ∃ J : Finset (Fin 7), IsProperCut J ∧ 0 < H J ∧ F J ≤ rStar*H J
  have vals :
      F {0} = x ∧ H {0} = 2 ∧ F {4} = 2*y ∧ H {4} = 2*x*y ∧
      F {0,4} = x+y ∧ H {0,4} = 2+2*x*y ∧
      F {1,2,5} = 2*x+y ∧ H {1,2,5} = 4+x^2+x*y := by
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩ <;>
      norm_num [F,H,maskCost,mass,selected,weights,Fin.sum_univ_succ,FiveClique.template_entry,Missing]
    all_goals ring
  obtain ⟨f₀,h₀,f₄,h₄,fA,hA,fB,hB⟩ := vals
  by_cases h : x ≤ 1
  · apply test {0} (by decide)
    rw [f₀,h₀]
    constructor <;> linarith
  by_cases g : 1 ≤ rStar*x
  · apply test {4} (by decide)
    rw [f₄,h₄]
    exact ⟨by positivity,by nlinarith [mul_nonneg hy.le (sub_nonneg.mpr g)]⟩
  by_cases a : x+y ≤ rStar*(2+2*x*y)
  · apply test {0,4} (by decide)
    rw [fA,hA]
    exact ⟨by positivity,a⟩
  apply test {1,2,5} (by decide)
  rw [fB,hB]
  refine ⟨by positivity,?_⟩
  by_contra! b
  have r0 : 0 < rStar := by linarith
  have d₁ : 0 < 1-rStar*x := by linarith
  have d₂ : 0 < 2*rStar*x-1 := by nlinarith [mul_pos r0 (sub_pos.mpr (lt_of_not_ge h))]
  have lo : rStar*(x^2+4)-2*x < (1-rStar*x)*y := by nlinarith only [b]
  have hi : (2*rStar*x-1)*y < x-2*rStar := by nlinarith
  have cp : (2*rStar*x-1)*(rStar*(x^2+4)-2*x) < (1-rStar*x)*(x-2*rStar) := calc
    _ < (2*rStar*x-1)*((1-rStar*x)*y) := mul_lt_mul_of_pos_left lo d₂
    _ = (1-rStar*x)*((2*rStar*x-1)*y) := mul_left_comm _ _ _
    _ < _ := mul_lt_mul_of_pos_left hi d₁
  have eta : 0 < rStar*x-2+6*rStar^2 := by
    have square : (51272/100000:ℝ)^2 < rStar^2 :=
      (sq_lt_sq₀ (by norm_num) r0.le).2 rl
    nlinarith [mul_pos r0 (sub_pos.mpr (lt_of_not_ge h))]
  have pol : (2*rStar*x-1)*(rStar*(x^2+4)-2*x)-(1-rStar*x)*(x-2*rStar) =
      2*rStar*(x-3*rStar)^2*(rStar*x-2+6*rStar^2) := by
    linear_combination (x-2*rStar)*quart
  have nn := mul_nonneg (mul_nonneg (by linarith : 0 ≤ 2*rStar) (sq_nonneg (x-3*rStar))) eta.le
  linarith

private theorem family_upper (a b c : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    cutRatio (fiveFamily a b c) ≤ rStar := by
  let w := fiveWeights a b c
  let d := classOf w
  have size : sizes d univ = w := classOf_sizes w rfl finSigmaFinEquiv
  have onto : Function.Surjective d :=
    onto_of_sizes (fun j => by rw [size]; exact FiveClique.weights_pos ha hb hc j)
  obtain ⟨J,hJ,hH,hF⟩ := four_masks ((b:ℝ)/a) ((c:ℝ)/a) (by positivity) (by positivity)
  have hh := normalized a b c ha (Missing fiveTemplate) J
  have ff := normalized a b c ha fiveTemplate.adj J
  have hu : 0 < uCut (fiveFamily a b c) (classUnion d J) := by
    rw [class_holes,size]
    have h : (0:ℝ) < (maskCost (R := ℕ) (Missing fiveTemplate) w J : ℝ) := by rw [hh]; positivity
    exact_mod_cast h
  apply (ratio_le_directed _ (classUnion_proper d onto hJ) (Or.inl hu)).trans
  have hu' : (0 : ℝ) < uCut (fiveFamily a b c) (classUnion d J) := by exact_mod_cast hu
  apply (div_le_iff₀ hu').mpr
  rw [class_forward,class_holes,size,ff,hh]
  nlinarith [mul_nonneg (sq_nonneg (a:ℝ)) (sub_nonneg.mpr hF)]

private def kind : Fin 7 → Fin 3 := ![0,0,1,1,2,0,0]
private def monoCode (i j : Fin 7) : Fin 6 :=
  (![![0,1,2],![1,3,4],![2,4,5]] : Fin 3 → Fin 3 → Fin 6) (kind i) (kind j)
private def coeff (r : Fin 7 → Fin 7 → Prop) [DecidableRel r]
    (J : Finset (Fin 7)) (t : Fin 6) : ℕ :=
  ∑ i, ∑ j, if i ∈ J ∧ j ∉ J ∧ r i j ∧ monoCode i j = t then 1 else 0

private noncomputable def mon (x y : ℝ) : Fin 6 → ℝ := ![1,x,y,x^2,x*y,y^2]
private noncomputable def poly (c : Fin 6 → ℕ) (x y : ℝ) := ∑ t, (c t : ℝ)*mon x y t

private theorem eval (r : Fin 7 → Fin 7 → Prop) [DecidableRel r]
    (J : Finset (Fin 7)) (x y : ℝ) :
    maskCost r (weights x y) J = poly (coeff r J) x y := by
  have hm (i j : Fin 7) : weights x y i * weights x y j = mon x y (monoCode i j) := by
    fin_cases i <;> fin_cases j <;> simp [weights,kind,monoCode,mon] <;> ring
  unfold maskCost mass poly coeff
  simp only [Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,sum_mul]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm (s := (univ : Finset (Fin 6)))]
  apply sum_congr rfl
  intro j _
  by_cases hi : i ∈ J <;> by_cases hj : j ∈ J <;> by_cases he : r i j <;>
    simp [hi,hj,he,selected,ite_mul,hm]

private def aF : Fin 6 → ℕ := ![0,1,1,0,0,0]
private def aH : Fin 6 → ℕ := ![2,0,0,0,2,0]
private def bF : Fin 6 → ℕ := ![0,2,1,0,0,0]
private def bH : Fin 6 → ℕ := ![4,0,0,1,1,0]

private def lowerW : Fin 7 → ℕ := fiveWeights 1000 1538 888
private def upperW : Fin 7 → ℕ := fiveWeights 1000 1539 889

set_option maxRecDepth 4096 in
set_option maxHeartbeats 6000000 in
private theorem outward : ∀ J : Finset (Fin 7), IsProperCut J →
    ((∀ k, coeff fiveTemplate.adj J k = aF k) ∧ (∀ k, coeff (Missing fiveTemplate) J k = aH k)) ∨
    ((∀ k, coeff fiveTemplate.adj J k = bF k) ∧ (∀ k, coeff (Missing fiveTemplate) J k = bH k)) ∨
    (0 < maskCost fiveTemplate.adj lowerW J ∧
      769000*maskCost (Missing fiveTemplate) upperW J ≤ 1434173*maskCost fiveTemplate.adj lowerW J) :=
  by decide

private def maskGroup (J : Finset (Fin 7)) : Fin 4 :=
  if (∀ k, coeff fiveTemplate.adj J k = aF k) ∧ (∀ k, coeff (Missing fiveTemplate) J k = aH k)
    then 0
  else if (∀ k, coeff fiveTemplate.adj J k = bF k) ∧ (∀ k, coeff (Missing fiveTemplate) J k = bH k)
    then 1
  else if maskCost (Missing fiveTemplate) upperW J = 0 then 2 else 3

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
/-- The two active polynomial pairs, the infinite ratios, and the other finite
ratios exhaust the proper directed masks. The outward bound is attained. -/
private theorem outward_census :
    let M := (univ : Finset (Finset (Fin 7))).filter IsProperCut
    (M.filter (fun J => maskGroup J = 0)).card = 4 ∧
    (M.filter (fun J => maskGroup J = 1)).card = 8 ∧
    (M.filter (fun J => maskGroup J = 2)).card = 2 ∧
    (M.filter (fun J => maskGroup J = 3)).card = 112 ∧
    ∃ J ∈ M, maskGroup J = 3 ∧
      769000 * maskCost (Missing fiveTemplate) upperW J = 1434173 * maskCost fiveTemplate.adj lowerW J :=
  by decide

private theorem mask_mono (r : Fin 7 → Fin 7 → Prop) [DecidableRel r]
    (J : Finset (Fin 7)) {u v : Fin 7 → ℝ} (hu : ∀ i, 0 ≤ u i) (h : ∀ i, u i ≤ v i) :
    maskCost r u J ≤ maskCost r v J := by
  unfold maskCost mass
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro j _
  by_cases hi : i ∈ J <;> by_cases hj : j ∈ J <;> by_cases he : r i j <;>
    simp [hi,hj,he,selected]
  exact mul_le_mul (h _) (h _) (hu _) ((hu _).trans (h _))

private theorem optimal_weights {q : ℝ} (hq : q < rStar) (J : Finset (Fin 7)) (hp : IsProperCut J) :
    let x := 3*rStar
    let y := Real.sqrt 3*rStar
    q * maskCost (Missing fiveTemplate) (weights x y) J <
      maskCost fiveTemplate.adj (weights x y) J := by
  obtain ⟨r2,_,rl,ru,xl,xu,yl,yu⟩ := radical
  have s2 := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  let x := 3*rStar
  let y := Real.sqrt 3*rStar
  let W := weights x y
  let F := maskCost fiveTemplate.adj W J
  let H := maskCost (Missing fiveTemplate) W J
  change q*H < F
  have rx : 0 < x := by dsimp [x]; linarith
  have ry : 0 < y := by dsimp [y]; linarith
  have actA : x+y = rStar*(2+2*x*y) := by
    dsimp [x,y]
    linear_combination -(rStar/3)*s2 - 6*Real.sqrt 3*rStar*r2
  have actB : 2*x+y = rStar*(4+x^2+x*y) := by
    dsimp [x,y]
    linear_combination -(rStar/6)*s2 - (9+3*Real.sqrt 3)*rStar*r2
  rcases outward J hp with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ | ⟨pos,cert⟩
  · change q*maskCost (Missing fiveTemplate) (weights x y) J < maskCost fiveTemplate.adj (weights x y) J
    rw [eval (Missing fiveTemplate) J x y, eval fiveTemplate.adj J x y, funext h₁, funext h₂]
    simpa [poly,aF,aH,mon,Fin.sum_univ_succ,x,y,add_comm,add_assoc,mul_assoc] using
      (mul_lt_mul_of_pos_right hq (by positivity : 0 < 2+2*x*y)).trans_eq actA.symm
  · change q*maskCost (Missing fiveTemplate) (weights x y) J < maskCost fiveTemplate.adj (weights x y) J
    rw [eval (Missing fiveTemplate) J x y, eval fiveTemplate.adj J x y, funext h₁, funext h₂]
    have h := (mul_lt_mul_of_pos_right hq (by positivity : 0 < 4+x^2+x*y)).trans_eq actB.symm
    simp [poly,bF,bH,mon,Fin.sum_univ_succ]
    linarith
  · have lo (i : Fin 7) : (lowerW i : ℝ) ≤ 1000*W i := by
      fin_cases i <;> norm_num [lowerW,W,x,y,fiveWeights,weights] <;> linarith
    have hi (i : Fin 7) : 1000*W i ≤ (upperW i : ℝ) := by
      fin_cases i <;> norm_num [upperW,W,x,y,fiveWeights,weights] <;> linarith
    have hn (i : Fin 7) : 0 ≤ W i := by
      fin_cases i <;> simp [W,weights] <;> linarith
    have hL := mask_mono fiveTemplate.adj J (fun i => Nat.cast_nonneg (lowerW i)) lo
    have hU := mask_mono (Missing fiveTemplate) J (fun i => mul_nonneg (by norm_num) (hn i)) hi
    rw [← cast_mask,scale_mask] at hL
    rw [← cast_mask,scale_mask] at hU
    have hc : 769000*(maskCost (R := ℕ) (Missing fiveTemplate) upperW J : ℝ) ≤
        1434173*(maskCost (R := ℕ) fiveTemplate.adj lowerW J : ℝ) := by exact_mod_cast cert
    have pf : (0:ℝ) < (maskCost (R := ℕ) fiveTemplate.adj lowerW J : ℝ) := by exact_mod_cast pos
    change _ ≤ 1000^2*F at hL
    change 1000^2*H ≤ _ at hU
    have ph : 0 ≤ H := by
      unfold H maskCost mass
      apply sum_nonneg
      intro i _
      apply sum_nonneg
      intro j _
      simp only [selected]
      split_ifs <;> first | exact mul_nonneg (hn _) (hn _) | norm_num
    by_cases hz : H = 0
    · rw [hz,mul_zero]; linarith only [hL, pf]
    · have hq' : q < (513:ℝ)/1000 := hq.trans ru
      have hposH : 0 < H := lt_of_le_of_ne ph (Ne.symm hz)
      have hmul : q * H < (513 / 1000 : ℝ) * H := mul_lt_mul_of_pos_right hq' hposH
      linarith only [hL, hU, hc, pf, hmul]

private theorem lower_of_strict (D : Digraph (Fin n)) [DecidableRel D.adj]
    (ne : (finiteCutRatios D).Nonempty) {q : ℝ}
    (h : ∀ S, IsProperCut S → q*(uCut D S : ℝ) < eCut D S) : q ≤ cutRatio D := by
  apply le_csInf ne
  rintro _ ⟨S,hp,he,rfl⟩
  have h₁ := h S hp
  have h₂ := h Sᶜ (proper_compl hp)
  rw [uCut_compl] at h₂
  have hm : q*(uCut D S : ℝ) < (min (eCut D S) (eCut D Sᶜ) : ℕ) := by
    rw [Nat.cast_min]; exact lt_min h₁ h₂
  rcases he with he | he
  · exact ((lt_div_iff₀ (by exact_mod_cast he : (0:ℝ) < uCut D S)).2 hm).le
  · by_cases hz : 0 < uCut D S
    · exact ((lt_div_iff₀ (by exact_mod_cast hz : (0:ℝ) < uCut D S)).2 hm).le
    · have z : uCut D S = 0 := by omega
      simp [z,he] at hm

private theorem approaching {q : ℝ} (hq : 0 ≤ q) (hqr : q < rStar) :
    ∃ r ∈ fiveRatios, q ≤ r := by
  let x := 3*rStar
  let y := Real.sqrt 3*rStar
  obtain ⟨_,_,_,_,lx,_,ly,_⟩ := radical
  have hx : 0 < x := by dsimp [x]; linarith
  have hy : 0 < y := by dsimp [y]; linarith
  let b (a : ℕ) := ⌊x*a⌋₊
  let c (a : ℕ) := ⌊y*a⌋₊
  let X (a : ℕ) : ℝ := (b a : ℝ)/a
  let Y (a : ℕ) : ℝ := (c a : ℝ)/a
  have hX : Tendsto X atTop (𝓝 x) := (tendsto_nat_floor_mul_div_atTop hx.le).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hY : Tendsto Y atTop (𝓝 y) := (tendsto_nat_floor_mul_div_atTop hy.le).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have limit (r : Fin 7 → Fin 7 → Prop) [DecidableRel r] (J : Finset (Fin 7)) :
      Tendsto (fun a => maskCost r (weights (X a) (Y a)) J) atTop
        (𝓝 (maskCost r (weights x y) J)) := by
    simp_rw [eval,poly]
    apply tendsto_finsetSum
    intro j _
    apply tendsto_const_nhds.mul
    fin_cases j <;> simp [mon] <;> first
      | exact hX | exact hY | exact hX.pow 2 | exact hY.pow 2 | exact hX.mul hY
  have allMasks : ∀ᶠ a in atTop, ∀ J : Finset (Fin 7), IsProperCut J →
      q*maskCost (Missing fiveTemplate) (weights (X a) (Y a)) J <
        maskCost fiveTemplate.adj (weights (X a) (Y a)) J := by
    apply eventually_all.mpr
    intro J
    by_cases hp : IsProperCut J
    · have constq : Tendsto (fun _ : ℕ => q) atTop (𝓝 q) := tendsto_const_nhds
      have h := (limit fiveTemplate.adj J).sub (constq.mul (limit (Missing fiveTemplate) J))
      filter_upwards [(tendsto_order.mp h).1 0 (sub_pos.mpr (optimal_weights hqr J hp))]
        with a ha using fun _ => sub_pos.mp ha
    · exact Eventually.of_forall (fun _ h => (hp h).elim)
  obtain ⟨a,ha,hxb,hyc,masks⟩ := ((eventually_gt_atTop (0:ℕ)).and
    (((tendsto_order.mp hX).1 0 hx).and (((tendsto_order.mp hY).1 0 hy).and allMasks))).exists
  have hb : 0 < b a := by
    apply Nat.pos_of_ne_zero
    intro hn
    simp [X,hn] at hxb
  have hc : 0 < c a := by
    apply Nat.pos_of_ne_zero
    intro hn
    simp [Y,hn] at hyc
  let w := fiveWeights a (b a) (c a)
  let d := classOf w
  have hw : sizes d univ = w := classOf_sizes w rfl finSigmaFinEquiv
  have sur := onto_of_sizes (c := d) (fun i => by rw [hw]; exact FiveClique.weights_pos ha hb hc i)
  have hn : 2 ≤ ∑ i,w i := by simp [w,fiveWeights,Fin.sum_univ_succ]; omega
  let D := fiveFamily a (b a) (c a)
  refine ⟨cutRatio D,⟨a,b a,c a,ha,hb,hc,rfl⟩,?_⟩
  apply lower_of_strict D (css_ratio D hn (filled_threeFree _ _ FiveClique.template_free)).1
  apply (lemma2_2 fiveTemplate d sur FiveClique.template_free.1 q hq).2 (by decide)
  intro J hp
  rw [class_forward,class_holes,hw,normalized _ _ _ ha,normalized _ _ _ ha]
  have h := mul_lt_mul_of_pos_left (masks J hp) (by positivity : 0 < (a:ℝ)^2)
  simpa [X,Y,mul_left_comm,mul_assoc,mul_comm] using h

theorem exact_family : IsLUB fiveRatios rStar := by
  constructor
  · rintro r ⟨a,b,c,ha,hb,hc,rfl⟩
    exact family_upper a b c ha hb hc
  · intro r hr
    by_contra! h
    have rpos : 0 < rStar := by linarith [radical.2.2.1]
    obtain ⟨q,hq,hq'⟩ := exists_between (max_lt h rpos)
    obtain ⟨s,hs,lb⟩ := approaching ((le_max_right r 0).trans hq.le) hq'
    exact (not_lt_of_ge ((lb.trans (hr hs)))) ((le_max_left _ _).trans_lt hq)

theorem family_supremum : sSup fiveRatios = rStar :=
  exact_family.csSup_eq ⟨_,1,1,1,by decide,by decide,by decide,rfl⟩

theorem theorem1_3 : Theorem1_3_ConstantStmt := by
  refine ⟨exact_family,exact_family.2 ?_,css_upper,?_⟩
  · rintro r ⟨a,b,c,ha,hb,hc,rfl⟩
    apply le_csSup ratios_bddAbove
    refine ⟨_,?_,fiveFamily a b c,inferInstance,filled_threeFree _ _ FiveClique.template_free,rfl⟩
    simp [fiveWeights,Fin.sum_univ_succ]
    omega
  · intro ck
    calc
      cCut ≤ 1 / (1 + (16065 / 100000 : ℝ)) := blowup_transfer (by norm_num) ck
      _ = 20000 / 23213 := by norm_num

end ReedPartition.CutConstant
