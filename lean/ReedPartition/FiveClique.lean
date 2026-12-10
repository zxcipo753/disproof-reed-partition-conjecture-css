module

public import ReedPartition.Substitution

@[expose] public section

namespace ReedPartition.FiveClique

open SpecGate Basic Substitution Finset
open scoped BigOperators

abbrev Cells (a b d : ℕ) := (i : Fin 7) × Fin (fiveWeights a b d i)

def label {a b d n : ℕ} (e : Cells a b d ≃ Fin n) (x : Fin n) := (e.symm x).1

@[simp] theorem labels {a b d n : ℕ} (e : Cells a b d ≃ Fin n) :
    sizes (label e) univ = fiveWeights a b d := by
  have h : (∑ i, fiveWeights a b d i) = n := by
    simpa using Fintype.card_congr e
  exact classOf_sizes _ h e

theorem template_free : IsThreeFree fiveTemplate := by decide

/-- The adjacency lists in the seven-class refinement. -/
theorem template_entry : ∀ i j : Fin 7, fiveTemplate.adj i j ↔
    j ∈ (![{2},{3},{1,5},{0,6},{0,1},{1,3,4},{0,2,4}] : Fin 7 → Finset (Fin 7)) i := by
  decide

theorem weights_pos {a b d : ℕ} (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) :
    ∀ i, 0 < fiveWeights a b d i := by
  intro i
  fin_cases i <;> simp_all [fiveWeights]

theorem onto {a b d n : ℕ} (e : Cells a b d ≃ Fin n) (ha : 0 < a) (hb : 0 < b)
    (hd : 0 < d) : Function.Surjective (label e) :=
  onto_of_sizes (fun i => by rw [labels]; exact weights_pos ha hb hd i)

theorem strong {a b d n : ℕ} (e : Cells a b d ≃ Fin n) (ha : 0 < a) (hb : 0 < b)
    (hd : 0 < d) : IsStronglyConnected (filled fiveTemplate (label e)) :=
  filled_strong _ _ (onto e ha hb hd) ![2,3,5,6,0,1,4] (by decide) (by decide)

theorem gamma_formula {a b d n : ℕ} (e : Cells a b d ≃ Fin n) :
    gamma (filled fiveTemplate (label e)) = 4*a^2+b^2+2*b*d := by
  rw [gamma,holes_profile,labels]
  have h : mass (Missing fiveTemplate) (fiveWeights a b d) (fiveWeights a b d) =
      (4*a^2+b^2+2*b*d)*2 := by
    norm_num [mass,Missing,template_entry,fiveWeights,Fin.sum_univ_succ]
    ring
  rw [h,Nat.mul_div_cancel _ (by decide)]

private def lapVertex {a b d n : ℕ} (e : Cells a b d ≃ Fin n)
    (p : Bool × Fin a × Fin b) : Fin 4 → Fin n :=
  ![if p.1 then e ⟨6,p.2.1⟩ else e ⟨0,p.2.1⟩, e ⟨2,p.2.2⟩,
    if p.1 then e ⟨5,p.2.1⟩ else e ⟨1,p.2.1⟩, e ⟨3,p.2.2⟩]

private def next4 : Fin 4 → Fin 4 := ![1,2,3,0]

private def lapClass (s : Bool) : Fin 4 → Fin 7 :=
  ![if s then 6 else 0, 2, if s then 5 else 1, 3]

private theorem lap_label {a b d n : ℕ} (e : Cells a b d ≃ Fin n)
    (p : Bool × Fin a × Fin b) (j : Fin 4) :
    label e (lapVertex e p j) = lapClass p.1 j := by
  rcases p with ⟨s,x,y⟩
  cases s <;> fin_cases j <;> simp [lapVertex, lapClass, label]

private def lapIndex {a b d n : ℕ} (e : Cells a b d ≃ Fin n) (x : Fin n) : ℕ :=
  ((e.symm x).2).val

private theorem lap_index {a b d n : ℕ} (e : Cells a b d ≃ Fin n)
    (p : Bool × Fin a × Fin b) (j : Fin 4) :
    lapIndex e (lapVertex e p j) = if j = 0 ∨ j = 2 then p.2.1.val else p.2.2.val := by
  rcases p with ⟨s,x,y⟩
  cases s <;> fin_cases j <;> (dsimp [lapIndex, lapVertex]; rw [e.symm_apply_apply])

theorem feedback_formula {a b d n : ℕ} (e : Cells a b d ≃ Fin n) :
    beta (filled fiveTemplate (label e)) = 2*a*b := by
  let v := lapVertex e
  have arcs : ∀ (s : Bool) (j : Fin 4), fiveTemplate.adj (lapClass s j) (lapClass s (next4 j)) := by
    decide
  have uniqueArc : ∀ (s t : Bool) (j l : Fin 4),
      lapClass s j = lapClass t l → lapClass s (next4 j) = lapClass t (next4 l) →
        s = t ∧ j = l := by decide
  have ar (p : Bool × Fin a × Fin b) (j : Fin 4) :
      (filled fiveTemplate (label e)).adj (v p j) (v p (next4 j)) := by
    apply Or.inl
    simpa only [v, lap_label] using arcs p.1 j
  have sep (p q : Bool × Fin a × Fin b) (j l : Fin 4) :
      v p j = v q l → v p (next4 j) = v q (next4 l) → p = q := by
    intro h₁ h₂
    obtain ⟨hs, hjl⟩ := uniqueArc p.1 q.1 j l
      (by simpa only [v, lap_label] using congrArg (label e) h₁)
      (by simpa only [v, lap_label] using congrArg (label e) h₂)
    subst l
    have hj := congrArg (lapIndex e) h₁
    have hn := congrArg (lapIndex e) h₂
    simp only [v, lap_index] at hj hn
    have coords : p.2.1.val = q.2.1.val ∧ p.2.2.val = q.2.2.val := by
      fin_cases j <;> first | exact ⟨hj, hn⟩ | exact ⟨hn, hj⟩
    exact Prod.ext hs (Prod.ext (Fin.ext coords.1) (Fin.ext coords.2))
  have lb := packing_lower (filled fiveTemplate (label e)) (fun _ : Bool × Fin a × Fin b => 4)
    (fun _ => by decide) v (fun _ => next4) ar sep
  let p : Fin 7 → ℕ := ![4,6,5,1,3,0,2]
  have pi : Function.Injective p := by
    unfold Function.Injective p
    decide
  have ub := beta_le_maskOrder fiveTemplate (label e) p pi
  rw [labels] at ub
  have val : mass (fun i j => fiveTemplate.adj i j ∧ p j < p i)
      (fiveWeights a b d) (fiveWeights a b d) = 2*a*b := by
    norm_num [mass,Fin.sum_univ_succ,p,template_entry,fiveWeights]
    ring
  exact le_antisymm (ub.trans_eq val) (by simpa [Nat.mul_assoc] using lb)

/-- Polarization of the quadratic whole-class costs. -/
def mixed {I : Type*} [Fintype I] [DecidableEq I] (r : I → I → Prop) [DecidableRel r]
    (u v : I → ℕ) (J : Finset I) :=
  mass r (selected u J) (selected v Jᶜ) + mass r (selected v J) (selected u Jᶜ)

theorem affine_mask {I : Type*} [Fintype I] [DecidableEq I]
    (r : I → I → Prop) [DecidableRel r] (u v : I → ℕ) (k : ℕ) (J : Finset I) :
    maskCost r (fun i => u i + k*v i) J =
      maskCost r u J + k * mixed r u v J + k^2 * maskCost r v J := by
  simp only [maskCost,mixed,mass,Nat.mul_add,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  by_cases ha : r i j <;> by_cases hi : i ∈ J <;> by_cases hj : j ∈ J <;>
    simp [selected,ha,hi,hj]
  ring

private abbrev base : Fin 7 → ℕ := fiveWeights 3 5 2
private def slope := fiveWeights 1 2 0

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem coefficients :
    ∀ J : Finset (Fin 7), IsProperCut J →
      maskCost (Missing fiveTemplate) base J < 2 * maskCost fiveTemplate.adj base J ∧
      mixed (Missing fiveTemplate) base slope J ≤ 2 * mixed fiveTemplate.adj base slope J ∧
      maskCost (Missing fiveTemplate) slope J ≤ 2 * maskCost fiveTemplate.adj slope J := by decide

theorem strict_masks (a : ℕ) (ha : 3 ≤ a) (J : Finset (Fin 7)) (hj : IsProperCut J) :
    maskCost (Missing fiveTemplate) (fiveWeights a (2*a-1) 2) J <
      2 * maskCost fiveTemplate.adj (fiveWeights a (2*a-1) 2) J := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le ha
  have hw : fiveWeights (3+k) (2*(3+k)-1) 2 = fun i => base i + k*slope i := by
    funext i
    fin_cases i <;> simp [base,slope,fiveWeights] <;> omega
  rw [hw,affine_mask,affine_mask]
  obtain ⟨h₀,h₁,h₂⟩ := coefficients J hj
  have hm := Nat.mul_le_mul_left k h₁
  have hn := Nat.mul_le_mul_left (k^2) h₂
  nlinarith only [h₀,hm,hn]

def winning : Finset (Fin 7) := {0,2,6}

theorem cut_pos {a n : ℕ} (ha : 3 ≤ a) (e : Cells a (2*a-1) 2 ≃ Fin n)
    (S : Finset (Fin n)) (hs : IsProperCut S) :
    (uCut (filled fiveTemplate (label e)) S : ℝ) / 2 < eCut (filled fiveTemplate (label e)) S := by
  have tr := (lemma2_2 fiveTemplate (label e) (onto e (by omega) (by omega) (by decide))
    template_free.1 (1/2) (by norm_num)).2
  have h := tr (by decide) (fun J hj => by
    rw [class_holes,class_forward,labels]
    have hr : (maskCost (R := ℕ) (Missing fiveTemplate) (fiveWeights a (2*a-1) 2) J : ℝ) <
        2 * (maskCost (R := ℕ) fiveTemplate.adj (fiveWeights a (2*a-1) 2) J : ℝ) := by
      exact_mod_cast strict_masks a ha J hj
    linarith) S hs
  linarith

theorem minP {a n : ℕ} (ha : 3 ≤ a) (e : Cells a (2*a-1) 2 ≃ Fin n) :
    HasMinimumP (filled fiveTemplate (label e)) 1 := by
  apply hasMinimum_one (cut_pos ha e) (U := classUnion (label e) winning)
    (classUnion_proper _ (onto e (by omega) (by omega) (by decide)) (by decide))
  rw [QCut,class_forward,class_holes,labels]
  have h : ((2*a-1 : ℕ) : ℤ) = 2*(a : ℤ)-1 := by
    norm_num [Nat.cast_sub (show 1 ≤ 2*a by omega)]
  norm_num [winning,maskCost,selected,mass,Fin.sum_univ_succ,template_entry,
    fiveWeights,Missing,Nat.cast_add,Nat.cast_mul,h]
  ring

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem masks24 : ∀ J : Finset (Fin 7),
    36 * maskCost (Missing fiveTemplate) base J ≤ 71 * maskCost fiveTemplate.adj base J := by decide

theorem ratio24 {n : ℕ} (e : Cells 3 5 2 ≃ Fin n) :
    cutRatio (filled fiveTemplate (label e)) = 36 / 71 := by
  let D := filled fiveTemplate (label e)
  let U := classUnion (label e) winning
  have sur := onto e (by decide) (by decide) (by decide)
  apply ratio_eq_of_bounds
  · intro S _
    apply (lemma2_2 fiveTemplate _ sur template_free.1 (36/71) (by norm_num)).1 _ S
    intro J
    rw [class_forward,class_holes,labels]
    have h : 36 * (maskCost (R := ℕ) (Missing fiveTemplate) base J : ℝ) ≤
        71 * (maskCost (R := ℕ) fiveTemplate.adj base J : ℝ) := by exact_mod_cast masks24 J
    change 36/71 * (maskCost (R := ℕ) (Missing fiveTemplate) base J : ℝ) ≤
      (maskCost (R := ℕ) fiveTemplate.adj base J : ℝ)
    linarith
  · intro S hs hz hm
    have h := cut_pos (a := 3) (by decide) e S hs
    have h' := cut_pos (a := 3) (by decide) e Sᶜ (proper_compl hs)
    rw [uCut_compl] at h'
    rw [hz] at h h'
    have hp : 0 < eCut D S := by exact_mod_cast (by linarith : (0:ℝ) < eCut D S)
    have hp' : 0 < eCut D Sᶜ := by exact_mod_cast (by linarith : (0:ℝ) < eCut D Sᶜ)
    exact False.elim ((ne_of_gt (lt_min hp hp')) hm)
  · have h₁ : eCut D U = 36 := calc
      eCut D U = maskCost fiveTemplate.adj (fiveWeights 3 5 2) winning := by
        change eCut (filled fiveTemplate (label e)) (classUnion (label e) winning) = _
        rw [class_forward,labels]
      _ = 36 := by decide
    have h₂ : eCut D Uᶜ = 36 := calc
      eCut D Uᶜ = maskCost fiveTemplate.adj (fiveWeights 3 5 2) winningᶜ := by
        change eCut (filled fiveTemplate (label e)) (classUnion (label e) winning)ᶜ = _
        rw [class_compl,class_forward,labels]
      _ = 36 := by decide
    have hh : uCut D U = 71 := calc
      uCut D U = maskCost (Missing fiveTemplate) (fiveWeights 3 5 2) winning := by
        change uCut (filled fiveTemplate (label e)) (classUnion (label e) winning) = _
        rw [class_holes,labels]
      _ = 71 := by decide
    have hu : 0 < uCut D U := by omega
    refine ⟨U,classUnion_proper _ sur (by decide),Or.inl hu,?_⟩
    change _ = (min (eCut D U) (eCut D Uᶜ) : ℕ) / (uCut D U : ℝ)
    norm_num only [h₁,h₂,hh,min_self]

private theorem total_oriented {n : ℕ} (D : Digraph (Fin n)) [DecidableRel D.adj]
    (ho : IsOriented D) :
    arcCount D + arcCount D + uBetween D univ univ + n = n*n := by
  have h : between D.adj univ univ = between (fun x y => D.adj y x) univ univ :=
    between_swap D.adj _ _
  change between D.adj univ univ + between D.adj univ univ + _ + _ = _
  conv_lhs => lhs; lhs; rhs; rw [h]
  have hn : n = ∑ x : Fin n, ∑ y : Fin n, if x = y then 1 else 0 := by simp
  conv_lhs => rhs; rw [hn]
  unfold uBetween between
  simp only [← sum_add_distrib]
  calc
    _ = ∑ x : Fin n, ∑ y : Fin n, (1 : ℕ) := by
      apply sum_congr rfl
      intro x _
      apply sum_congr rfl
      intro y _
      by_cases e : x = y
      · subst y; simp [Missing,D.irrefl]
      · by_cases a : D.adj x y
        · simp [e,a,ho x y a,Missing]
        · by_cases b : D.adj y x <;> simp [e,a,b,Missing]
    _ = _ := by simp

theorem theorem1_1 : Theorem1_1_FiveCliqueStmt := by
  have family (a : ℕ) (ha : 3 ≤ a) :
      ∃ (D : Digraph (Fin (8*a))) (d : DecidableRel D.adj),
        let _ : DecidableRel D.adj := d
        IsStronglyConnected D ∧ IsThreeFree D ∧ HasMinimumP D 1 ∧
        beta D = 4*a^2-2*a ∧ gamma D = 8*a^2+4*a-3 ∧
        (a = 3 → arcCount D = 195 ∧ cutRatio D = 36/71) := by
    have h : (∑ i, fiveWeights a (2*a-1) 2 i) = 8*a := by
      simp [Fin.sum_univ_succ,fiveWeights]; omega
    let e : Cells a (2*a-1) 2 ≃ Fin (8*a) := finSigmaFinEquiv.trans (finCongr h)
    let D := filled fiveTemplate (label e)
    have hf : IsThreeFree D := filled_threeFree _ _ template_free
    refine ⟨D,inferInstance,strong e (by omega) (by omega) (by decide),hf,minP ha e,?_,?_,?_⟩
    · rw [show beta D = _ from feedback_formula e]
      have hb : 2*a-1+1 = 2*a := by omega
      have hp := congrArg (fun t => 2*a*t) hb
      apply Nat.eq_sub_of_add_eq
      nlinarith only [hp]
    · rw [show gamma D = _ from gamma_formula e]
      have hb : 2*a-1+1 = 2*a := by omega
      have hp := congrArg (fun t => t^2) hb
      apply Nat.eq_sub_of_add_eq
      nlinarith only [hp,hb]
    · rintro rfl
      refine ⟨?_,ratio24 e⟩
      have ht := total_oriented D hf.1
      have hm : uBetween D univ univ = 162 := calc
        uBetween D univ univ = mass (Missing fiveTemplate)
            (fiveWeights 3 (2*3-1) 2) (fiveWeights 3 (2*3-1) 2) := by
          rw [show uBetween D univ univ = _ from holes_profile fiveTemplate (label e) univ univ,labels]
        _ = 162 := by decide
      simp only [hm] at ht
      omega
  refine ⟨family,?_⟩
  intro conjecture
  obtain ⟨D,d,_,hf,hP,_⟩ := family 3 (by decide)
  let _ : DecidableRel D.adj := d
  obtain ⟨S,hs,hle⟩ := conjecture _ (by decide) D hf
  have := hP.1 S hs
  omega



noncomputable def xMass (s : Fin 7 → ℝ) := s 0+s 6+s 1+s 5
noncomputable def yMass (s : Fin 7 → ℝ) := s 2+s 3+s 4
noncomputable def xSplit (s t : Fin 7 → ℝ) := (s 0+s 6)*(t 0+t 6)+(s 1+s 5)*(t 1+t 5)
noncomputable def ySplit (s t : Fin 7 → ℝ) := s 2*t 2+s 3*t 3+s 4*t 4

private theorem halves {a l u : ℝ} (hl : 0≤l) (hu : 0≤u) (al : l≤a) (au : u≤a) :
    a*(l-u) ≤ (l+u)*(2*a-l-u) := by
  by_cases small : l+u≤a
  · nlinarith [mul_nonneg (add_nonneg hl hu) (sub_nonneg.mpr small),
      mul_nonneg hu (hl.trans al)]
  · nlinarith [mul_nonneg (sub_nonneg.mpr (le_of_not_ge small))
        (add_nonneg (sub_nonneg.mpr al) (sub_nonneg.mpr au)),
      mul_nonneg (hl.trans al) (sub_nonneg.mpr al)]

private theorem directed_quadratic (a : ℝ) (ha : 0<a) (s t : Fin 7 → ℝ)
    (hs : ∀ i,0 ≤ s i) (ht : ∀ i,0 ≤ t i)
    (hw : ∀ i,s i+t i = (![a,a,2*a-1,2*a-1,2,a,a] : Fin 7 → ℝ) i) :
    a*(xMass s-yMass s)^2+((a:ℝ)-2)*xSplit s t+a*ySplit s t ≤
      a*(2*mass fiveTemplate.adj s t - mass (Missing fiveTemplate) s t) := by
  have et : t = fun i => (![a,a,2*a-1,2*a-1,2,a,a] : Fin 7 → ℝ) i - s i := by
    funext i; linarith [hw i]
  have iden : 2*mass fiveTemplate.adj s t-mass (Missing fiveTemplate) s t =
      (xMass s-yMass s)^2+xSplit s t+ySplit s t+
        2*(s 6*t 0+s 5*t 1)+2*(s 6+s 5-s 0-s 1) := by
    rw [et]
    norm_num [mass,Fin.sum_univ_succ,template_entry,Missing,xMass,yMass,xSplit,ySplit]
    ring
  have h₀ := hw 0; have h₁ := hw 1; have h₅ := hw 5; have h₆ := hw 6
  norm_num at h₀ h₁ h₅ h₆
  have a₀ := halves (hs 0) (hs 6) (by linarith [ht 0] : s 0≤a) (by linarith [ht 6])
  have a₁ := halves (hs 1) (hs 5) (by linarith [ht 1] : s 1≤a) (by linarith [ht 5])
  rw [iden]
  unfold xSplit
  have e₀ : t 0+t 6=2*a-s 0-s 6 := by linarith
  have e₁ : t 1+t 5=2*a-s 1-s 5 := by linarith
  rw [e₀,e₁]
  nlinarith only [a₀,a₁,mul_nonneg ha.le (mul_nonneg (hs 6) (ht 0)),
    mul_nonneg ha.le (mul_nonneg (hs 5) (ht 1))]

/-- Equation (3), multiplied by a to keep the bound valid verbatim over real
counts without a denominator. The two halves of each original X-clique are
added before its number of split pairs is computed. -/
theorem quadratic_cut {a n : ℕ} (ha : 3 ≤ a) (e : Cells a (2*a-1) 2 ≃ Fin n)
    (S : Finset (Fin n)) :
    let s := fun i => (sizes (label e) S i : ℝ)
    let t := fun i => (sizes (label e) Sᶜ i : ℝ)
    (a:ℝ)*(xMass s-yMass s)^2+((a:ℝ)-2)*xSplit s t+a*ySplit s t ≤
      a*(PCut (filled fiveTemplate (label e)) S : ℝ) := by
  let D := filled fiveTemplate (label e)
  let p (A : Finset (Fin n)) (i : Fin 7) := (sizes (label e) A i : ℝ)
  have ar : (0:ℝ)<a := by exact_mod_cast (show 0<a by omega)
  have shift : ((2*a-1:ℕ):ℝ) = 2*(a:ℝ)-1 := by norm_num [Nat.cast_sub (show 1 ≤ 2*a by omega)]
  have wt (A : Finset (Fin n)) (i) : p A i+p Aᶜ i =
      (![(a:ℝ),a,2*a-1,2*a-1,2,a,a] : Fin 7 → ℝ) i := by
    have h := sizes_compl_add (label e) A i
    rw [labels] at h
    change (_:ℝ)+_ = _
    simp only [p,← Nat.cast_add,h]
    fin_cases i <;> simp [fiveWeights,shift]
  have dir (A : Finset (Fin n)) :
      a*(xMass (p A)-yMass (p A))^2+((a:ℝ)-2)*xSplit (p A) (p Aᶜ)+a*ySplit (p A) (p Aᶜ) ≤
        a*(QCut D A : ℝ) := by
    have h := directed_quadratic a ar _ _ (fun i => Nat.cast_nonneg _) (fun i => Nat.cast_nonneg _) (wt A)
    apply h.trans
    apply mul_le_mul_of_nonneg_left _ ar.le
    simp only [QCut,eCut,uCut,D,forward_profile,holes_profile,Int.cast_sub,Int.cast_mul,
      Int.cast_ofNat,Int.cast_add,Int.cast_natCast,Nat.cast_add,cast_mass]
    linarith [Nat.cast_nonneg (α := ℝ) (internalCost (label e) A Aᶜ)]
  have ox : xMass (p S)+xMass (p Sᶜ) = 4*a := by
    have h₀ := wt S 0; have h₁ := wt S 1; have h₅ := wt S 5; have h₆ := wt S 6
    norm_num at h₀ h₁ h₅ h₆; unfold xMass; linarith
  have oy : yMass (p S)+yMass (p Sᶜ) = 4*a := by
    have h₂ := wt S 2; have h₃ := wt S 3; have h₄ := wt S 4
    norm_num at h₂ h₃ h₄; unfold yMass; linarith
  have sq : (xMass (p Sᶜ)-yMass (p Sᶜ))^2=(xMass (p S)-yMass (p S))^2 := by
    rw [show xMass (p Sᶜ)-yMass (p Sᶜ) = -(xMass (p S)-yMass (p S)) by linarith,neg_sq]
  change _ ≤ (a:ℝ)*(min (QCut D S) (QCut D Sᶜ) : ℤ)
  by_cases h : QCut D S ≤ QCut D Sᶜ
  · rw [min_eq_left h]; exact dir S
  · rw [min_eq_right (le_of_not_ge h)]
    have hd := dir Sᶜ
    rw [compl_compl,sq] at hd
    simpa [xSplit,ySplit,mul_comm] using hd

end ReedPartition.FiveClique
