module

public import ReedPartition.Substitution

@[expose] public section

namespace ReedPartition.TriangleFreeSub

open SpecGate Basic Substitution Finset
open scoped BigOperators

variable {I V : Type*}

private noncomputable def bit (b : Bool) : ℝ := if b then 1 else 0
private noncomputable def row (C : Finset V) (H : V → V → Bool) (i : V) := ∑ j ∈ C,bit (H i j)
private noncomputable def col (R : Finset V) (H : V → V → Bool) (j : V) := ∑ i ∈ R,bit (H i j)

private noncomputable def pivotCost (R C : Finset V) (H : V → V → Bool) (u v : V) : ℝ :=
  ∑ i ∈ R, ∑ j ∈ C, if H i j then (1-bit (H i v))*(1-bit (H u j))
    else bit (H i v)*bit (H u j)

private noncomputable def pivotHoles (R C : Finset V) (H : V → V → Bool) (u v : V) : ℝ :=
  col R H v*(R.card-col R H v) + row C H u*(C.card-row C H u)

private theorem square_lower {A : Type*} (S : Finset A) (f : A → ℝ) (hs : S.Nonempty) :
    (∑ x ∈ S,f x)^2 ≤ (S.card:ℝ)*∑ x ∈ S,(f x)^2 := by
  let a : ℝ := S.card
  let t := ∑ x ∈ S,f x
  have pos : 0 < a := by
    change (0 : ℝ) < S.card
    exact_mod_cast (card_pos.mpr hs)
  have h : 0 ≤ ∑ x ∈ S,(a*f x - t)^2 := sum_nonneg fun _ _ => sq_nonneg _
  have ex : ∑ x ∈ S,(a*f x-t)^2 = a^2*(∑ x ∈ S,(f x)^2)-a*t^2 := by
    have elem (x : A) : (a*f x-t)^2 = a^2*(f x)^2-(2*a*t)*f x+t^2 := by ring
    simp_rw [elem,sum_add_distrib,sum_sub_distrib,← mul_sum]
    simp only [sum_const,nsmul_eq_mul]
    change _ - (2*a*t)*t+a*t^2 = _
    ring
  rw [ex] at h
  change t^2 ≤ a*_
  apply (mul_le_mul_iff_right₀ pos).mp
  nlinarith only [h]

/-- The expectation written with 0/1 row sums instead of signed degrees. -/
private theorem mean_nonpos {a b T U W : ℝ} (ha : 0<a) (hb : 0<b)
    (hT : 0≤T) (cap : T≤a*b) (u₁ : T^2≤a*U) (u₂ : U≤b*T)
    (w₁ : T^2≤b*W) (w₂ : W≤a*T) :
    2*T^2-(a-b)^2*T+(b-2*a)*U+(a-2*b)*W ≤ 0 := by
  have z := mul_nonneg hT (sub_nonneg.mpr cap)
  by_cases leA : 2*b ≤ a
  · have h₁ := mul_nonneg (sub_nonneg.mpr u₁) (by linarith : 0≤2*a-b)
    have h₂ := mul_nonneg (sub_nonneg.mpr w₂) (sub_nonneg.mpr leA)
    apply nonpos_of_mul_nonpos_right _ ha
    nlinarith only [h₁,mul_nonneg ha.le h₂,mul_nonneg hb.le z]
  by_cases leB : 2*a ≤ b
  · have h₁ := mul_nonneg (sub_nonneg.mpr w₁) (by linarith : 0≤2*b-a)
    have h₂ := mul_nonneg (sub_nonneg.mpr u₂) (sub_nonneg.mpr leB)
    apply nonpos_of_mul_nonpos_right _ hb
    nlinarith only [h₁,mul_nonneg hb.le h₂,mul_nonneg ha.le z]
  · have x := mul_nonneg (mul_nonneg hb.le (by linarith : 0≤2*a-b)) (sub_nonneg.mpr u₁)
    have y := mul_nonneg (mul_nonneg ha.le (by linarith : 0≤2*b-a)) (sub_nonneg.mpr w₁)
    apply nonpos_of_mul_nonpos_right _ (mul_pos ha hb)
    nlinarith only [x,y,mul_nonneg (sq_nonneg (a-b)) z]

private theorem two_pivots (R C : Finset V) (H : V → V → Bool) (hr : R.Nonempty) (hc : C.Nonempty) :
    ∃ u ∈ R, ∃ v ∈ C, 2*pivotCost R C H u v ≤ pivotHoles R C H u v := by
  let a : ℝ := R.card
  let b : ℝ := C.card
  let f := row C H
  let g := col R H
  let T := ∑ i ∈ R,f i
  let U := ∑ i ∈ R,(f i)^2
  let W := ∑ j ∈ C,(g j)^2
  have total : ∑ j ∈ C,g j = T := sum_comm
  have bound (S : Finset V) (h : V → Bool) :
      0 ≤ ∑ x ∈ S,bit (h x) ∧ (∑ x ∈ S,bit (h x)) ≤ (S.card:ℝ) := by
    constructor
    · apply sum_nonneg; intro x _; cases h x <;> norm_num [bit]
    · calc
        _ ≤ ∑ _x ∈ S,(1:ℝ) := sum_le_sum fun x _ => by cases h x <;> norm_num [bit]
        _ = _ := by simp
  have hf i : 0 ≤ f i ∧ f i ≤ b := bound C (H i)
  have hg j : 0 ≤ g j ∧ g j ≤ a := bound R (fun i => H i j)
  have posA : (0 : ℝ) < a := Nat.cast_pos.mpr (card_pos.mpr hr)
  have posB : (0 : ℝ) < b := Nat.cast_pos.mpr (card_pos.mpr hc)
  have hT : 0≤T := sum_nonneg fun i _ => (hf i).1
  have cap : T≤a*b := by
    calc
      _ ≤ ∑ _i ∈ R,b := sum_le_sum fun i _ => (hf i).2
      _ = _ := by simp [a]
  have upperU : U≤b*T := by
    unfold U T; rw [mul_sum]
    exact sum_le_sum fun i _ => by nlinarith [mul_nonneg (hf i).1 (sub_nonneg.mpr (hf i).2)]
  have upperW : W≤a*T := by
    rw [← total,mul_sum]
    exact sum_le_sum fun i _ => by nlinarith [mul_nonneg (hg i).1 (sub_nonneg.mpr (hg i).2)]
  have lowW := square_lower C g hc
  rw [total] at lowW
  have nn := mean_nonpos posA posB hT cap (square_lower R f hr) upperU lowW upperW
  have totalF : ∑ u ∈ R,∑ v ∈ C,pivotCost R C H u v =
      T^2+a*b*T-a*U-b*W := by
    let term (i j u v : V) := if H i j then (1-bit (H i v))*(1-bit (H u j))
      else bit (H i v)*bit (H u j)
    have factor (P Q : V → ℝ) :
        (∑ u ∈ R, ∑ v ∈ C, Q v * P u) = (∑ v ∈ C, Q v) * ∑ u ∈ R, P u := by
      simp only [← sum_mul, ← mul_sum]
    have cell (i j : V) : (∑ u ∈ R,∑ v ∈ C,term i j u v) =
        f i*g j + bit (H i j)*(a*b-a*f i-b*g j) := by
      cases e : H i j with
      | false =>
        simp only [term, e, Bool.false_eq_true, ite_false]
        change (∑ u ∈ R, ∑ v ∈ C, bit (H i v)*bit (H u j)) =
          f i*g j + bit false*(a*b-a*f i-b*g j)
        rw [show bit false = 0 from rfl, zero_mul, add_zero]
        exact factor (fun u => bit (H u j)) (fun v => bit (H i v))
      | true =>
        simp only [term, e, ite_true]
        rw [factor (fun u => 1 - bit (H u j)) (fun v => 1 - bit (H i v))]
        simp only [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one]
        change (b - f i)*(a - g j) = f i*g j + 1*(a*b-a*f i-b*g j)
        ring
    have byrow (i : V) : ∑ j ∈ C,bit (H i j)*f i = (f i)^2 :=
      (sum_mul C (fun j => bit (H i j)) (f i)).symm.trans (pow_two (f i)).symm
    have bycol (j : V) : ∑ i ∈ R,bit (H i j)*g j = (g j)^2 :=
      (sum_mul R (fun i => bit (H i j)) (g j)).symm.trans (pow_two (g j)).symm
    have fg : (∑ i ∈ R, ∑ j ∈ C, f i*g j) = T^2 := by
      simp_rw [← mul_sum, total]
      rw [← sum_mul, pow_two]
    have bits : (∑ i ∈ R, ∑ j ∈ C, bit (H i j)) = T := rfl
    have weightedRow : (∑ i ∈ R, ∑ j ∈ C, bit (H i j)*f i) = U :=
      sum_congr rfl (fun i _ => byrow i)
    have weightedCol : (∑ i ∈ R, ∑ j ∈ C, bit (H i j)*g j) = W :=
      (sum_comm (s := R) (t := C) (f := fun i j => bit (H i j)*g j)).trans
        (sum_congr rfl (fun j _ => bycol j))
    have scale (z : ℝ) (q : V → V → ℝ) :
        (∑ i ∈ R, ∑ j ∈ C, z*q i j) = z*(∑ i ∈ R, ∑ j ∈ C, q i j) := by
      simp only [mul_sum]
    calc
      _ = ∑ i ∈ R, ∑ j ∈ C, ∑ u ∈ R, ∑ v ∈ C,term i j u v := by
        change (∑ u ∈ R,∑ v ∈ C,∑ i ∈ R,∑ j ∈ C,term i j u v) = _
        conv_lhs => arg 2; ext u; rw [sum_comm]; arg 2; ext i; rw [sum_comm]
        rw [sum_comm]
        apply sum_congr rfl; intro i _; rw [sum_comm]
      _ = ∑ i ∈ R, ∑ j ∈ C, (f i*g j + a*b*bit (H i j) - a*(bit (H i j)*f i) -
          b*(bit (H i j)*g j)) := by
        apply sum_congr rfl; intro i _
        apply sum_congr rfl; intro j _
        rw [cell]
        ring
      _ = _ := by
        simp only [sum_sub_distrib,sum_add_distrib]
        rw [fg, scale (a*b) (fun i j => bit (H i j)), scale a (fun i j => bit (H i j)*f i),
          scale b (fun i j => bit (H i j)*g j), bits, weightedRow, weightedCol]
  have totalH : ∑ u ∈ R,∑ v ∈ C,pivotHoles R C H u v =
      a*(a*T-W)+b*(b*T-U) := by
    have firstMoment : (∑ v ∈ C, g v*(a-g v)) = a*T-W := by
      have point (v : V) : g v*(a-g v) = a*g v-(g v)^2 := by ring
      simp only [point, sum_sub_distrib, ← mul_sum, total, W]
    have secondMoment : (∑ u ∈ R, f u*(b-f u)) = b*T-U := by
      have point (u : V) : f u*(b-f u) = b*f u-(f u)^2 := by ring
      simp only [point, sum_sub_distrib, ← mul_sum, T, U]
    change (∑ u ∈ R,∑ v ∈ C,(g v*(a-g v)+f u*(b-f u))) = _
    simp only [sum_add_distrib, firstMoment, sum_const, nsmul_eq_mul]
    change a*(a*T-W)+(∑ u ∈ R,b*(f u*(b-f u))) = _
    rw [← mul_sum, secondMoment]
  by_contra! bad
  have lt : (∑ u ∈ R,∑ v ∈ C,pivotHoles R C H u v) <
      ∑ u ∈ R,∑ v ∈ C,2*pivotCost R C H u v :=
    sum_lt_sum_of_nonempty hr (fun u hu => sum_lt_sum_of_nonempty hc (bad u hu))
  simp_rw [← mul_sum] at lt
  rw [totalF,totalH] at lt
  linarith

private theorem between_full {r : V → V → Prop} [DecidableRel r] {A B : Finset V}
    (h : ∀ x ∈ A,∀ y ∈ B,r x y) : between r A B = A.card*B.card := by
  calc
    _ = ∑ x ∈ A,∑ _y ∈ B,(1:ℕ) := by
      apply sum_congr rfl; intro x hx
      apply sum_congr rfl; intro y hy; simp [h x hx y hy]
    _ = _ := by simp

private theorem between_zero {r : V → V → Prop} [DecidableRel r] {A B : Finset V}
    (h : ∀ x ∈ A,∀ y ∈ B,¬ r x y) : between r A B = 0 := by
  apply sum_eq_zero; intro x hx
  apply sum_eq_zero; intro y hy; simp [h x hx y hy]

private theorem four_parts [DecidableEq V] (r : V → V → Prop) [DecidableRel r] {A B C E : Finset V}
    (h : Disjoint A B) (h' : Disjoint C E) :
    between r (A∪B) (C∪E) = between r A C + between r A E + between r B C + between r B E := by
  simp [between,sum_union h,sum_union h',sum_add_distrib,add_assoc]

private theorem partUnion [Fintype V] [DecidableEq V] [DecidableEq I] (c : V → I) {R C : Finset I} :
    classUnion c (R∪C) = classUnion c R ∪ classUnion c C := by ext; simp [classUnion]

private theorem partDis [Fintype V] [DecidableEq I] (c : V → I) {R C : Finset I} (h : Disjoint R C) :
    Disjoint (classUnion c R) (classUnion c C) := by
  apply disjoint_left.mpr
  intro x hx hy
  exact disjoint_left.mp h (mem_filter.mp hx).2 (mem_filter.mp hy).2

private theorem bit_sum (A : Finset V) (p : V → Bool) :
    (∑ i ∈ A,bit (p i)) = ((A.filter (fun i => p i = true)).card : ℝ) := by
  simp only [bit, card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]

/-- Lift a pivot pair in a completed bipartite template to the original
interfaces. The selectors depend only on the class of a vertex. -/
private theorem bip_cut [Fintype V] [DecidableEq V] [DecidableEq I] (T : Digraph I) [DecidableRel T.adj] (c : V → I) (D : Digraph V)
    [DecidableRel D.adj] (ot : IsOriented T) (sub : IsSubstitution T c D) {R C : Finset I}
    (dis : Disjoint R C) (hr : (classUnion c R).Nonempty) (hc : (classUnion c C).Nonempty)
    (ir : ∀ i ∈ R,∀ j ∈ R,¬ T.adj i j) (ic : ∀ i ∈ C,∀ j ∈ C,¬ T.adj i j) :
    ∃ P Q : Finset I, Disjoint P Q ∧ P∪Q=R∪C ∧ P.Nonempty ∧ Q.Nonempty ∧
      2*eBetween D (classUnion c P) (classUnion c Q) ≤ uBetween D (classUnion c P) (classUnion c Q) := by
  classical
  let A := classUnion c R
  let B := classUnion c C
  let H (i j : I) := decide (¬ T.adj j i)
  let E (x y : V) := H (c x) (c y)
  obtain ⟨u,hu,v,hv,hh⟩ := two_pivots A B E hr hc
  let P := R.filter (fun i => H i (c v) = false) ∪ C.filter (fun j => H (c u) j = true)
  let Q := R.filter (fun i => H i (c v) = true) ∪ C.filter (fun j => H (c u) j = false)
  have pu : c u ∈ R := (mem_filter.mp hu).2
  have pv : c v ∈ C := (mem_filter.mp hv).2
  have pd : Disjoint P Q := by
    apply disjoint_left.mpr
    intro i hp hq
    simp only [P,Q,mem_union,mem_filter] at *
    have h : i ∈ R → i ∉ C := fun hR hC => disjoint_left.mp dis hR hC
    grind
  have united : P∪Q=R∪C := by
    ext i; cases h : H i (c v) <;> cases h' : H (c u) i <;> (simp [P,Q,h,h']; try tauto)
  have ne : P.Nonempty ∧ Q.Nonempty := by
    cases h : H (c u) (c v)
    · exact ⟨⟨_,mem_union_left _ (mem_filter.mpr ⟨pu,h⟩)⟩,
        ⟨_,mem_union_right _ (mem_filter.mpr ⟨pv,h⟩)⟩⟩
    · exact ⟨⟨_,mem_union_right _ (mem_filter.mpr ⟨pv,h⟩)⟩,
        ⟨_,mem_union_left _ (mem_filter.mpr ⟨pu,h⟩)⟩⟩
  refine ⟨P,Q,pd,united,ne.1,ne.2,?_⟩
  let A₀ := A.filter (fun i => E i v = false)
  let A₁ := A.filter (fun i => E i v = true)
  let B₀ := B.filter (fun j => E u j = true)
  let B₁ := B.filter (fun j => E u j = false)
  have hP : classUnion c P = A₀∪B₀ := by ext; simp [classUnion,P,A₀,B₀,A,B,E]
  have hQ : classUnion c Q = A₁∪B₁ := by ext; simp [classUnion,Q,A₁,B₁,A,B,E]
  have split₀ : Disjoint A₀ B₀ := (partDis c dis).mono (filter_subset ..) (filter_subset ..)
  have split₁ : Disjoint A₁ B₁ := (partDis c dis).mono (filter_subset ..) (filter_subset ..)
  have same {i j : V} (hi : i ∈ A₀) (hj : j ∈ A₁) : Missing D i j := by
    obtain ⟨ai,ei⟩ := mem_filter.mp hi
    obtain ⟨aj,ej⟩ := mem_filter.mp hj
    have hn : c i ≠ c j := by intro he; simp_all [E]
    exact ⟨fun h => hn (congrArg c h),fun a => ir _ (mem_filter.mp ai).2 _ (mem_filter.mp aj).2 (sub _ _ hn a),
      fun a => ir _ (mem_filter.mp aj).2 _ (mem_filter.mp ai).2 (sub _ _ hn.symm a)⟩
  have other {i j : V} (hi : i ∈ B₀) (hj : j ∈ B₁) : Missing D i j := by
    obtain ⟨ai,ei⟩ := mem_filter.mp hi
    obtain ⟨aj,ej⟩ := mem_filter.mp hj
    have hn : c i ≠ c j := by intro he; simp_all [E]
    exact ⟨fun h => hn (congrArg c h),fun a => ic _ (mem_filter.mp ai).2 _ (mem_filter.mp aj).2 (sub _ _ hn a),
      fun a => ic _ (mem_filter.mp aj).2 _ (mem_filter.mp ai).2 (sub _ _ hn.symm a)⟩
  have out₀ := between_zero (A := A₀) (B := A₁) (fun _ hi _ hj => (same hi hj).2.1)
  have out₁ := between_zero (A := B₀) (B := B₁) (fun _ hi _ hj => (other hi hj).2.1)
  have w₀ := between_full (A := A₀) (B := A₁) (fun _ hi _ hj => same hi hj)
  have w₁ := between_full (A := B₀) (B := B₁) (fun _ hi _ hj => other hi hj)
  have dAB (i j) (hi : i ∈ A) (hj : j ∈ B) : c i ≠ c j := fun e =>
    disjoint_left.mp dis (mem_filter.mp hi).2 (e.symm ▸ (mem_filter.mp hj).2)
  have coverCost : (eBetween D A₀ B₁ : ℝ) + eBetween D B₀ A₁ ≤ pivotCost A B E u v := by
    unfold eBetween
    rw [between_swap D.adj A₁ B₀]
    simp only [A₀,B₀,A₁,B₁,between,sum_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_zero,
      Nat.cast_one,pivotCost,← sum_add_distrib]
    apply sum_le_sum; intro i hi
    cases e₁ : E i v <;> simp only [Bool.false_eq_true,Bool.true_eq_false,
      ite_true,ite_false,zero_add,add_zero] <;>
      apply sum_le_sum <;> intro j hj <;> cases e₂ : E u j <;> cases e₃ : E i j <;>
      simp [bit] <;>
      have hn := dAB i j hi hj <;>
      have back := sub j i hn.symm <;> have front := sub i j hn <;> have ori := ot (c j) (c i) <;>
      simp_all [E,H] <;> split_ifs <;> simp_all
  have ha : A₀.card + A₁.card = A.card := by
    have h : A₀ = A.filter (fun i => ¬ E i v = true) := by ext; simp [A₀]
    rw [h,Nat.add_comm]; exact card_filter_add_card_filter_not ..
  have hb : B₀.card + B₁.card = B.card := by
    have h : B₁ = B.filter (fun j => ¬ E u j = true) := by ext; simp [B₁]
    rw [h]; exact card_filter_add_card_filter_not ..
  have hc' : pivotHoles A B E u v = (A₀.card:ℝ)*A₁.card+(B₀.card:ℝ)*B₁.card := by
    simp only [pivotHoles,col,row,bit_sum]
    change (A₁.card:ℝ)*(A.card-A₁.card)+(B₀.card:ℝ)*(B.card-B₀.card) = _
    rw [← ha,← hb]; push_cast; ring
  rw [hc'] at hh
  unfold eBetween uBetween
  rw [hP,hQ,four_parts _ split₀ split₁,four_parts _ split₀ split₁,out₀,out₁,w₀,w₁]
  have z : 2*(eBetween D A₀ B₁ + eBetween D B₀ A₁) ≤ A₀.card*A₁.card+B₀.card*B₁.card := by
    exact_mod_cast (show 2*((eBetween D A₀ B₁ : ℝ)+eBetween D B₀ A₁) ≤
      (A₀.card:ℝ)*A₁.card+B₀.card*B₁.card by linarith)
  unfold eBetween at z
  omega


private def around [Fintype V] [DecidableEq I] (G : SimpleGraph I) [DecidableRel G.Adj] (c : V → I) (K : Finset I) (i : I) :=
  (classUnion c K).filter (fun x => G.Adj i (c x))

private abbrev cell [Fintype V] [DecidableEq I] (c : V → I) (i : I) := fiber c univ i

/-- Under the strict degree inequalities a pair of distinct nonadjacent
classes has a common occupied neighbor. Thus any failure of bipartiteness
at a pivot already gives a shortest odd cycle of length five. -/
private theorem structure_of_dense [Fintype V] [DecidableEq I] (G : SimpleGraph I) [DecidableRel G.Adj]
    (tri : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a)
    (c : V → I) (K : Finset I) (ne : K.Nonempty)
    (dense : ∀ i ∈ K,(classUnion c K).card - (cell c i).card < 2*(around G c K i).card) :
    ∃ R C : Finset I, Disjoint R C ∧ R∪C=K ∧ R.Nonempty ∧ C.Nonempty ∧
      (∀ i ∈ R,∀ j ∈ R,¬ G.Adj i j) ∧ ∀ i ∈ C,∀ j ∈ C,¬ G.Adj i j := by
  classical
  let W := classUnion c K
  let N := around G c K
  have inside {i : I} (hi : i∈K) : cell c i ⊆ W := by
    intro v hv
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hv).2.symm ▸ hi⟩
  have common {i j : I} (hi : i∈K) (hj : j∈K) (hne : i≠j) (hh : ¬G.Adj i j) :
      ∃ l∈K,G.Adj i l ∧ G.Adj j l := by
    by_contra! h
    have di : Disjoint (N i) (N j) := by
      apply disjoint_left.mpr
      intro v hv hv'
      exact h (c v) (mem_filter.mp (mem_filter.mp hv).1).2 (mem_filter.mp hv).2 (mem_filter.mp hv').2
    have dc : Disjoint (cell c i) (cell c j) := by
      apply disjoint_left.mpr
      intro v hv hw
      exact hne ((mem_filter.mp hv).2.symm.trans (mem_filter.mp hw).2)
    have ds : Disjoint (N i ∪ N j) (cell c i ∪ cell c j) := by
      apply disjoint_left.mpr
      intro v hv hw
      rcases mem_union.mp hv with hv|hv <;> rcases mem_union.mp hw with hw|hw <;>
        have a := (mem_filter.mp hv).2 <;> rw [(mem_filter.mp hw).2] at a <;>
        first | exact G.loopless.irrefl _ a | exact hh a | exact hh (G.adj_symm a)
    have sub : (N i ∪ N j) ∪ (cell c i ∪ cell c j) ⊆ W :=
      union_subset (union_subset (filter_subset ..) (filter_subset ..)) (union_subset (inside hi) (inside hj))
    have cap := card_le_card sub
    rw [card_union_of_disjoint ds,card_union_of_disjoint di,card_union_of_disjoint dc] at cap
    have h₁ := dense i hi
    have h₂ := dense j hj
    change W.card - _ < 2*(N i).card at h₁
    change W.card - _ < 2*(N j).card at h₂
    omega
  let next : Fin 5 → Fin 5 := ![1,2,3,4,0]
  have noFive (s : Fin 5 → I) (inj : Function.Injective s) (mem : ∀ j,s j∈K)
      (edge : ∀ j,G.Adj (s j) (s (next j))) : False := by
    have holes : ∀ p : Fin 5 → Bool, (∀ j,p j=true → p (next j)=false) →
        (∑ j,if p j then 1 else 0) ≤ (2:ℕ) := by
      dsimp only [next]
      decide
    have deg : ∑ j,(N (s j)).card ≤ 2*W.card := by
      change (∑ j,(W.filter (fun v => G.Adj (s j) (c v))).card) ≤ _
      simp_rw [card_filter]
      rw [sum_comm]
      calc
        _ ≤ ∑ _v ∈ W,(2:ℕ) := by
          apply sum_le_sum; intro v _
          have h := holes (fun j => decide (G.Adj (s j) (c v))) (by
            intro j h
            simp only [decide_eq_true_eq,decide_eq_false_iff_not] at *
            intro h'
            exact tri _ _ _ (edge j) h' (G.adj_symm h))
          simpa using h
        _ = _ := by simp [mul_comm]
    have cells : ∑ j,(cell c (s j)).card ≤ W.card := by
      have eq (j : Fin 5) : cell c (s j) = W.filter (fun v => c v=s j) := by
        ext v
        by_cases he : c v=s j <;> simp [cell,fiber,W,classUnion,he,mem]
      simp_rw [eq,card_filter]
      rw [sum_comm]
      calc
        _ ≤ ∑ _v ∈ W,(1:ℕ) := by
          apply sum_le_sum; intro v _
          by_cases ex : ∃ j,c v=s j
          · obtain ⟨j,hj⟩ := ex
            rw [sum_eq_single j]
            · simp [hj]
            · intro l _ hn
              simp [show c v ≠ s l from fun he => hn (inj (he.symm.trans hj))]
            · simp
          · push Not at ex; simp [ex]
        _ = _ := by simp
    have lt (j : Fin 5) : (W.card:ℤ)-(cell c (s j)).card < 2*((N (s j)).card:ℤ) := by
      have d := dense (s j) (mem j)
      change W.card - _ < 2*(N (s j)).card at d
      have le := card_le_card (inside (mem j))
      omega
    have h := sum_lt_sum_of_nonempty (s := (univ : Finset (Fin 5))) univ_nonempty (fun j _ => lt j)
    simp only [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_sum,
      ← Nat.cast_sum] at h
    omega
  obtain ⟨i,hi⟩ := ne
  let R := K.filter (G.Adj i)
  let C := K \ R
  have nr : R.Nonempty := by
    have hd := dense i hi
    have hp : 0 < (N i).card := by dsimp [N]; omega
    obtain ⟨v,hv⟩ := card_pos.mp hp
    exact ⟨c v,mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hv).1).2,(mem_filter.mp hv).2⟩⟩
  have ic : i ∈ C := by simp [C,R,hi]
  refine ⟨R,C,Finset.disjoint_sdiff,union_sdiff_of_subset (filter_subset ..),nr,⟨i,ic⟩,?_,?_⟩
  · intro x hx y hy h
    exact tri _ _ _ (mem_filter.mp hx).2 h (G.adj_symm (mem_filter.mp hy).2)
  · intro x hx y hy a
    have hxK := (mem_sdiff.mp hx).1
    have hyK := (mem_sdiff.mp hy).1
    have ix : ¬ G.Adj i x := fun h => (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨hxK,h⟩)
    have iy : ¬ G.Adj i y := fun h => (mem_sdiff.mp hy).2 (mem_filter.mpr ⟨hyK,h⟩)
    have ix' : i ≠ x := fun h => iy (h.symm ▸ a)
    have iy' : i ≠ y := fun h => ix (h.symm ▸ G.adj_symm a)
    obtain ⟨s,hs,is',xs⟩ := common hi hxK ix' ix
    obtain ⟨t,ht,it',yt⟩ := common hi hyK iy' iy
    let cyc : Fin 5 → I := ![i,s,x,y,t]
    apply noFive cyc
    · intro k l
      have st : s≠t := fun h => tri _ _ _ a yt (h ▸ G.adj_symm xs)
      have sy : s≠y := fun h => iy (h ▸ is')
      have tx : t≠x := fun h => ix (h ▸ it')
      have ni := is'.ne
      have nj := xs.ne
      have nk := it'.ne
      have nl := yt.ne
      have na := a.ne
      fin_cases k <;> fin_cases l <;> simp [cyc] <;> grind
    · intro j
      fin_cases j <;> first | exact hi | exact hs | exact hxK | exact hyK | exact ht
    · intro j
      fin_cases j <;> first
        | exact is' | exact G.adj_symm xs | exact a | exact yt | exact G.adj_symm it'

private def Cheap [Fintype V] [DecidableEq V] [DecidableEq I] (D : Digraph V) [DecidableRel D.adj] (c : V → I) (K : Finset I) : Prop :=
  ∃ P Q : Finset I, Disjoint P Q ∧ P∪Q=K ∧ P.Nonempty ∧ Q.Nonempty ∧
    2*eBetween D (classUnion c P) (classUnion c Q) ≤ uBetween D (classUnion c P) (classUnion c Q)

private theorem cheap [Fintype V] [DecidableEq V] [DecidableEq I] (T : Digraph I) [DecidableRel T.adj] (D : Digraph V) [DecidableRel D.adj]
    (c : V → I) (ort : IsOriented T)
    (tri : ∀ i j l,(underlyingGraph T).Adj i j → (underlyingGraph T).Adj j l →
      ¬(underlyingGraph T).Adj l i)
    (sub : IsSubstitution T c D) (K : Finset I) (hk : 2 ≤ K.card)
    (occ : ∀ i∈K,(cell c i).Nonempty) : Cheap D c K := by
  classical
  let G := underlyingGraph T
  let W := classUnion c K
  by_cases dense : ∀ i∈K,W.card-(cell c i).card < 2*(around G c K i).card
  · obtain ⟨R,C,hd,hu,hr,hc,ir,ic⟩ :=
      structure_of_dense G tri c K (card_pos.mp (by omega)) dense
    have occupied {A : Finset I} (ha : A⊆K) (ne : A.Nonempty) : (classUnion c A).Nonempty := by
      obtain ⟨i,hi⟩ := ne
      obtain ⟨x,hx⟩ := occ i (ha hi)
      exact ⟨x,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2.symm ▸ hi⟩⟩
    change Cheap D c K
    rw [← hu]
    exact bip_cut T c D ort sub hd (occupied (hu ▸ subset_union_left) hr)
      (occupied (hu ▸ subset_union_right) hc)
      (fun i hi j hj h => ir i hi j hj (Or.inl h)) (fun i hi j hj h => ic i hi j hj (Or.inl h))
  · push Not at dense
    obtain ⟨i,hi,hd⟩ := dense
    let A := classUnion c {i}
    let B := classUnion c (K.erase i)
    let N := around G c K i
    have one : A = cell c i := by ext; simp [A,classUnion,cell,fiber]
    have unite : {i}∪K.erase i=K := by ext; simp; grind
    have dis : Disjoint ({i}:Finset I) (K.erase i) := by simp
    have partition : A ∪ B = W := (partUnion c).symm.trans (congrArg (classUnion c) unite)
    have dab : Disjoint A B := partDis c dis
    have sizes' : A.card+B.card = W.card := by rw [← partition,card_union_of_disjoint dab]
    have bd : 2*N.card ≤ B.card := by change 2*N.card ≤ _ at hd; rw [← one] at hd; omega
    have non : (K.erase i).Nonempty := card_pos.mp (by rw [card_erase_of_mem hi]; omega)
    have cx {x : V} (h : x∈A) : c x=i := by simpa [A,classUnion] using h
    have cy {y : V} (h : y∈B) : c y ≠ i := (mem_erase.mp (mem_filter.mp h).2).1
    have oriented {x y : V} (hx : x∈A) (hy : y∈B) (a : D.adj x y) : ¬ D.adj y x :=
      fun b => ort _ _ (sub _ _ (by rw [cx hx]; exact (cy hy).symm) a)
        (sub _ _ (by rw [cx hx]; exact cy hy) b)
    let f := eBetween D A B
    let g := eBetween D B A
    let h := uBetween D A B
    have counts : f+g+h = A.card*B.card := by
      unfold f g h eBetween uBetween
      rw [between_swap D.adj A B]
      unfold between; simp only [← sum_add_distrib]
      calc
        _ = ∑ x ∈ A,∑ _y ∈ B,(1:ℕ) := by
          apply sum_congr rfl; intro x hx
          apply sum_congr rfl; intro y hy
          have ne : x≠y := fun e => disjoint_left.mp dab hx (e.symm ▸ hy)
          by_cases a : D.adj x y
          · simp [a,oriented hx hy a,Missing]
          · by_cases b : D.adj y x <;> simp [a,b,ne,Missing]
        _ = _ := by simp
    have upper : f+g ≤ A.card*N.card := by
      unfold f g eBetween
      rw [between_swap D.adj A B]
      unfold between; simp only [← sum_add_distrib]
      calc
        _ ≤ ∑ _x ∈ A,(B.filter (fun y => y∈N)).card := by
          apply sum_le_sum; intro x hx
          rw [card_filter]
          apply sum_le_sum; intro y hy
          have memW := (mem_erase.mp (mem_filter.mp hy).2).2
          have e : c x ≠ c y := by rw [cx hx]; exact (cy hy).symm
          have ha (a : D.adj x y) : y∈N := mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,memW⟩,
            Or.inl (cx hx ▸ sub _ _ e a)⟩
          have hb (a : D.adj y x) : y∈N := mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,memW⟩,
            Or.inr (cx hx ▸ sub _ _ e.symm a)⟩
          by_cases a : D.adj x y
          · simp [a,ha a,oriented hx hy a]
          · by_cases b : D.adj y x <;> simp_all
        _ ≤ _ := by
          simp only [sum_const,nsmul_eq_mul]
          exact Nat.mul_le_mul_left _ (card_le_card fun y hy => (mem_filter.mp hy).2)
    have scale := Nat.mul_le_mul_left A.card bd
    by_cases fg : f≤g
    · exact ⟨{i},K.erase i,dis,unite,singleton_nonempty _,non,by
        change 2*f≤h; nlinarith only [scale,upper,counts,fg]⟩
    · exact ⟨K.erase i,{i},dis.symm,(union_comm ..).trans unite,non,singleton_nonempty _,by
        rw [holes_swap D A B]
        change 2*g≤h; nlinarith only [scale,upper,counts,lt_of_not_ge fg]⟩


private def price (D : Digraph V) [DecidableRel D.adj] (S : Finset V) (r : V → ℕ) : ℕ :=
  between (fun x y => D.adj x y ∧ r y ≤ r x) S S

private theorem beta_le_price [Fintype V] [DecidableEq V] (D : Digraph V) [DecidableRel D.adj] (r : V → ℕ) :
    beta D ≤ price D univ r := by
  let F := (univ : Finset (V × V)).filter (fun p => D.adj p.1 p.2 ∧ r p.2 ≤ r p.1)
  have hF : IsFeedbackSet D F := by
    refine ⟨fun _ h => (mem_filter.mp h).2.1,fun v h => ?_⟩
    have rises {x y : V} (h : D.adj x y ∧ (x,y) ∉ F) : r x < r y :=
      lt_of_not_ge fun h' => h.2 (mem_filter.mpr ⟨mem_univ _,h.1,h'⟩)
    have inc {x y : V} (a : Relation.TransGen (fun x y => D.adj x y ∧ (x,y) ∉ F) x y) :
        r x < r y := by
      induction a with
      | single h => exact rises h
      | tail _ a ih => exact ih.trans (rises a)
    exact (lt_irrefl _) (inc h)
  rw [beta_eq_minFeedbackArcSet]
  apply Nat.sInf_le
  exact ⟨F,hF,by simp only [price, F, card_filter, Fintype.sum_prod_type, between]⟩

private theorem base_price (D : Digraph V) [DecidableRel D.adj] (C : Finset V) :
    ∃ r : V → ℕ, price D C r = beta (induced D C) := by
  classical
  obtain ⟨π,hπ⟩ := beta_attained (induced D C)
  let r (x : V) := if h : x∈C then (π ⟨x,h⟩).val else 0
  have split (f : V → ℕ) : (∑ x : C,f x.val) = ∑ x ∈ C,f x := by
    simpa only [attach_eq_univ] using sum_attach C f
  refine ⟨r,?_⟩
  rw [← hπ,backward_card_between]
  let f (x y : V) : ℕ := if D.adj x y ∧ r y ≤ r x then 1 else 0
  calc
    price D C r = ∑ x : C, ∑ y ∈ C, f x y :=
      (split (fun x => ∑ y ∈ C, f x y)).symm
    _ = ∑ x : C, ∑ y : C, f x y :=
      sum_congr rfl (fun x _ => (split (f x)).symm)
    _ = _ := by
      apply sum_congr rfl; intro x _
      apply sum_congr rfl; intro y _
      by_cases he : x=y
      · subst y; simp [f,induced,D.irrefl]
      · have hne : π y ≠ π x := fun e => he (π.injective e).symm
        have rank (v : C) : r v = (π v).val := dite_eq_left v.property
        have cmp : (π y).val ≤ (π x).val ↔ π y < π x :=
          ⟨fun h => lt_of_le_of_ne (Fin.le_def.mpr h) hne, fun h => h.le⟩
        simp only [f, rank, induced, cmp]
        congr 1

private theorem concatenate [DecidableEq V] (D : Digraph V) [DecidableRel D.adj] {A B : Finset V}
    (dis : Disjoint A B) (r s : V → ℕ) :
    ∃ z : V → ℕ, price D (A∪B) z =
      price D A r + price D B s + eBetween D A B := by
  let z (x : V) := if x∈A then B.sup s+1+r x else s x
  let k (x y : V) := D.adj x y ∧ z y ≤ z x
  let _ : DecidableRel k := fun x y => inferInstanceAs (Decidable (D.adj x y ∧ z y ≤ z x))
  have nb {x : V} (h : x∈B) : x∉A := fun ha => disjoint_left.mp dis ha h
  have aa : between k A A = price D A r := by
    apply sum_congr rfl; intro x hx
    apply sum_congr rfl; intro y hy; simp [k,z,hx,hy]
  have bb : between k B B = price D B s := by
    apply sum_congr rfl; intro x hx
    apply sum_congr rfl; intro y hy; simp [k,z,nb hx,nb hy]
  have ab : between k A B = eBetween D A B := by
    apply sum_congr rfl; intro x hx
    apply sum_congr rfl; intro y hy
    have h : s y ≤ B.sup s+1+r x := by have := le_sup (f := s) hy; omega
    simp [k,z,hx,nb hy,h]
  have ba : between k B A = 0 := by
    apply between_zero
    intro x hx y hy a
    have h := a.2
    have h' := le_sup (f := s) hx
    simp [z,hy,nb hx] at h
    omega
  refine ⟨z,?_⟩
  change between k (A∪B) (A∪B) = _
  rw [four_parts _ dis dis,aa,bb,ab,ba]; omega

private def external [Fintype V] [DecidableEq V] [DecidableEq I] (D : Digraph V) [DecidableRel D.adj] (c : V → I) (A B : Finset I) :=
  between (fun x y => c x≠c y ∧ Missing D x y) (classUnion c A) (classUnion c B)

private theorem external_cross [Fintype V] [DecidableEq V] [DecidableEq I] (D : Digraph V) [DecidableRel D.adj] (c : V → I)
    {A B : Finset I} (hd : Disjoint A B) :
    external D c A B = uBetween D (classUnion c A) (classUnion c B) := by
  apply sum_congr rfl; intro x hx
  apply sum_congr rfl; intro y hy
  have ne : c x ≠ c y := fun e =>
    disjoint_left.mp hd (mem_filter.mp hx).2 (e.symm ▸ (mem_filter.mp hy).2)
  simp [ne]

private theorem recurse [Fintype V] [DecidableEq V] [DecidableEq I] (D : Digraph V) [DecidableRel D.adj] (c : V → I) (K : Finset I)
    (split : ∀ A⊆K,2≤A.card → Cheap D c A) :
    ∃ r : V → ℕ, 4*price D (classUnion c K) r ≤
      4*(∑ i ∈ K,beta (induced D (cell c i))) + external D c K K := by
  classical
  by_cases h : 2≤K.card
  · obtain ⟨P,Q,hd,hu,hp,hq,hcut⟩ := split K Subset.rfl h
    have pp : P ⊆ K := hu ▸ subset_union_left
    have qq : Q ⊆ K := hu ▸ subset_union_right
    have card := card_union_of_disjoint hd
    rw [hu] at card
    have lt₁ : P.card<K.card := by have := card_pos.mpr hq; omega
    have lt₂ : Q.card<K.card := by have := card_pos.mpr hp; omega
    obtain ⟨r,hr⟩ := recurse D c P (fun A ha => split A (ha.trans pp))
    obtain ⟨s,hs⟩ := recurse D c Q (fun A ha => split A (ha.trans qq))
    have dv := partDis c hd
    obtain ⟨z,hz⟩ := concatenate D dv r s
    have ext : external D c K K = external D c P P + external D c Q Q +
        2*uBetween D (classUnion c P) (classUnion c Q) := by
      rw [← hu]
      unfold external
      rw [partUnion,four_parts _ dv dv]
      have f := external_cross D c hd
      have b := external_cross D c hd.symm
      unfold external at f b
      rw [f,b,holes_swap D (classUnion c P) (classUnion c Q)]
      omega
    refine ⟨z,?_⟩
    rw [ext,← hu,partUnion,hz,sum_union hd]
    omega
  · by_cases emp : K=∅
    · subst K
      exact ⟨fun _ => 0,by simp [classUnion,price,between]⟩
    · obtain ⟨i,he⟩ := card_eq_one.mp (show K.card=1 by have := card_pos.mpr (nonempty_iff_ne_empty.mpr emp); omega)
      subst K
      obtain ⟨r,hr⟩ := base_price D (cell c i)
      have hc : classUnion c {i} = cell c i := by ext; simp [classUnion,cell,fiber]
      exact ⟨r,by rw [hc,hr,sum_singleton]; omega⟩
termination_by K.card

theorem theorem1_4 : Theorem1_4_SubstitutionStmt := by
  classical
  intro n k T c D d ori tri sub occ
  let K := univ.image c
  have whole : classUnion c K = univ := by ext; simp [K,classUnion]
  have inhabited (i : Fin k) (hi : i∈K) : (cell c i).Nonempty := by
    obtain ⟨x,_,hx⟩ := mem_image.mp hi
    exact ⟨x,mem_filter.mpr ⟨mem_univ _,hx⟩⟩
  have allCuts (A : Finset (Fin k)) (ha : A⊆K) (h : 2≤A.card) : Cheap D c A :=
    cheap T D c ori tri sub A h (fun i hi => inhabited i (ha hi))
  obtain ⟨P,Q,hd,hu,hp,hq,hcut⟩ := allCuts K Subset.rfl occ
  have cover : classUnion c P ∪ classUnion c Q = univ := by rw [← partUnion,hu,whole]
  have dis := partDis c hd
  have comp : (classUnion c P)ᶜ = classUnion c Q := by
    ext x
    have h := Finset.ext_iff.mp cover x
    have hh : x ∈ classUnion c P → x ∉ classUnion c Q := fun hP hQ => disjoint_left.mp dis hP hQ
    simp only [mem_union,mem_univ,iff_true,mem_compl] at *; tauto
  have ne {A : Finset (Fin k)} (h : A⊆K) (ha : A.Nonempty) : (classUnion c A).Nonempty := by
    obtain ⟨i,hi⟩ := ha
    obtain ⟨x,hx⟩ := inhabited i (h hi)
    exact ⟨x,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2.symm ▸ hi⟩⟩
  constructor
  · refine ⟨P,⟨ne (hu ▸ subset_union_left) hp,comp.symm ▸ ne (hu ▸ subset_union_right) hq⟩,?_⟩
    apply (min_le_left _ _).trans
    rw [QCut,eCut,uCut,comp]
    omega
  · obtain ⟨r,hr⟩ := recurse D c K allCuts
    have hb := beta_le_price D r
    have le : ∑ i ∈ K,beta (induced D (cell c i)) ≤ ∑ i,beta (induced D (cell c i)) :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
    unfold external at hr
    rw [whole] at hr
    unfold gammaExt
    simp only [cell] at hr le
    omega

end ReedPartition.TriangleFreeSub
