module

public import ReedPartition.Substitution
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Order.Interval.Finset.Fin

@[expose] public section

namespace ReedPartition.LocalOptima

open SpecGate Substitution Basic Finset
open scoped BigOperators

variable {n t : ℕ}

private def atPos (j : Fin 4) (i : Fin t) : Fin (4*t) :=
  ⟨4*i.val+j.val,by omega⟩

private theorem res_pos (j : Fin 4) (i : Fin t) : residue (atPos j i) = j := by
  apply Fin.ext
  simp [residue,atPos,Nat.add_mod]

private def grid (t : ℕ) : Fin t × Fin 4 ≃ Fin (4*t) where
  toFun p := atPos p.2 p.1
  invFun x := (⟨x.val/4,by omega⟩,residue x)
  left_inv p := by
    rcases p with ⟨i,j⟩
    apply Prod.ext
    · apply Fin.ext; change (4*i.val+j.val)/4 = i.val; omega
    · exact res_pos j i
  right_inv x := by apply Fin.ext; change 4*(x.val/4)+x.val%4=x.val; omega

private theorem sizes4 (t : ℕ) : sizes (residue (n := 4*t)) univ = fun _ => t := by
  funext j
  let C := fiber (residue (n := 4*t)) univ j
  let f (i : Fin t) : C := ⟨atPos j i,by simp [C,fiber,res_pos]⟩
  have bij : Function.Bijective f := by
    constructor
    · intro i l h
      apply Fin.ext
      have he := congrArg (fun x : C => x.val.val) h
      change 4*i.val+j.val = 4*l.val+j.val at he
      omega
    · rintro ⟨x,hx⟩
      have eq : residue x = j := (mem_filter.mp hx).2
      exact ⟨((grid t).symm x).1,Subtype.ext (by
        have h := (grid t).apply_symm_apply x
        change atPos (residue x) _ = x at h; simpa [eq] using h)⟩
  simpa [C,sizes] using (Fintype.card_congr (Equiv.ofBijective f bij)).symm

theorem gamma_cycle (t : ℕ) : gamma (cycleFour t) = 2*t^2 := by
  rw [gamma,holes_profile,sizes4]
  have hh : mass (Missing fourTemplate) (fun _ => t) (fun _ => t) = (2*t^2)*2 := by
    norm_num [mass,Missing,fourTemplate,Fin.sum_univ_succ]
    ring
  rw [hh,Nat.mul_div_cancel _ (by decide)]

theorem beta_cycle (t : ℕ) : beta (cycleFour t) = t^2 := by
  let v (p : Fin t × Fin t) : Fin 4 → Fin (4*t) :=
    ![atPos 0 p.1,atPos 1 p.2,atPos 2 p.1,atPos 3 p.2]
  let next : Fin 4 → Fin 4 := ![1,2,3,0]
  have arcs p j : (cycleFour t).adj (v p j) (v p (next j)) := by
    apply Or.inl
    fin_cases j <;> simp [v,next,res_pos,fourTemplate]
  have sep (p q : Fin t × Fin t) (i j : Fin 4) :
      v p i = v q j → v p (next i) = v q (next j) → p=q := by
    rcases p with ⟨a,b⟩; rcases q with ⟨c,d⟩
    fin_cases i <;> fin_cases j <;> simp [v,next,Fin.ext_iff,atPos,Prod.mk.injEq] <;> omega
  have lb := packing_lower (cycleFour t) (fun _ : Fin t × Fin t => 4) (fun _ => by decide)
    v (fun _ => next) arcs sep
  have ub := beta_le_maskOrder fourTemplate (residue (n := 4*t)) Fin.val Fin.val_injective
  rw [sizes4] at ub
  have val : mass (fun i j => fourTemplate.adj i j ∧ j.val < i.val) (fun _ => t) (fun _ => t) =
      t^2 := by
    norm_num [mass,Fin.sum_univ_succ,fourTemplate]
    ring
  exact le_antisymm (ub.trans_eq val) (by simpa [pow_two] using lb)

def trimmed (t L : ℕ) : Digraph (Fin (4*t)) where
  adj i j := (cycleFour t).adj i j ∧ (i < j ∨ j.val+L < i.val)
  irrefl i h := (cycleFour t).irrefl i h.1

instance (t L : ℕ) : DecidableRel (trimmed t L).adj := fun i j =>
  inferInstanceAs (Decidable ((cycleFour t).adj i j ∧ (i < j ∨ j.val + L < i.val)))

theorem trimmed_free (t L : ℕ) : IsThreeFree (trimmed t L) := by
  have hf := filled_threeFree fourTemplate (residue (n := 4*t)) (by decide)
  exact ⟨fun i j a b => hf.1 _ _ a.1 b.1,fun i j k a b c => hf.2 _ _ _ a.1 b.1 c.1⟩

private def sg (D : Digraph (Fin n)) [DecidableRel D.adj] (i j : Fin n) : ℤ :=
  (if D.adj i j then 1 else 0) - (if D.adj j i then 1 else 0)

private def pattern (x y : ℕ) : ℤ :=
  if x%4 = y%4 ∨ (x+1)%4 = y%4 then 1 else if (y+1)%4=x%4 then -1 else 0

private theorem sg_cycle {x y : Fin (4*t)} (h : x < y) :
    sg (cycleFour t) x y = pattern x.val y.val := by
  unfold sg pattern
  simp only [cycleFour,filled,fourTemplate,residue,Fin.mk.injEq,h,not_lt_of_gt h,
    and_true,and_false,or_false]
  split_ifs <;> omega

private theorem sg_trim {x y : Fin (4*t)} (h : x < y) (L : ℕ) :
    pattern x.val y.val ≤ sg (trimmed t L) x y := by
  rw [← sg_cycle h]
  have forward : (trimmed t L).adj x y ↔ (cycleFour t).adj x y :=
    ⟨fun a => a.1, fun a => ⟨a, Or.inl h⟩⟩
  simp only [sg, forward]
  apply sub_le_sub_left
  by_cases b : (trimmed t L).adj y x
  · rw [ite_eq_left b, ite_eq_left b.1]
  · rw [ite_eq_right b]
    split <;> decide

private theorem short_sign {x y : Fin (4*t)} (h : x < y) {L : ℕ} (near : y.val ≤ x.val+L) :
    0 ≤ sg (trimmed t L) x y := by
  have no : ¬ (trimmed t L).adj y x :=
    fun a => a.2.elim (not_lt_of_gt h) (not_lt_of_ge near)
  rw [sg, ite_eq_right no, sub_zero]
  split <;> decide

private theorem prefix4 (a : ℕ) (f : ℕ → ℤ) (period : ∀ j, f (j+4) = f j)
    (full : ∑ j ∈ range 4,f j = 1) :
    ∑ j ∈ range a,f j = (a/4:ℕ) + ∑ j ∈ range (a%4),f j := by
  induction a using Nat.strong_induction_on with
  | h a ih =>
    by_cases h : a < 4
    · simp [Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h]
    · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show 4 ≤ a by omega)
      have shift (j : ℕ) : f (4+j) = f j := (congrArg f (Nat.add_comm 4 j)).trans (period j)
      have hd : (4+k)/4 = k/4+1 := by omega
      have hm : (4+k)%4 = k%4 := by omega
      rw [sum_range_add, full]
      simp_rw [shift]
      rw [ih k (by omega), hd, hm, Nat.cast_add, Nat.cast_one]
      abel

private theorem offset_mod (p q k : ℕ) :
    pattern p (q+k) = pattern (p%4) (q%4+k) ∧
    pattern (q+k) p = pattern (q%4+k) (p%4) := by
  unfold pattern; constructor <;> split_ifs <;> omega

private theorem line_bound (p q m : ℕ) :
    (m/4 : ℕ) - (1:ℤ) ≤ ∑ j ∈ range m,pattern p (q+j) ∧
    (m/4 : ℕ) - (1:ℤ) ≤ ∑ j ∈ range m,pattern (q+j) p := by
  let u : Fin 4 := ⟨p%4,Nat.mod_lt _ (by decide)⟩
  let v : Fin 4 := ⟨q%4,Nat.mod_lt _ (by decide)⟩
  let r : Fin 4 := ⟨m%4,Nat.mod_lt _ (by decide)⟩
  have h : ∀ a b : Fin 4,
      (∑ j ∈ range 4,pattern a (b.val+j)) = 1 ∧ (∑ j ∈ range 4,pattern (b.val+j) a) = 1 ∧
      ∀ l : Fin 4, -1 ≤ ∑ j ∈ range l.val,pattern a (b.val+j) ∧
        -1 ≤ ∑ j ∈ range l.val,pattern (b.val+j) a := by decide
  obtain ⟨h₁,h₂,low⟩ := h u v
  simp_rw [(offset_mod p q _).1,(offset_mod p q _).2]
  rw [prefix4 m _ (fun j => by unfold pattern; split_ifs <;> omega) h₁,
      prefix4 m _ (fun j => by unfold pattern; split_ifs <;> omega) h₂]
  exact ⟨by simpa only [sub_eq_add_neg] using
      add_le_add (le_refl ((m/4 : ℕ) : ℤ)) (low r).1,
    by simpa only [sub_eq_add_neg] using
      add_le_add (le_refl ((m/4 : ℕ) : ℤ)) (low r).2⟩

private theorem right_prefix (p m : ℕ) : 0 ≤ ∑ j ∈ range m,pattern p (p+1+j) := by
  let r : Fin 4 := ⟨m%4,Nat.mod_lt _ (by decide)⟩
  let a : Fin 4 := ⟨p%4,Nat.mod_lt _ (by decide)⟩
  have hh : ∀ a : Fin 4, (∑ j ∈ range 4,pattern a (a.val+1+j)) = 1 ∧
      ∀ r : Fin 4, 0 ≤ ∑ j ∈ range r.val,pattern a (a.val+1+j) := by decide
  have eq (j) : pattern p (p+1+j) = pattern a (a.val+1+j) := by
    unfold pattern; dsimp [a]; split_ifs <;> omega
  simp_rw [eq]
  rw [prefix4 m _ (fun j => by unfold pattern; split_ifs <;> omega) (hh a).1]
  exact add_nonneg (by positivity) ((hh a).2 r)

private theorem pair_order {α : Type*} [Fintype α] [LinearOrder α] (f : α → α → ℤ)
    (noLoop : ∀ x, f x x = 0) :
    ∑ x, ∑ y,f x y = ∑ x, ∑ y,if x<y then f x y+f y x else 0 := by
  let h (x y : α) := if x<y then f x y else 0
  let g (x y : α) := if x<y then f y x else 0
  have he (x y) : f x y = h x y + g y x := by
    rcases lt_trichotomy x y with a | a | a
    · simp [h,g,a,not_lt_of_gt a]
    · subst y; simp [h,g,noLoop]
    · simp [h,g,a,not_lt_of_gt a]
  calc
    _ = (∑ x,∑ y,h x y) + ∑ x,∑ y,g y x := by simp_rw [he,sum_add_distrib]
    _ = (∑ x,∑ y,h x y) + ∑ x,∑ y,g x y := by rw [sum_comm (f := fun x y => g y x)]
    _ = _ := by simp [h,g,ite_add_zero,← sum_add_distrib]

private theorem change_cost (D : Digraph (Fin n)) [DecidableRel D.adj] (τ : Equiv.Perm (Fin n)) :
    (backwardArcs D τ : ℤ) - backwardArcs D (Equiv.refl _) =
      ∑ x, ∑ y, if x<y ∧ τ y<τ x then sg D x y else 0 := by
  rw [backward_card_between,backward_card_between]
  unfold between
  simp only [Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,Equiv.refl_apply,← sum_sub_distrib]
  rw [pair_order _ (fun x => by simp)]
  apply sum_congr rfl; intro x _
  apply sum_congr rfl; intro y _
  by_cases h : x<y
  · have neq := τ.injective.ne h.ne
    rcases lt_or_gt_of_ne neq with a | a <;> simp [sg,h,a,not_lt_of_gt h,not_lt_of_gt a]
    all_goals ring
  · simp [h]

private def segment (n a b : ℕ) : Finset (Fin n) := univ.filter (fun i => a ≤ i.val ∧ i.val < b)

private theorem segment_sum {M : Type*} [AddCommMonoid M] (a b : ℕ) (hb : b ≤ n)
    (f : ℕ → M) : ∑ i ∈ segment n a b,f i.val = ∑ j ∈ range (b-a),f (a+j) := by
  refine Finset.sum_bij' (s := segment n a b) (t := range (b-a))
    (fun (i : Fin n) _ => i.val-a)
    (fun j hj => (⟨a+j,by have := mem_range.mp hj; omega⟩ : Fin n)) ?_ ?_ ?_ ?_ ?_
  · intro i hi
    obtain ⟨h₁,h₂⟩ := (mem_filter.mp hi).2
    exact mem_range.mpr (show i.val-a < b-a by omega)
  · intro j hj
    have h := mem_range.mp hj
    exact mem_filter.mpr ⟨mem_univ _, show a ≤ a+j ∧ a+j < b by omega⟩
  · intro i hi
    exact Fin.ext (Nat.add_sub_of_le (mem_filter.mp hi).2.1)
  · intro j _
    exact Nat.add_sub_cancel_left a j
  · intro i hi
    exact congrArg f (Nat.add_sub_of_le (mem_filter.mp hi).2.1).symm

private theorem interval_stable (D : Digraph (Fin n)) [DecidableRel D.adj]
    (lb : ∀ x y : Fin n, x<y → pattern x.val y.val ≤ sg D x y) :
    IntervalReversalStable D (Equiv.refl _) := by
  intro τ a b rev
  obtain ⟨ab,bn,desc⟩ := rev
  change backwardArcs D (Equiv.refl _) ≤ backwardArcs D τ
  suffices h : (0:ℤ) ≤ (backwardArcs D τ : ℤ) - backwardArcs D (Equiv.refl _) by omega
  rw [change_cost]
  apply sum_nonneg
  intro x _
  have inv (y : Fin n) (h : x<y) : τ y < τ x ↔ a ≤ x.val ∧ y.val < b := by
    change (τ y).val < (τ x).val ↔ _
    rw [desc,desc]; split_ifs <;> omega
  by_cases ha : a ≤ x.val
  · calc
      0 ≤ ∑ j ∈ range (b-(x.val+1)),pattern x.val (x.val+1+j) := right_prefix _ _
      _ = ∑ y ∈ segment n (x.val+1) b,pattern x.val y.val := (segment_sum _ _ bn _).symm
      _ ≤ _ := by
        unfold segment
        rw [sum_filter]
        apply sum_le_sum
        intro y _
        by_cases h : x<y <;> by_cases hy : y.val<b <;>
          simp [h,hy,ha,inv,show (x.val+1 ≤ y.val) ↔ x<y by omega]
        exact lb _ _ h
  · have h (y : Fin n) : ¬ (x<y ∧ τ y<τ x) := fun h => ha ((inv y h.1).mp h.2).1
    simp [h]

private theorem cost_cycle (t : ℕ) : backwardArcs (cycleFour t) (Equiv.refl _) = 2*t^2-t := by
  let f (u v : Fin (4*t)) : ℕ := if (cycleFour t).adj u v ∧ v<u then 1 else 0
  have reindex (g : Fin (4*t) → ℕ) : ∑ u,g u = ∑ j : Fin t, ∑ i : Fin 4,g (atPos i j) := by
    exact ((grid t).sum_comp g).symm.trans
      (Fintype.sum_prod_type (fun p : Fin t × Fin 4 => g (atPos p.2 p.1)))
  have entry (i l : Fin 4) (j k : Fin t) :
      f (atPos i j) (atPos l k) =
        if fourTemplate.adj i l ∧ atPos l k < atPos i j then 1 else 0 := by
    by_cases ord : atPos l k < atPos i j
    · simp [f, cycleFour, filled, res_pos, ord, not_lt_of_gt ord]
    · simp [f, ord]
  have allArcs : (∑ i : Fin 4, ∑ l : Fin 4, if fourTemplate.adj i l then (1:ℕ) else 0) = 4 := by
    decide
  have backArcs : (∑ i : Fin 4, ∑ l : Fin 4,
      if fourTemplate.adj i l ∧ l < i then (1:ℕ) else 0) = 1 := by decide
  have tile (j k : Fin t) : (∑ i : Fin 4, ∑ l : Fin 4,f (atPos i j) (atPos l k)) =
      (if k<j then 4 else 0) + (if k=j then 1 else 0) := by
    simp only [entry]
    rcases lt_trichotomy k j with h | h | h
    · have H (i l : Fin 4) : atPos l k < atPos i j := by change 4*k.val+l.val < 4*j.val+i.val; omega
      simpa only [H, and_true, ite_eq_left h, ite_eq_right h.ne, add_zero] using allArcs
    · subst k
      have H (i l : Fin 4) : atPos l j < atPos i j ↔ l < i := by
        change 4*j.val+l.val < 4*j.val+i.val ↔ l.val < i.val
        omega
      simpa only [H, ite_eq_right (lt_irrefl j), ite_true, zero_add] using backArcs
    · have H (i l : Fin 4) : ¬atPos l k < atPos i j := by change ¬4*k.val+l.val < 4*j.val+i.val; omega
      simp [H,not_lt_of_gt h,h.ne.symm]
  have hcost : backwardArcs (cycleFour t) (Equiv.refl _) =
      ∑ j : Fin t, (4*j.val+1) := by
    rw [backward_card_between]
    change (∑ u, ∑ v,f u v) = _
    rw [reindex]
    apply sum_congr rfl
    intro j _
    simp_rw [reindex (f _)]
    rw [sum_comm]
    simp_rw [tile,sum_add_distrib]
    have ids : univ.filter (fun k : Fin t => k<j) = Iio j := by ext; simp
    rw [← sum_filter]
    simp [ids,mul_comm]
  rw [hcost,sum_add_distrib,← mul_sum]
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
  have hh := sum_range_id_mul_two t
  rw [Finset.sum_range (f := fun i => i)] at hh
  cases t with
  | zero => simp
  | succ t =>
    simp only [Nat.succ_sub_one] at hh
    apply Nat.eq_sub_of_add_eq
    nlinarith only [hh]

private def rect (a b u v : ℕ) : ℤ :=
  ∑ i ∈ range u, ∑ j ∈ range v,pattern (a+i) (b+j)

private theorem rect_bounds (a b u v : ℕ) (hu : 0<u) (hv : 0<v) :
    -9 ≤ rect a b u v ∧ (v/4:ℕ)-(1:ℤ) ≤ rect a b u v ∧
      (u/4:ℕ)-(1:ℤ) ≤ rect a b u v := by
  have hcol : (u:ℤ)*((v/4:ℕ)-(1:ℤ)) ≤ rect a b u v := by
    calc
      _ = ∑ _i ∈ range u, ((v/4:ℕ)-(1:ℤ)) := by simp only [sum_const, card_range, nsmul_eq_mul]
      _ ≤ _ := sum_le_sum fun i _ => (line_bound (a+i) b v).1
  have hrow : (v:ℤ)*((u/4:ℕ)-(1:ℤ)) ≤ rect a b u v := by
    unfold rect
    rw [sum_comm]
    calc
      _ = ∑ _j ∈ range v, ((u/4:ℕ)-(1:ℤ)) := by simp only [sum_const, card_range, nsmul_eq_mul]
      _ ≤ _ := sum_le_sum fun j _ => (line_bound (b+j) a u).2
  have crude : -((u*v:ℕ):ℤ) ≤ rect a b u v := by
    calc
      -((u*v:ℕ):ℤ) = ∑ _i ∈ range u, ∑ _j ∈ range v,(-1:ℤ) := by simp
      _ ≤ _ := sum_le_sum fun i _ => sum_le_sum fun j _ => by unfold pattern; split_ifs <;> decide
  have small : ((4 ≤ u ∨ 4 ≤ v) → 0 ≤ rect a b u v) := by
    rintro (h|h)
    · exact (mul_nonneg (by positivity) (by omega)).trans hrow
    · exact (mul_nonneg (by positivity) (by omega)).trans hcol
  have iu : (1:ℤ) ≤ u := by omega
  have iv : (1:ℤ) ≤ v := by omega
  by_cases h : 4 ≤ u ∨ 4 ≤ v
  · have nn := small h
    refine ⟨by omega,?_,?_⟩
    · by_cases h' : 4 ≤ v
      · nlinarith [mul_nonneg (sub_nonneg.mpr iu) (show 0 ≤ ((v/4:ℕ):ℤ)-1 by omega)]
      · omega
    · by_cases h' : 4 ≤ u
      · nlinarith [mul_nonneg (sub_nonneg.mpr iv) (show 0 ≤ ((u/4:ℕ):ℤ)-1 by omega)]
      · omega
  · push Not at h
    let i : Fin 4 := ⟨a%4,Nat.mod_lt _ (by decide)⟩
    let j : Fin 4 := ⟨b%4,Nat.mod_lt _ (by decide)⟩
    have hm : rect a b u v = rect i.val j.val u v := by
      apply sum_congr rfl; intro x _
      apply sum_congr rfl; intro y _
      unfold pattern; dsimp [i,j]; split_ifs <;> omega
    have test : ∀ a b m n : Fin 4, -1 ≤ rect a.val b.val m.val n.val := by decide
    have lo := test i j ⟨u,h.1⟩ ⟨v,h.2⟩
    change -1 ≤ rect i.val j.val u v at lo
    rw [← hm] at lo
    omega

def threshold (K : ℕ) := 4*(9*K*K+4)

private theorem segments_span {k : ℕ} (b : Fin (k+1) → ℕ) (mono : StrictMono b)
    {l m : Fin k} (lm : l ≤ m) (B : ℕ)
    (short : ∀ j : Fin k, l ≤ j → j ≤ m → b j.succ - b j.castSucc ≤ B) :
    b m.succ ≤ b l.castSucc + k*B := by
  let f (j : ℕ) := if h : j ≤ k then b ⟨j,by omega⟩ else 0
  have aux (j : ℕ) (hj : l.val ≤ j) (hj' : j ≤ m.val+1) :
      f j ≤ b l.castSucc + (j-l.val)*B := by
    induction j with
    | zero =>
      have hl : l.val=0 := by omega
      have eq : (⟨0,by omega⟩:Fin (k+1))=l.castSucc := Fin.ext hl.symm
      simp [f,eq]
    | succ j ih =>
      by_cases eq : j+1 = l.val
      · have hle : j+1 ≤ k := by omega
        have e : (⟨j+1,by omega⟩ : Fin (k+1)) = l.castSucc := Fin.ext eq
        calc
          f (j+1) = b ⟨j+1,by omega⟩ := dite_eq_left hle
          _ = b l.castSucc := congrArg b e
          _ ≤ _ := Nat.le_add_right _ _
      · have hj₁ : l.val ≤ j := by omega
        have hj₂ : j ≤ m.val := by omega
        let p : Fin k := ⟨j,by omega⟩
        have hs := short p hj₁ hj₂
        have ord := mono (Fin.castSucc_lt_succ (i := p))
        have h₀ := ih hj₁ (by omega)
        have hh : f j = b p.castSucc := dite_eq_left (show j ≤ k by omega)
        have hh' : f (j+1) = b p.succ := dite_eq_left (show j+1 ≤ k by omega)
        rw [hh] at h₀
        rw [hh',show j+1-l.val = (j-l.val)+1 by omega,Nat.add_mul]
        omega
  have h := aux (m.val+1) (by omega) le_rfl
  have he : f (m.val+1) = b m.succ := dite_eq_left (show m.val+1 ≤ k by omega)
  exact (he ▸ h).trans (Nat.add_le_add_left (Nat.mul_le_mul_right B (by omega)) _)

theorem block_stable (t K : ℕ) :
    BlockPermutationStable (trimmed t (K*threshold K)) (Equiv.refl _) K := by
  classical
  let D := trimmed t (K*threshold K)
  intro τ hτ
  obtain ⟨k,hk,b,mono,last,σ,inv⟩ := hτ
  let cell (l : Fin k) := segment (4*t) (b l.castSucc) (b l.succ)
  let width (l : Fin k) := b l.succ-b l.castSucc
  have width_pos l : 0 < width l := Nat.sub_pos_of_lt (mono (Fin.castSucc_lt_succ (i := l)))
  have endpoint (l : Fin k) : b l.succ ≤ 4*t := (mono.monotone (Fin.le_last _)).trans last
  have before {l m : Fin k} (h : l<m) : b l.succ ≤ b m.castSucc := mono.monotone (by
    change l.val+1 ≤ m.val; omega)
  have left {l m : Fin k} {x y : Fin (4*t)} (h : l<m) (hx : x∈cell l) (hy : y∈cell m) : x<y :=
    ((mem_filter.mp hx).2.2.trans_le (before h)).trans_le (mem_filter.mp hy).2.1
  have unique {l m : Fin k} {x : Fin (4*t)} (hx : x∈cell l) (hy : x∈cell m) : l=m := by
    rcases lt_trichotomy l m with h | h | h
    · exact (lt_irrefl x (left h hx hy)).elim
    · exact h
    · exact (lt_irrefl x (left h hy hx)).elim
  let P : Finset (Fin k × Fin k) := univ.filter fun p => p.1<p.2 ∧ σ p.2<σ p.1
  let score (p : Fin k × Fin k) := ∑ x ∈ cell p.1, ∑ y ∈ cell p.2,sg D x y
  have sumId : (∑ x, ∑ y, if x<y ∧ τ y<τ x then sg D x y else 0) = ∑ p ∈ P,score p := by
    let term (p : Fin k × Fin k) (x y : Fin (4*t)) :=
      if x∈cell p.1 ∧ y∈cell p.2 then sg D x y else 0
    have fiberSum (x y : Fin (4*t)) : (if x<y ∧ τ y<τ x then sg D x y else 0) =
        ∑ p ∈ P,term p x y := by
      by_cases h : x<y ∧ τ y<τ x
      · obtain ⟨l,m,hl,hm,hx,hy⟩ := (inv x y h.1).1 h.2
        have h₁ : x∈cell l := mem_filter.mpr ⟨mem_univ _,hx⟩
        have h₂ : y∈cell m := mem_filter.mpr ⟨mem_univ _,hy⟩
        rw [sum_eq_single_of_mem (l,m) (mem_filter.mpr ⟨mem_univ _,hl,hm⟩)]
        · simp [h,term,h₁,h₂]
        · rintro ⟨l',m'⟩ _ hn
          have : ¬ (x∈cell l' ∧ y∈cell m') :=
            fun hh => hn (Prod.ext (unique hh.1 h₁) (unique hh.2 h₂))
          simp [term,this]
      · rw [ite_eq_right h]
        symm
        apply sum_eq_zero
        rintro ⟨l,m⟩ hp
        obtain ⟨hl,hm⟩ := (mem_filter.mp hp).2
        have no : ¬ (x∈cell l ∧ y∈cell m) := by
          rintro ⟨hx,hy⟩
          have xy := left hl hx hy
          exact h ⟨xy,(inv x y xy).2 ⟨l,m,hl,hm,(mem_filter.mp hx).2,(mem_filter.mp hy).2⟩⟩
        simp [term,no]
    simp_rw [fiberSum]
    conv_lhs => arg 2; ext x; rw [sum_comm]
    rw [sum_comm]
    apply sum_congr rfl; intro p _
    simp only [score, cell, segment, term, sum_filter, mem_filter, mem_univ, true_and]
    apply sum_congr rfl
    intro x _
    by_cases hx : b p.1.castSucc ≤ x.val ∧ x.val < b p.1.succ
    · simp only [hx, true_and, ite_true]
    · simp only [hx, false_and, ite_false, sum_const_zero]
  have cmp (p : Fin k × Fin k) (hp : p∈P) :
      rect (b p.1.castSucc) (b p.2.castSucc) (width p.1) (width p.2) ≤ score p := by
    have hrect : (∑ x ∈ cell p.1, ∑ y ∈ cell p.2,pattern x.val y.val) =
        rect (b p.1.castSucc) (b p.2.castSucc) (width p.1) (width p.2) := by
      calc
        _ = ∑ x ∈ cell p.1, ∑ j ∈ range (width p.2), pattern x.val (b p.2.castSucc+j) :=
          sum_congr rfl (fun x _ => segment_sum (b p.2.castSucc) (b p.2.succ)
            (endpoint p.2) (pattern x.val))
        _ = _ := segment_sum (b p.1.castSucc) (b p.1.succ) (endpoint p.1)
          (fun x => ∑ j ∈ range (width p.2), pattern x (b p.2.castSucc+j))
    calc
      _ = ∑ x ∈ cell p.1, ∑ y ∈ cell p.2,pattern x.val y.val := hrect.symm
      _ ≤ _ := sum_le_sum fun _ hx => sum_le_sum fun _ hy =>
        sg_trim (left (mem_filter.mp hp).2.1 hx hy) _
  have crude p (hp : p∈P) : -9 ≤ score p := ((rect_bounds _ _ _ _
    (width_pos p.1) (width_pos p.2)).1).trans (cmp p hp)
  have total : 0 ≤ ∑ p ∈ P,score p := by
    by_cases long : ∃ p ∈ P, threshold K ≤ width p.1 ∨ threshold K ≤ width p.2
    · obtain ⟨p,hp,hl⟩ := long
      have big : (9*K*K:ℕ)+ (1:ℤ) ≤ score p := by
        obtain ⟨_,h₂,h₁⟩ := rect_bounds (b p.1.castSucc) (b p.2.castSucc) _ _
          (width_pos p.1) (width_pos p.2)
        have hc := cmp p hp
        rcases hl with hl|hl <;> unfold threshold at hl <;> omega
      have count : P.card ≤ K*K :=
        (card_le_univ P).trans (by simpa using Nat.mul_le_mul hk hk)
      have hsum := single_le_sum (s := P) (f := fun p => score p+9)
        (fun p hp => by linarith [crude p hp]) hp
      rw [sum_add_distrib] at hsum
      simp only [sum_const,nsmul_eq_mul] at hsum
      push_cast at big
      have hcount : (P.card:ℤ) ≤ K*K := by exact_mod_cast count
      linarith
    · push Not at long
      apply sum_nonneg
      rintro ⟨l,m⟩ hp
      obtain ⟨hl,hm⟩ := (mem_filter.mp hp).2
      have hmid j (jl : l≤j) (jm : j≤m) : width j ≤ threshold K := by
        rcases eq_or_lt_of_le jl with e | lt₁
        · subst j; exact ((long _ hp).1).le
        rcases eq_or_lt_of_le jm with e | lt₂
        · subst j; exact ((long _ hp).2).le
        by_cases h : σ j < σ l
        · exact ((long (l,j) (mem_filter.mpr ⟨mem_univ _,lt₁,h⟩)).2).le
        · exact ((long (j,m) (mem_filter.mpr ⟨mem_univ _,lt₂,hm.trans_le (le_of_not_gt h)⟩)).1).le
      have span := segments_span b mono hl.le (threshold K) hmid
      have scale := Nat.mul_le_mul_right (threshold K) hk
      apply sum_nonneg; intro x hx
      apply sum_nonneg; intro y hy
      apply short_sign (left hl hx hy)
      have h₁ := (mem_filter.mp hx).2.1
      have h₂ := (mem_filter.mp hy).2.2
      omega
  change backwardArcs D (Equiv.refl _) ≤ backwardArcs D τ
  have h := change_cost D τ
  rw [sumId] at h
  omega

private def lost (t L : ℕ) (x y : Fin (4*t)) := (cycleFour t).adj x y ∧ ¬ (trimmed t L).adj x y

private instance (t L : ℕ) : DecidableRel (lost t L) :=
  fun x y => inferInstanceAs (Decidable ((cycleFour t).adj x y ∧ ¬ (trimmed t L).adj x y))

private def deleted (t L : ℕ) := between (lost t L) univ univ

private theorem deleted_bound (t L : ℕ) : deleted t L ≤ 4*t*L := by
  unfold deleted between
  calc
    _ ≤ ∑ _x : Fin (4*t), L := by
      apply sum_le_sum; intro x _
      rw [← card_filter]
      have bounds (y : Fin (4*t)) (h : lost t L x y) : y.val < x.val ∧ x.val ≤ y.val+L := by
        have ne : x ≠ y := fun e => (cycleFour t).irrefl _ (e ▸ h.1)
        have a : ¬(x<y ∨ y.val+L<x.val) := fun e => h.2 ⟨h.1,e⟩
        have hne := Fin.val_ne_of_ne ne
        omega
      calc
        _ ≤ (range L).card := by
          apply card_le_card_of_injOn (fun y : Fin (4*t) => x.val-y.val-1)
          · intro y hy
            have hy' := bounds y (mem_filter.mp hy).2
            exact mem_range.mpr (show x.val-y.val-1 < L by omega)
          · intro y hy z hz he
            have hy' := bounds y (mem_filter.mp hy).2
            have hz' := bounds z (mem_filter.mp hz).2
            change x.val-y.val-1 = x.val-z.val-1 at he
            exact Fin.ext (by omega)
        _ = _ := card_range _
    _ = _ := by simp

private theorem trimmed_costs (t L : ℕ) {k : ℕ} (π : Fin (4*t) ≃ Fin k) :
    backwardArcs (trimmed t L) π ≤ backwardArcs (cycleFour t) π ∧
    backwardArcs (cycleFour t) π ≤ backwardArcs (trimmed t L) π + deleted t L := by
  have point (x y : Fin (4*t)) :
      (if (trimmed t L).adj x y ∧ π y < π x then (1:ℕ) else 0) ≤
        (if (cycleFour t).adj x y ∧ π y < π x then 1 else 0) ∧
      (if (cycleFour t).adj x y ∧ π y < π x then 1 else 0) ≤
        (if (trimmed t L).adj x y ∧ π y < π x then 1 else 0) +
        (if lost t L x y then 1 else 0) := by
    by_cases keep : (trimmed t L).adj x y
    · simp [lost,keep,keep.1]
    · by_cases arc : (cycleFour t).adj x y <;> by_cases back : π y < π x <;>
        simp [lost,keep,arc,back]
  simp only [backward_card_between, deleted, between, ← sum_add_distrib]
  exact ⟨sum_le_sum (fun x _ => sum_le_sum (fun y _ => (point x y).1)),
    sum_le_sum (fun x _ => sum_le_sum (fun y _ => (point x y).2))⟩

private theorem cost_trimmed (t L : ℕ) :
    backwardArcs (trimmed t L) (Equiv.refl _) + deleted t L = 2*t^2-t := by
  rw [← cost_cycle]
  simp only [backward_card_between,deleted,between,← sum_add_distrib,Equiv.refl_apply]
  apply sum_congr rfl; intro x _
  apply sum_congr rfl; intro y _
  by_cases keep : (trimmed t L).adj x y
  · simp [lost,keep,keep.1]
  · by_cases arc : (cycleFour t).adj x y
    · have back : y < x := by
        rcases lt_trichotomy x y with xy | he | yx
        · exact (keep ⟨arc, Or.inl xy⟩).elim
        · subst y
          exact ((cycleFour t).irrefl x arc).elim
        · exact yx
      simp [lost,keep,arc,back]
    · simp [lost,keep,arc]

private theorem gamma_trimmed (t L : ℕ) :
    gamma (trimmed t L) = 2*t^2+deleted t L := by
  have hh := (filled_threeFree fourTemplate (residue (n := 4*t)) (by decide)).1
  have h : uBetween (trimmed t L) univ univ = uBetween (cycleFour t) univ univ +
      deleted t L + deleted t L := by
    unfold deleted uBetween
    conv_rhs => rhs; rw [between_swap]
    unfold between
    simp only [← sum_add_distrib]
    apply sum_congr rfl; intro x _
    apply sum_congr rfl; intro y _
    by_cases e : x=y
    · subst y; simp [Missing,lost,(cycleFour t).irrefl]
    · have oriented : (cycleFour t).adj x y → ¬ (cycleFour t).adj y x := hh x y
      have forward : (trimmed t L).adj x y → (cycleFour t).adj x y := fun a => a.1
      have reverse : (trimmed t L).adj y x → (cycleFour t).adj y x := fun a => a.1
      by_cases a : (cycleFour t).adj x y <;> by_cases b : (cycleFour t).adj y x <;>
        by_cases c : (trimmed t L).adj x y <;> by_cases d : (trimmed t L).adj y x <;>
        simp_all [Missing, lost]
  rw [← gamma_cycle t]
  unfold gamma
  rw [h]; omega

theorem proposition7_1 : Proposition7_1_LocalOrderStmt := by
  constructor
  · intro t _
    refine ⟨Equiv.refl _,interval_stable _ (fun _ _ h => (sg_cycle h).ge),
      cost_cycle t,beta_cycle t,gamma_cycle t⟩
  · intro K _ ε hε N
    let L := K*threshold K
    obtain ⟨t, htMax⟩ := exists_nat_gt (max ((1 + 8 * (L : ℝ)) / ε) (N : ℝ))
    have ht : (1 + 8 * (L : ℝ)) / ε < t := (le_max_left _ _).trans_lt htMax
    have hNt : N < t := by exact_mod_cast (le_max_right _ _).trans_lt htMax
    have p : 0 < t := (Nat.zero_le N).trans_lt hNt
    let D := trimmed t L
    let h := deleted t L
    have gh : gamma D = 2*t^2+h := gamma_trimmed t L
    have ch : backwardArcs D (Equiv.refl _) + h = 2*t^2-t := cost_trimmed t L
    have bh : beta D ≤ t^2 ∧ t^2 ≤ beta D + h := by
      obtain ⟨π,hπ⟩ := beta_attained (cycleFour t)
      obtain ⟨σ,hσ⟩ := beta_attained D
      have x := (beta_le_backward D π).trans (trimmed_costs t L π).1
      have y := (beta_le_backward (cycleFour t) σ).trans (trimmed_costs t L σ).2
      change beta (cycleFour t) ≤ backwardArcs D σ + h at y
      rw [hπ, beta_cycle] at x
      rw [hσ, beta_cycle] at y
      exact ⟨x,y⟩
    have hp : 0 < gamma D := by rw [gh]; positivity
    refine ⟨4*t,D,inferInstance,Equiv.refl _,by omega,trimmed_free _ _,hp,
      interval_stable _ (fun _ _ hxy => sg_trim hxy L),block_stable t K,?_,?_⟩
    all_goals
      have tr : (0:ℝ) < t := by exact_mod_cast p
      have hr : (h:ℝ) ≤ 4*(t:ℝ)*L := by exact_mod_cast deleted_bound t L
      have hγ : (gamma D : ℝ) = 2*(t:ℝ)^2+h := by exact_mod_cast gh
      have gp : (0:ℝ) < gamma D := by exact_mod_cast hp
      have size := mul_lt_mul_of_pos_right ((div_lt_iff₀ hε).mp ht) tr
      have εh : 0 ≤ ε*(h:ℝ) := mul_nonneg hε.le (Nat.cast_nonneg h)
    · have big : t ≤ 2*t^2 := by nlinarith
      have eq : backwardArcs D (Equiv.refl _) + h + t = 2*t^2 := by omega
      have ec : (backwardArcs D (Equiv.refl _) : ℝ) + h + t = 2*(t:ℝ)^2 := by exact_mod_cast eq
      have upper : (backwardArcs D (Equiv.refl _) : ℝ) / (gamma D : ℝ) ≤ 1 := by
        apply (div_le_iff₀ gp).2
        rw [hγ]
        linarith only [ec, tr, Nat.cast_nonneg (α := ℝ) h]
      have lower : 1 - ε < (backwardArcs D (Equiv.refl _) : ℝ) / (gamma D : ℝ) := by
        apply (lt_div_iff₀ gp).2
        rw [hγ]
        nlinarith only [size, hr, ec, εh, tr]
      rw [abs_of_nonpos (sub_nonpos.mpr upper)]
      linarith only [lower]
    · have lo : (t:ℝ)^2 ≤ (beta D : ℝ)+h := by exact_mod_cast bh.2
      have hi : (beta D : ℝ) ≤ (t:ℝ)^2 := by exact_mod_cast bh.1
      rw [abs_lt,lt_sub_iff_add_lt,sub_lt_iff_lt_add]
      constructor
      · apply (lt_div_iff₀ gp).2
        rw [hγ]
        nlinarith [mul_nonneg (Nat.cast_nonneg L) tr.le]
      · apply (div_lt_iff₀ gp).2
        rw [hγ]
        nlinarith [mul_pos (mul_pos hε tr) tr, Nat.cast_nonneg (α := ℝ) h]

end ReedPartition.LocalOptima
