module

public import ReedPartition.Basic

@[expose] public section

namespace ReedPartition.EulerianLaplacian

open SpecGate Basic Finset
open scoped BigOperators

variable {V : Type*} [Fintype V]

private noncomputable def sign (D : Digraph V) [DecidableRel D.adj] (x y : V) : ℝ :=
  (if D.adj x y then 1 else 0) - (if D.adj y x then 1 else 0)

private theorem centered (D : Digraph V) [DecidableRel D.adj] (he : IsEulerian D) (x : V) :
    ∑ y, sign D x y = 0 := by
  simp only [sign, sum_sub_distrib, sub_eq_zero]
  have balance := he x
  simp only [eBetween, between, sum_singleton] at balance
  simpa only [Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero] using
    congrArg (Nat.cast : ℕ → ℝ) balance

private theorem row_norms (D : Digraph V) [DecidableRel D.adj] (ho : IsOriented D) :
    ∑ x, ∑ y, (sign D x y)^2 = 2 * (arcCount D : ℝ) := by
  let a (x y : V) : ℝ := if D.adj x y then 1 else 0
  have sq (x y : V) : (sign D x y)^2 = a x y + a y x := by
    by_cases h : D.adj x y
    · simp [sign,a,h,ho _ _ h]
    · by_cases h' : D.adj y x <;> simp [a,sign,h,h']
  simp_rw [sq,sum_add_distrib]
  have h : (∑ x, ∑ y, a y x) = ∑ x, ∑ y, a x y := sum_comm
  have m : (arcCount D : ℝ) = ∑ x, ∑ y, a x y := by simp [arcCount,between,a]
  rw [h,m,two_mul]

private noncomputable def sum₃ (f : V → V → V → ℝ) : ℝ := ∑ x, ∑ y, ∑ z, f x y z

private theorem sum₃_swap₁ (f : V → V → V → ℝ) :
    sum₃ (fun x y z => f y x z) = sum₃ f := sum_comm

private theorem sum₃_swap₂ (f : V → V → V → ℝ) :
    sum₃ (fun x y z => f x z y) = sum₃ f := sum_congr rfl (fun _ _ => sum_comm)

private theorem sum₃_rot (f : V → V → V → ℝ) :
    sum₃ (fun x y z => f z x y) = sum₃ f :=
  (sum₃_swap₂ (fun x y z => f y x z)).trans (sum₃_swap₁ f)

/-- Sort the distinguished vertex into its position among the other two.
Diagonal terms vanish. Both orientations of the unordered edge were summed. -/
private theorem sort_triples [LinearOrder V] (g : V → V → V → ℝ) (symm : ∀ x y z, g x y z = g x z y)
    (diag : ∀ x y, g x x y = 0) (loop : ∀ x y, g x y y = 0) :
    sum₃ g = 2*sum₃ (fun x y z =>
      if x < y ∧ y < z then g x y z + g y x z + g z x y else 0) := by
  let a (x y z : V) := if y < z then g x y z else 0
  let l (x y z : V) := if x < y ∧ y < z then g x y z else 0
  let m (x y z : V) := if x < y ∧ y < z then g y x z else 0
  let r (x y z : V) := if x < y ∧ y < z then g z x y else 0
  have split (x y z : V) : g x y z = a x y z + a x z y := by
    rcases lt_trichotomy y z with h | h | h
    · simp [a,h,not_lt_of_gt h]
    · subst z; simp [a,loop]
    · simp [a,h,not_lt_of_gt h,symm x y z]
  have order (x y z : V) : a x y z = l x y z + m y x z + r y z x := by
    by_cases e : y < z
    · rcases lt_trichotomy x y with h | h | h
      · simp [a,l,m,r,e,h,h.trans e,not_lt_of_gt h,not_lt_of_gt (h.trans e)]
      · subst y; simp [a,l,m,r,e,not_lt_of_gt e,diag]
      · rcases lt_trichotomy x z with h' | h' | h'
        · simp [a,l,m,r,h,h',e,not_lt_of_gt h,not_lt_of_gt h']
        · subst z; simp [a,l,m,r,e,not_lt_of_gt e,symm x y x,diag]
        · simp [a,l,m,r,h,h',e,not_lt_of_gt h,not_lt_of_gt h']
    · simp [a,l,m,r,e,show ¬ (y < x ∧ x < z) from fun h => e (h.1.trans h.2)]
  have h₁ : sum₃ g = 2*sum₃ a := by
    calc
      _ = sum₃ a + sum₃ (fun x y z => a x z y) := by
        unfold sum₃; simp_rw [split,sum_add_distrib]
      _ = _ := by rw [sum₃_swap₂ a, two_mul]
  have h₂ : sum₃ a = sum₃ l + sum₃ m + sum₃ r := by
    calc
      _ = sum₃ l + sum₃ (fun x y z => m y x z) + sum₃ (fun x y z => r y z x) := by
        unfold sum₃; simp_rw [order,sum_add_distrib]
      _ = _ := congrArg₂ (fun u v => sum₃ l + u + v)
        (sum₃_swap₁ m) (sum₃_rot (fun x y z => r y z x)).symm
  rw [h₁,h₂]
  congr 1
  unfold sum₃ l m r
  simp_rw [← sum_add_distrib]
  apply sum_congr rfl; intro x _
  apply sum_congr rfl; intro y _
  apply sum_congr rfl; intro z _
  split_ifs <;> ring

private theorem quad_sum (G : SimpleGraph V) [DecidableRel G.Adj] (f : V → ℝ) :
    laplacianQuadForm G f = (∑ i, ∑ j, if G.Adj i j then (f i - f j)^2 else 0) / 2 := by
  unfold laplacianQuadForm
  apply congrArg (fun z : ℝ => z / 2)
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  by_cases h : G.Adj i j <;> simp [h]

private def bitSign (a b : Bool) : ℤ :=
  (if a = true then 1 else 0) - (if b = true then 1 else 0)

private def bitEdge (a b : Bool) : ℕ := if a = true ∨ b = true then 1 else 0

private def bitEnergy (a b c d e f : Bool) : ℤ :=
  if a = true ∨ b = true then (bitSign c d - bitSign e f)^2 - 1 else 0

/-- The local contribution on three vertices depends on six arc indicators. -/
private theorem energy_table : ∀ a b c d e f : Bool,
    (a = true → ¬ b = true) → (c = true → ¬ d = true) → (e = true → ¬ f = true) →
    (a = true → c = true → ¬ f = true) → (d = true → b = true → ¬ e = true) →
    bitEnergy c d a b e f + bitEnergy e f b a c d + bitEnergy a b f e d c =
      (if bitEdge a b + bitEdge c d + bitEdge e f = 3 then (1 : ℤ) else 0) -
      (if bitEdge a b + bitEdge c d + bitEdge e f = 1 then 1 else 0) := by decide

private theorem row_energy [LinearOrder V] (D : Digraph V) [DecidableRel D.adj] (hf : IsThreeFree D) :
    ∑ v, laplacianQuadForm (underlyingGraph D) (sign D v) =
      (Fintype.card V : ℝ)*arcCount D + (t3 D : ℝ) - t1 D := by
  let G := underlyingGraph D
  let k (v i j : V) : ℝ := if G.Adj i j then (sign D v i-sign D v j)^2-1 else 0
  have sk v i j : k v i j = k v j i := by
    by_cases e : G.Adj i j
    · simpa only [k, ite_eq_left e, ite_eq_left (G.adj_symm e)] using
        congrArg (fun w : ℝ => w - 1) (sub_sq_comm (sign D v i) (sign D v j))
    · simp [k,e,show ¬ G.Adj j i from fun h => e (G.adj_symm h)]
  have diag i j : k i i j = 0 := by
    by_cases a : D.adj i j
    · simp [k,G,underlyingGraph,sign,a,D.irrefl,hf.1 _ _ a]
    · by_cases b : D.adj j i <;> simp [k,G,underlyingGraph,sign,a,b,D.irrefl]
  have sd := sort_triples k sk diag (fun i j => by simp [k,G,underlyingGraph,D.irrefl])
  let num (i j z : V) := edgeBit D i j + edgeBit D j z + edgeBit D i z
  have localVal (i j z : V) : k i j z + k j i z + k z i j =
      (if num i j z = 3 then (1 : ℝ) else 0) - (if num i j z = 1 then 1 else 0) := by
    let arc (x y : V) := decide (D.adj x y)
    have noDigon (x y : V) : arc x y = true → ¬ arc y x = true := by
      simpa only [arc, decide_eq_true_eq] using hf.1 x y
    have noTriangle (x y w : V) : arc x y = true → arc y w = true → ¬ arc w x = true := by
      simpa only [arc, decide_eq_true_eq] using hf.2 x y w
    have h := energy_table (arc i j) (arc j i) (arc j z) (arc z j) (arc i z) (arc z i)
      (noDigon i j) (noDigon j z) (noDigon i z) (noTriangle i j z) (noTriangle z j i)
    have hR := congrArg (Int.cast : ℤ → ℝ) h
    simp only [bitEnergy, bitSign, bitEdge, arc, decide_eq_true_eq, Int.cast_add, Int.cast_sub,
      Int.cast_ite, Int.cast_pow, Int.cast_one, Int.cast_zero] at hR
    simp only [k, G, sign, num, edgeBit, underlyingGraph]
    convert hR using 2 <;>
      by_cases hij : D.adj i j ∨ D.adj j i <;>
      by_cases hjz : D.adj j z ∨ D.adj z j <;>
      by_cases hiz : D.adj i z ∨ D.adj z i <;>
      norm_num [hij, hjz, hiz]
  have counts : sum₃ k = 2*((t3 D : ℝ)-t1 D) := by
    rw [sd]
    congr 1
    simp only [sum₃,t3,t1,tripleCount,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,
      Nat.cast_zero,← sum_sub_distrib]
    apply sum_congr rfl; intro i _
    apply sum_congr rfl; intro j _
    apply sum_congr rfl; intro z _
    by_cases ordered : i < j ∧ j < z
    · obtain ⟨hij, hjz⟩ := ordered
      simpa only [hij, hjz, true_and, ite_true, num] using localVal i j z
    · have excluded (m : ℕ) :
          ¬ (i < j ∧ j < z ∧ edgeBit D i j + edgeBit D j z + edgeBit D i z = m) :=
        fun h => ordered ⟨h.1, h.2.1⟩
      rw [ite_eq_right ordered, ite_eq_right (excluded 3), ite_eq_right (excluded 1), sub_zero]
  let A (i j : V) : ℝ := if G.Adj i j then 1 else 0
  have sq (i j : V) : A i j = (sign D i j)^2 := by
    by_cases a : D.adj i j
    · simp [A,G,sign,underlyingGraph,a,hf.1 _ _ a]
    · by_cases b : D.adj j i <;> simp [A,G,underlyingGraph,sign,a,b]
  have hA : ∑ i, ∑ j, A i j = 2*(arcCount D : ℝ) := by simp_rw [sq]; exact row_norms D hf.1
  have ent (v i j : V) : (if G.Adj i j then (sign D v i-sign D v j)^2 else 0) =
      k v i j + A i j := by by_cases e : G.Adj i j <;> simp [k,A,e]
  simp_rw [quad_sum (underlyingGraph D)]
  rw [← sum_div]
  change (∑ v, ∑ i, ∑ j, if G.Adj i j then (sign D v i - sign D v j) ^ 2 else 0) / 2 = _
  simp_rw [ent,sum_add_distrib]
  change (sum₃ k + ∑ _ : V, ∑ i, ∑ j, A i j)/2 = _
  rw [counts,hA]
  simp only [sum_const, card_univ, nsmul_eq_mul]
  ring

private theorem quad_nonneg (G : SimpleGraph V) (f : V → ℝ) : 0 ≤ laplacianQuadForm G f := by
  classical
  apply div_nonneg _ (by norm_num)
  apply sum_nonneg; intro i _
  apply sum_nonneg; intro j _
  split_ifs <;> positivity

theorem lambda_test (G : SimpleGraph V) (f : V → ℝ) (center : ∑ i,f i = 0)
    (hf : f ≠ 0) : lambda2 G * (∑ i,(f i)^2) ≤ laplacianQuadForm G f := by
  have pos : 0 < ∑ i,(f i)^2 := by
    have ex : ∃ i, f i ≠ 0 := by by_contra! h; exact hf (funext h)
    obtain ⟨i,hi⟩ := ex
    exact (sq_pos_of_ne_zero hi).trans_le (single_le_sum (fun j _ => sq_nonneg (f j)) (mem_univ i))
  apply (le_div_iff₀ pos).mp
  unfold lambda2
  refine csInf_le ?_ ?_
  · refine ⟨0,?_⟩
    rintro _ ⟨g,_,_,rfl⟩
    exact div_nonneg (quad_nonneg _ _) (sum_nonneg fun i _ => sq_nonneg (g i))
  · exact ⟨f,center,hf,rfl⟩

theorem proposition5_1 : Proposition5_1_TriplesStmt := by
  intro n D d he hf hm
  let G := underlyingGraph D
  have h (v : Fin n) : lambda2 G * (∑ i,(sign D v i)^2) ≤ laplacianQuadForm G (sign D v) := by
    by_cases hz : sign D v = 0
    · simp [hz,laplacianQuadForm]
    · exact lambda_test G _ (centered D he v) hz
  have bound := sum_le_sum (s := univ) (fun i _ => h i)
  rw [← mul_sum,row_norms D hf.1,row_energy D hf] at bound
  have mp : (0:ℝ) < arcCount D := by exact_mod_cast hm
  have den : 0 < 2*(arcCount D : ℝ) := by positivity
  change lambda2 G ≤ _
  rw [← sub_le_iff_le_add', le_div_iff₀ den]
  simp only [Fintype.card_fin] at bound
  nlinarith only [bound]


private def outs (D : Digraph V) [DecidableRel D.adj] (C : Finset V) (x : V) :=
  C.filter (D.adj x)

private def imbalance (D : Digraph V) [DecidableRel D.adj] (X : Finset V) (x : V) : ℤ :=
  (eBetween D {x} X : ℤ) - eBetween D X {x}

omit [Fintype V] in
private theorem divergence_test (D : Digraph V) [DecidableRel D.adj] (X : Finset V) (f : V → ℤ) :
    ∑ x ∈ X, imbalance D X x * f x =
      ∑ x ∈ X, ∑ y ∈ X, if D.adj x y then f x - f y else 0 := by
  let a (x y : V) : ℤ := if D.adj x y then 1 else 0
  have h x : imbalance D X x = (∑ y ∈ X, a x y) - ∑ y ∈ X, a y x := by
    simp only [imbalance, eBetween, between, sum_singleton, a, Nat.cast_sum, Nat.cast_ite,
      Nat.cast_one, Nat.cast_zero]
  simp_rw [h,sub_mul,sum_mul,sum_sub_distrib]
  rw [sum_comm (f := fun x y => a y x * f x)]
  simp only [← sum_sub_distrib]
  apply sum_congr rfl; intro x _
  apply sum_congr rfl; intro y _
  by_cases ha : D.adj x y <;> simp [a,ha]

variable [DecidableEq V]

private theorem join_swap (D : Digraph V) {X Y : Finset V} (hj : IsCompleteJoin D X Y) :
    IsCompleteJoin D Y X :=
  ⟨hj.1.symm,(union_comm ..).trans hj.2.1,fun _ hy _ hx => (underlyingGraph D).adj_symm (hj.2.2 _ hx _ hy)⟩

private theorem side_balance (D : Digraph V) [DecidableRel D.adj] {X Y : Finset V}
    (he : IsEulerian D) (hf : IsThreeFree D) (hj : IsCompleteJoin D X Y) :
    (∀ x ∈ X, 2*(outs D Y x).card = Y.card) ∧
    ∀ x ∈ X, ∀ y ∈ X, (underlyingGraph D).Adj x y → outs D Y x = outs D Y y := by
  let d := imbalance D X
  have form (x : V) (hx : x ∈ X) : d x = (Y.card : ℤ) - 2*(outs D Y x).card := by
    have sumPart (f : V → ℕ) : ∑ y, f y = (∑ y ∈ X, f y) + ∑ y ∈ Y, f y := by
      rw [← hj.2.1,sum_union hj.1]
    have comp : (outs D Y x).card + eBetween D Y {x} = Y.card := by
      simp only [outs,card_filter,between,sum_singleton,← sum_add_distrib]
      calc
        _ = ∑ _y ∈ Y, (1:ℕ) := by
          apply sum_congr rfl
          intro y hy
          rcases hj.2.2 x hx y hy with h | h <;> simp [h,hf.1 _ _ h]
        _ = _ := by simp
    have h := he x
    simp only [between,sum_singleton] at h
    rw [sumPart (fun y => if D.adj x y then 1 else 0),
      sumPart (fun y => if D.adj y x then 1 else 0)] at h
    simp only [d,imbalance,outs,card_filter,between,sum_singleton] at *
    omega
  have nested (x : V) (_hx : x ∈ X) (y : V) (_hy : y ∈ X) (a : D.adj x y) :
      outs D Y y ⊆ outs D Y x := by
    intro z hz
    obtain ⟨hzY,b⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨hzY,(hj.2.2 _ _hx _ hzY).resolve_right (hf.2 _ _ _ a b)⟩
  have mon (x : V) (hx : x ∈ X) (y : V) (hy : y ∈ X) (a : D.adj x y) : d x ≤ d y := by
    rw [form x hx,form y hy]
    have h := card_le_card (nested x hx y hy a)
    omega
  have test := divergence_test D X d
  have neg : (∑ x ∈ X, d x*d x) ≤ 0 := by
    rw [show (∑ x ∈ X, d x*d x) = _ from test]
    apply sum_nonpos; intro x hx
    apply sum_nonpos; intro y hy
    split_ifs with a
    · exact sub_nonpos.mpr (mon x hx y hy a)
    · rfl
  have bal (x : V) (hx : x ∈ X) : 2*(outs D Y x).card = Y.card := by
    have h := single_le_sum (f := fun x => d x*d x) (fun i _ => mul_self_nonneg (d i)) hx
    have hz : d x = 0 := by nlinarith
    have hh := form x hx
    omega
  refine ⟨bal,fun x hx y hy a => ?_⟩
  have eq : (outs D Y x).card = (outs D Y y).card := by
    have := bal x hx; have := bal y hy; omega
  rcases a with a | a
  · exact (eq_of_subset_of_card_le (nested x hx y hy a) eq.le).symm
  · exact eq_of_subset_of_card_le (nested y hy x hx a) eq.ge

private noncomputable def internalEnergy (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) (f : V → ℝ) :=
  ∑ i ∈ A, ∑ j ∈ A, if G.Adj i j then (f i-f j)^2 else 0

private theorem join_energy (D : Digraph V) [DecidableRel D.adj] {X Y : Finset V}
    (join : IsCompleteJoin D X Y) (f : V → ℝ) :
    2*laplacianQuadForm (underlyingGraph D) f =
      internalEnergy (underlyingGraph D) X f + internalEnergy (underlyingGraph D) Y f +
      2*((Y.card:ℝ)*(∑ x ∈ X,(f x)^2) + (X.card:ℝ)*(∑ y ∈ Y,(f y)^2) -
        2*(∑ x ∈ X,f x)*(∑ y ∈ Y,f y)) := by
  let G := underlyingGraph D
  let K (x y : V) : ℝ := if G.Adj x y then (f x-f y)^2 else 0
  have part (g : V → ℝ) : ∑ x,g x = (∑ x ∈ X,g x) + ∑ y ∈ Y,g y := by
    rw [← join.2.1,sum_union join.1]
  have hcross : (∑ x ∈ X, ∑ y ∈ Y, K x y) =
      (Y.card:ℝ)*(∑ x ∈ X,(f x)^2) + (X.card:ℝ)*(∑ y ∈ Y,(f y)^2) -
        2*(∑ x ∈ X,f x)*(∑ y ∈ Y,f y) := by
    calc
      _ = ∑ x ∈ X, ∑ y ∈ Y, (f x^2 + f y^2 - 2*f x*f y) := by
        apply sum_congr rfl; intro x hx
        apply sum_congr rfl; intro y hy
        have h : G.Adj x y := join.2.2 _ hx _ hy
        simp only [K, ite_eq_left h]
        ring
      _ = _ := by
        simp_rw [sum_sub_distrib,sum_add_distrib,← mul_sum]
        simp [← sum_mul,← mul_sum,mul_assoc]
  have swap : (∑ y ∈ Y, ∑ x ∈ X,K y x) = ∑ x ∈ X, ∑ y ∈ Y,K x y := by
    rw [sum_comm]
    apply sum_congr rfl; intro x hx
    apply sum_congr rfl; intro y hy
    have h : G.Adj x y := join.2.2 _ hx _ hy
    simpa only [K, ite_eq_left h, ite_eq_left (G.adj_symm h)] using sub_sq_comm (f y) (f x)
  rw [quad_sum (underlyingGraph D)]
  change 2*((∑ x,∑ y,K x y)/2) = _
  rw [part (fun x => ∑ y,K x y)]
  simp_rw [part (K _),sum_add_distrib]
  rw [swap,hcross]
  change _ = (∑ x ∈ X,∑ y ∈ X,K x y) + (∑ x ∈ Y,∑ y ∈ Y,K x y) + _
  ring

private theorem half_eigenvector (D : Digraph V) [DecidableRel D.adj] {X Y A : Finset V}
    (hj : IsCompleteJoin D X Y) (hx : 0 < X.card) (ha : A ⊆ X) (half : 2*A.card = X.card)
    (stable : ∀ x ∈ X, ∀ y ∈ X, (underlyingGraph D).Adj x y → (x ∈ A ↔ y ∈ A)) :
    ∃ f : V → ℝ, (∑ x,f x) = 0 ∧ f ≠ 0 ∧ (∑ x,(f x)^2) = X.card ∧
      laplacianQuadForm (underlyingGraph D) f = (Y.card : ℝ)*X.card := by
  let f (x : V) : ℝ := if x ∈ A then 1 else if x ∈ X then -1 else 0
  have fy (y : V) (hy : y ∈ Y) : f y = 0 := by
    have hn : y ∉ X := fun h => disjoint_left.mp hj.1 h hy
    have hnA : y ∉ A := fun h => hn (ha h)
    simp [f,hnA,hn]
  have sx : ∑ x ∈ X, f x = 0 := by
    have h : ∑ x ∈ X, f x = ∑ x ∈ X, (2*(if x ∈ A then (1:ℝ) else 0)-1) := by
      apply sum_congr rfl
      intro x hx'
      by_cases h : x ∈ A <;> norm_num [f,h,hx']
    have eq : X.filter (fun x => x ∈ A) = A := by
      ext x
      exact mem_filter.trans (and_iff_right_of_imp (fun hA => ha hA))
    have hc : 2 * (A.card : ℝ) = X.card := by exact_mod_cast half
    rw [h,sum_sub_distrib,← mul_sum,← sum_filter]
    simp [eq,hc]
  have sy : ∑ y ∈ Y,f y = 0 := sum_eq_zero fy
  have nx : ∑ x ∈ X,(f x)^2 = X.card := by
    calc
      _ = ∑ _x ∈ X,(1:ℝ) := by
        apply sum_congr rfl
        intro x hx'
        by_cases h : x ∈ A <;> simp [f,h,hx']
      _ = _ := by simp
  have ny : ∑ y ∈ Y,(f y)^2 = 0 := sum_eq_zero (fun y hy => by simp [fy y hy])
  have part (g : V → ℝ) : ∑ x,g x = (∑ x ∈ X,g x) + ∑ y ∈ Y,g y := by
    rw [← hj.2.1,sum_union hj.1]
  have norm : ∑ x,(f x)^2 = X.card := by rw [part,nx,ny,add_zero]
  refine ⟨f,by rw [part f,sx,sy,add_zero],?_,norm,?_⟩
  · intro h
    have pos : (0 : ℝ) < X.card := by exact_mod_cast hx
    apply pos.ne'
    calc
      (X.card : ℝ) = ∑ x, (f x)^2 := norm.symm
      _ = 0 := by simp [h]
  · have ix : internalEnergy (underlyingGraph D) X f = 0 := by
      apply sum_eq_zero; intro x h₁
      apply sum_eq_zero; intro y h₂
      by_cases a : (underlyingGraph D).Adj x y
      · simp [f,a,h₁,h₂,(stable _ h₁ _ h₂ a)]
      · simp [a]
    have iy : internalEnergy (underlyingGraph D) Y f = 0 := by
      apply sum_eq_zero; intro x h₁
      apply sum_eq_zero; intro y h₂
      simp [fy x h₁,fy y h₂]
    have h := join_energy D hj f
    rw [ix,iy,nx,ny,sx,sy] at h
    linarith

private theorem gap {n : ℕ} (D : Digraph (Fin n)) [DecidableRel D.adj] {X Y A B : Finset (Fin n)}
    (hj : IsCompleteJoin D X Y) (hx : 0 < X.card) (hy : 0 < Y.card)
    (ha : A ⊆ X) (hb : B ⊆ Y) (hA : 2*A.card = X.card) (hB : 2*B.card = Y.card)
    (sa : ∀ x ∈ X, ∀ y ∈ X, (underlyingGraph D).Adj x y → (x ∈ A ↔ y ∈ A))
    (sb : ∀ x ∈ Y, ∀ y ∈ Y, (underlyingGraph D).Adj x y → (x ∈ B ↔ y ∈ B)) :
    lambda2 (underlyingGraph D) = min (X.card:ℝ) (Y.card:ℝ) := by
  let G := underlyingGraph D
  obtain ⟨f,hf,fn,nf,ef⟩ := half_eigenvector D hj hx ha hA sa
  obtain ⟨g,hg,gn,ng,eg⟩ := half_eigenvector D (join_swap D hj) hy hb hB sb
  have px : (0:ℝ) < X.card := by exact_mod_cast hx
  have py : (0:ℝ) < Y.card := by exact_mod_cast hy
  apply le_antisymm
  · have h₁ := lambda_test G f hf fn
    have h₂ := lambda_test G g hg gn
    rw [nf,ef] at h₁; rw [ng,eg] at h₂
    exact le_min ((mul_le_mul_iff_left₀ py).mp h₂) ((mul_le_mul_iff_left₀ px).mp h₁)
  · unfold lambda2
    refine le_csInf ?_ ?_
    · exact ⟨_,f,hf,fn,rfl⟩
    rintro _ ⟨v,cv,vn,rfl⟩
    have norm : 0 < ∑ x,(v x)^2 := by
      by_contra! h
      apply vn
      funext x
      have h' := single_le_sum (f := fun j => (v j)^2) (fun j _ => sq_nonneg _) (mem_univ x)
      change v x = 0
      nlinarith
    apply (le_div_iff₀ norm).2
    have part (u : Fin n → ℝ) : ∑ x,u x = (∑ x ∈ X,u x) + ∑ y ∈ Y,u y := by
      rw [← hj.2.1,sum_union hj.1]
    rw [part] at cv ⊢
    have summ : ∑ y ∈ Y,v y = -(∑ x ∈ X,v x) := by linarith
    have nonneg (C : Finset (Fin n)) : 0 ≤ internalEnergy G C v :=
      sum_nonneg fun i _ => sum_nonneg fun j _ => by split_ifs <;> positivity
    have e := join_energy D hj v
    rw [summ] at e
    have xpart := mul_le_mul_of_nonneg_right (min_le_right (X.card:ℝ) (Y.card:ℝ))
      (sum_nonneg (s := X) (fun i _ => sq_nonneg (v i)))
    have ypart := mul_le_mul_of_nonneg_right (min_le_left (X.card:ℝ) (Y.card:ℝ))
      (sum_nonneg (s := Y) (fun i _ => sq_nonneg (v i)))
    nlinarith [nonneg X,nonneg Y,sq_nonneg (∑ x ∈ X,v x)]

omit [Fintype V] [DecidableEq V] in
private theorem edgeCross (D : Digraph V) [DecidableRel D.adj] (ho : IsOriented D)
    (X Y : Finset V) :
    eBetween D X Y + eBetween D Y X = between (underlyingGraph D).Adj X Y := by
  unfold eBetween
  rw [between_swap D.adj X Y]
  unfold between
  simp only [← sum_add_distrib]
  apply sum_congr rfl; intro x _
  apply sum_congr rfl; intro y _
  by_cases a : D.adj x y
  · simp [underlyingGraph,a,ho _ _ a]
  · by_cases b : D.adj y x <;> simp [a,b,underlyingGraph]

private theorem cross_four {n : ℕ} (D : Digraph (Fin n)) [DecidableRel D.adj]
    {X Y A B : Finset (Fin n)} (hj : IsCompleteJoin D X Y) (ha : A ⊆ X) (hb : B ⊆ Y)
    (sa : ∀ x ∈ X, ∀ y ∈ X, (underlyingGraph D).Adj x y → (x ∈ A ↔ y ∈ A))
    (sb : ∀ x ∈ Y, ∀ y ∈ Y, (underlyingGraph D).Adj x y → (x ∈ B ↔ y ∈ B)) :
    between (underlyingGraph D).Adj (A ∪ B) (A ∪ B)ᶜ =
      A.card*(Y.card-B.card) + B.card*(X.card-A.card) := by
  have hab := hj.1.mono ha hb
  have hd : Disjoint (X \ A) (Y \ B) := hj.1.mono sdiff_subset sdiff_subset
  have comp : (A ∪ B)ᶜ = (X \ A) ∪ (Y \ B) := by
    ext x
    have h : x ∈ X ∨ x ∈ Y := mem_union.mp (by rw [hj.2.1]; exact mem_univ x)
    have hx := @ha x
    have hy := @hb x
    have dis : x ∈ X → x ∉ Y := fun hx hy => disjoint_left.mp hj.1 hx hy
    simp only [mem_compl,mem_union,mem_sdiff]; tauto
  let G := underlyingGraph D
  rw [comp]
  have inner {C U : Finset (Fin n)} (sub : U ⊆ C)
      (stable : ∀ x ∈ C, ∀ y ∈ C,G.Adj x y → (x ∈ U ↔ y ∈ U)) (x) (hx : x ∈ U) :
      (∑ y ∈ C \ U, if G.Adj x y then 1 else 0) = (0:ℕ) := by
    apply sum_eq_zero
    intro y hy
    obtain ⟨hyC,hyU⟩ := mem_sdiff.mp hy
    exact ite_eq_right (fun h => hyU ((stable x (sub hx) y hyC h).mp hx))
  have rowX (x) (hx : x ∈ A) : (∑ y ∈ (X \ A) ∪ (Y \ B), if G.Adj x y then 1 else 0) =
      Y.card - B.card := by
    rw [sum_union hd,inner ha sa x hx,zero_add,← card_sdiff_of_subset hb]
    apply Eq.trans _ (Finset.card_eq_sum_ones _).symm
    apply sum_congr rfl; intro y hy; simp [G,hj.2.2 _ (ha hx) _ (mem_sdiff.mp hy).1]
  have rowY (x) (hx : x ∈ B) : (∑ y ∈ (X \ A) ∪ (Y \ B), if G.Adj x y then 1 else 0) =
      X.card - A.card := by
    rw [sum_union hd,inner hb sb x hx,add_zero,← card_sdiff_of_subset ha]
    apply Eq.trans _ (Finset.card_eq_sum_ones _).symm
    apply sum_congr rfl; intro y hy
    simp [G,(join_swap D hj).2.2 _ (hb hx) _ (mem_sdiff.mp hy).1]
  change (∑ x ∈ A ∪ B, ∑ y ∈ (X \ A) ∪ (Y \ B), if G.Adj x y then 1 else 0) = _
  rw [sum_union hab,sum_congr rfl rowX,sum_congr rfl rowY]
  simp

theorem theorem1_5 : Theorem1_5_EulerianJoinStmt := by
  intro n D d X Y he hf hj hx hy
  obtain ⟨x,hx'⟩ := card_pos.mp hx
  obtain ⟨y,hy'⟩ := card_pos.mp hy
  obtain ⟨bx,sx⟩ := side_balance D he hf hj
  obtain ⟨by',sy⟩ := side_balance D he hf (join_swap D hj)
  let A := outs D X y
  let B := outs D Y x
  have sa : A ⊆ X := filter_subset _ _
  have sb : B ⊆ Y := filter_subset _ _
  have hA : 2*A.card = X.card := by' y hy'
  have hB : 2*B.card = Y.card := bx x hx'
  have invariant {U W : Finset (Fin n)} (join : IsCompleteJoin D U W)
      (h : ∀ i ∈ U, ∀ j ∈ U,(underlyingGraph D).Adj i j → outs D W i = outs D W j)
      {v : Fin n} (hv : v ∈ W) (i) (hi : i ∈ U) (j) (hj' : j ∈ U)
      (ij : (underlyingGraph D).Adj i j) :
      i ∈ outs D U v ↔ j ∈ outs D U v := by
    have iff := Finset.ext_iff.mp (h i hi j hj' ij) v
    simp [outs,hv] at iff
    have ai := join.2.2 i hi v hv
    have aj := join.2.2 j hj' v hv
    simp [outs,hi,hj']
    change D.adj i v ∨ D.adj v i at ai
    change D.adj j v ∨ D.adj v j at aj
    have h₁ := hf.1 i v
    have h₂ := hf.1 j v
    tauto
  have sA := invariant hj sx hy'
  have sB := invariant (join_swap D hj) sy hx'
  refine ⟨⟨A.card,by omega⟩,⟨B.card,by omega⟩,?_,gap D hj hx hy sa sb hA hB sA sB⟩
  let S := A ∪ B
  have hn : X.card + Y.card = n := by simp [← card_union_of_disjoint hj.1,hj.2.1]
  have hs : S.card = A.card+B.card := card_union_of_disjoint (hj.1.mono sa sb)
  have half : 2*S.card = n := by omega
  refine ⟨S,half,?_⟩
  have bal (v : Fin n) : divergence D v = 0 := by simp [divergence,he v]
  have ec : eCut D S + eCut D Sᶜ = A.card*(Y.card-B.card) + B.card*(X.card-A.card) := by
    simpa only [eCut,compl_compl,edgeCross D hf.1] using cross_four D hj sa sb sA sB
  have ex : X.card-A.card = A.card := by omega
  have ey : Y.card-B.card = B.card := by omega
  have cc : Sᶜ.card = S.card := by rw [card_compl,Fintype.card_fin]; omega
  rw [cut_identity _ hf.1,cc]
  simp only [bal,sum_const_zero,abs_zero,sub_zero]
  rw [← Nat.cast_add,ec,ex,ey,hs,← hA,← hB]
  push_cast
  ring

end ReedPartition.EulerianLaplacian
