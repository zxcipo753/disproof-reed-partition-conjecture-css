module

public import ReedPartition.SpecGate
public import Mathlib.Order.Extension.Linear
public import Mathlib.Order.ConditionallyCompleteLattice.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic

@[expose] public section

namespace ReedPartition.Basic

open SpecGate Finset
open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem proper_compl {S : Finset V} (h : IsProperCut S) : IsProperCut Sᶜ :=
  ⟨h.2, by simpa using h.1⟩

omit [Fintype V] [DecidableEq V] in
theorem between_swap (r : V → V → Prop) [DecidableRel r] (S T : Finset V) :
    between r T S = between (fun x y => r y x) S T := Finset.sum_comm

omit [Fintype V] in
theorem holes_swap (D : Digraph V) [DecidableRel D.adj] (S T : Finset V) :
    uBetween D T S = uBetween D S T := by
  unfold uBetween
  rw [between_swap (Missing D) S T]
  unfold between
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  simp only [Missing]
  by_cases h1 : x = y <;> by_cases h2 : D.adj x y <;> by_cases h3 : D.adj y x <;>
    simp [h1, h2, h3, Ne.symm]

@[simp] theorem uCut_compl (D : Digraph V) [DecidableRel D.adj] (S : Finset V) :
    uCut D Sᶜ = uCut D S := by simpa [uCut] using holes_swap D S Sᶜ

omit [Fintype V] in
theorem crossing_partition (D : Digraph V) [DecidableRel D.adj] (ho : IsOriented D)
    {S T : Finset V} (hd : Disjoint S T) :
    eBetween D S T + eBetween D T S + uBetween D S T = S.card * T.card := by
  unfold eBetween uBetween
  rw [between_swap D.adj S T]
  unfold between
  simp only [← sum_add_distrib]
  calc
    _ = ∑ x ∈ S, ∑ y ∈ T, (1 : ℕ) := by
      apply sum_congr rfl
      intro x hx
      apply sum_congr rfl
      intro y hy
      have hxy : x ≠ y := fun h => Finset.disjoint_left.mp hd hx (h.symm ▸ hy)
      by_cases h : D.adj x y
      · simp [h, ho x y h, Missing]
      · by_cases h' : D.adj y x <;> simp [h, h', hxy, Missing]
    _ = _ := by simp

def divergence (D : Digraph V) [DecidableRel D.adj] (x : V) : ℤ :=
  (eBetween D {x} univ : ℤ) - (eBetween D univ {x} : ℤ)

theorem sum_divergence (D : Digraph V) [DecidableRel D.adj] (S : Finset V) :
    ∑ x ∈ S, divergence D x = (eCut D S : ℤ) - eCut D Sᶜ := by
  have split (f : V → ℤ) : ∑ y, f y = (∑ y ∈ S, f y) + ∑ y ∈ Sᶜ, f y :=
    (Finset.sum_add_sum_compl S f).symm
  let a (x y : V) : ℤ := if D.adj x y then 1 else 0
  change (∑ x ∈ S, (((between D.adj {x} univ : ℕ) : ℤ) -
    ((between D.adj univ {x} : ℕ) : ℤ))) = _
  simp only [between, sum_singleton, eCut, compl_compl, Nat.cast_sum, Nat.cast_ite,
    Nat.cast_one, Nat.cast_zero]
  change (∑ x ∈ S, ((∑ y, a x y) - ∑ y, a y x)) = _
  simp_rw [split (a _), split (fun y => a y _)]
  simp only [sum_sub_distrib, sum_add_distrib]
  have h := Finset.sum_comm (s := S) (t := S) (f := a)
  have h' := Finset.sum_comm (s := S) (t := Sᶜ) (f := fun x y => a y x)
  change _ = (∑ x ∈ S, ∑ y ∈ Sᶜ, a x y) - ∑ y ∈ Sᶜ, ∑ x ∈ S, a y x
  linarith

/-- Equation (1), with the two directed counts adding to the crossing edge count. -/
theorem cut_identity (D : Digraph V) [DecidableRel D.adj] (ho : IsOriented D)
    (S : Finset V) :
    PCut D S = 2 * ((eCut D S : ℤ) + eCut D Sᶜ) -
      (S.card : ℤ) * Sᶜ.card - |∑ x ∈ S, divergence D x| := by
  have h := crossing_partition D ho (S := S) (T := Sᶜ) disjoint_compl_right
  have he : eCut D S + eCut D Sᶜ + uCut D S = S.card * Sᶜ.card := by
    simpa only [eCut, uCut, compl_compl] using h
  have hi := congrArg (Nat.cast : ℕ → ℤ) he
  push_cast at hi
  rw [sum_divergence, PCut, QCut, QCut, uCut_compl]
  by_cases hle : (eCut D S : ℤ) ≤ eCut D Sᶜ
  · rw [abs_of_nonpos (sub_nonpos.mpr hle), min_eq_left (by omega)]
    omega
  · have hge : (eCut D Sᶜ : ℤ) ≤ eCut D S := by omega
    rw [abs_of_nonneg (sub_nonneg.mpr hge), min_eq_right (by omega)]
    omega

omit [DecidableEq V] in
theorem beta_attained (D : Digraph V) [DecidableRel D.adj] :
    ∃ π : V ≃ Fin (Fintype.card V), backwardArcs D π = beta D :=
  Nat.sInf_mem (s := {k | ∃ π : V ≃ Fin (Fintype.card V), backwardArcs D π = k})
    ⟨_, Fintype.equivFin V, rfl⟩

omit [DecidableEq V] in
theorem beta_le_backward (D : Digraph V) [DecidableRel D.adj] {n : ℕ} (π : V ≃ Fin n) :
    beta D ≤ backwardArcs D π := by
  have h : n = Fintype.card V := by simpa using (Fintype.card_congr π).symm
  subst n
  exact Nat.sInf_le ⟨π, rfl⟩

theorem backward_feedback (D : Digraph V) [DecidableRel D.adj] {n : ℕ} (π : V ≃ Fin n) :
    IsFeedbackSet D (backwardSet D π) := by
  constructor
  · intro p hp
    exact (mem_filter.mp hp).2.1
  · intro v h
    have inc {x y : V} (a : D.adj x y ∧ (x, y) ∉ backwardSet D π) : π x < π y := by
      have hxy : x ≠ y := fun h => D.irrefl y (h ▸ a.1)
      have hb : ¬ π y < π x := fun h => a.2 (mem_filter.mpr ⟨mem_univ _, a.1, h⟩)
      exact lt_of_le_of_ne (le_of_not_gt hb) (π.injective.ne hxy)
    have path {x y : V} (p : Relation.TransGen
        (fun u v => D.adj u v ∧ (u,v) ∉ backwardSet D π) x y) : π x < π y := by
      induction p with
      | single a => exact inc a
      | tail _ a ih => exact ih.trans (inc a)
    exact (lt_irrefl _) (path h)

theorem order_after_deletion (D : Digraph V) {F : Finset (V × V)} (hF : IsFeedbackSet D F) :
    ∃ π : V ≃ Fin (Fintype.card V), ∀ x y, D.adj x y → (x,y) ∉ F → π x < π y := by
  classical
  let r := fun x y => D.adj x y ∧ (x,y) ∉ F
  let _ : PartialOrder V := {
    le := Relation.ReflTransGen r
    le_refl := fun _ => .refl
    le_trans := fun _ _ _ => Relation.ReflTransGen.trans
    le_antisymm := fun x y hxy hyx => by
      rcases Relation.reflTransGen_iff_eq_or_transGen.mp hxy with h | h
      · exact h.symm
      · exact (hF.2 x (h.trans_left hyx)).elim }
  let _ : Fintype (LinearExtension V) := ‹Fintype V›
  let ord := (Fintype.orderIsoFinOfCardEq (LinearExtension V)
    (k := Fintype.card V) rfl).symm
  let e : V ≃ Fin (Fintype.card V) := ord.toEquiv
  refine ⟨e, fun x y ha hf => ?_⟩
  have hle : x ≤ y := Relation.ReflTransGen.single (show r x y from ⟨ha,hf⟩)
  have hne : x ≠ y := fun h => D.irrefl y (h ▸ ha)
  exact ord.strictMono (lt_of_le_of_ne ((toLinearExtension (α := V)).monotone hle) hne)

theorem beta_eq_minFeedbackArcSet (D : Digraph V) [DecidableRel D.adj] :
    beta D = minFeedbackArcSet D := by
  obtain ⟨π, hπ⟩ := beta_attained D
  let F := backwardSet D π
  have hf : IsFeedbackSet D F := backward_feedback D π
  have hm : ∃ H, IsFeedbackSet D H ∧ H.card = minFeedbackArcSet D :=
    Nat.sInf_mem (s := {k | ∃ H, IsFeedbackSet D H ∧ H.card = k}) ⟨_, F, hf, rfl⟩
  obtain ⟨H, hH, he⟩ := hm
  obtain ⟨σ, hσ⟩ := order_after_deletion D hH
  have hsub : backwardSet D σ ⊆ H := by
    rintro ⟨x,y⟩ h
    obtain ⟨ha,hb⟩ := (mem_filter.mp h).2
    by_contra hn
    exact (not_lt_of_gt (hσ x y ha hn)) hb
  refine le_antisymm ((beta_le_backward D σ).trans ((card_le_card hsub).trans he.le)) ?_
  rw [← hπ]
  exact Nat.sInf_le (s := {k | ∃ H, IsFeedbackSet D H ∧ H.card = k}) ⟨F,hf,rfl⟩

omit [DecidableEq V] in
theorem beta_lower_of_all (D : Digraph V) [DecidableRel D.adj] {b : ℕ}
    (h : ∀ π : V ≃ Fin (Fintype.card V), b ≤ backwardArcs D π) : b ≤ beta D := by
  obtain ⟨π, he⟩ := beta_attained D
  exact he ▸ h π

theorem finiteRatios_bddBelow (D : Digraph V) [DecidableRel D.adj] :
    BddBelow (finiteCutRatios D) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨S, _, _, rfl⟩
  positivity

/-- Whenever a proper cut has a finite ratio, the real infimum is attained. -/
theorem ratio_attained (D : Digraph V) [DecidableRel D.adj]
    (h : (finiteCutRatios D).Nonempty) : cutRatio D ∈ finiteCutRatios D := by
  let value (S : Finset V) : ℝ := (min (eCut D S) (eCut D Sᶜ) : ℕ) / (uCut D S : ℝ)
  apply h.csInf_mem
  apply (Set.finite_range value).subset
  rintro r ⟨S,_,_,hr⟩
  exact ⟨S,hr.symm⟩

theorem ratio_eq_of_bounds (D : Digraph V) [DecidableRel D.adj] (q : ℝ)
    (lower : ∀ S, IsProperCut S → q * (uCut D S : ℝ) ≤ eCut D S)
    (zero : ∀ S, IsProperCut S → uCut D S = 0 → min (eCut D S) (eCut D Sᶜ) = 0 → q ≤ 0)
    (hit : q ∈ finiteCutRatios D) : cutRatio D = q := by
  apply le_antisymm (csInf_le (finiteRatios_bddBelow D) hit)
  apply le_csInf ⟨q, hit⟩
  rintro _ ⟨S, hp, hd, rfl⟩
  by_cases h : 0 < uCut D S
  · apply (le_div_iff₀ (by exact_mod_cast h : (0:ℝ) < uCut D S)).2
    rw [Nat.cast_min]
    exact le_min (lower S hp) (by simpa using lower Sᶜ (proper_compl hp))
  · have hz : uCut D S = 0 := by omega
    simpa [hz] using zero S hp hz (hd.resolve_left h)

omit [DecidableEq V] in
theorem backward_card_between (D : Digraph V) [DecidableRel D.adj] {n : ℕ} (π : V ≃ Fin n) :
    backwardArcs D π = between (fun x y => D.adj x y ∧ π y < π x) univ univ := by
  simp only [backwardArcs,backwardSet,card_filter,Fintype.sum_prod_type,between]

/-- A cycle must have a descent in any linear order. -/
theorem cycle_descent {n : ℕ} (hn : 0 < n) (p : Fin n → ℕ) (succ : Fin n → Fin n)
    (hneq : ∀ i, p i ≠ p (succ i)) : ∃ i, p (succ i) < p i := by
  classical
  have ne : (univ : Finset (Fin n)).Nonempty := ⟨⟨0,hn⟩,mem_univ _⟩
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image univ p ne
  exact ⟨i,lt_of_le_of_ne (hi _ (mem_univ (succ i))) (hneq i).symm⟩

omit [DecidableEq V] in
/-- Arc-disjoint lists of cyclically adjacent vertices give a lower bound
for every feedback order; cycles may have different lengths. -/
theorem packing_lower {A : Type*} [Fintype A] (D : Digraph V) [DecidableRel D.adj]
    (len : A → ℕ) (pos : ∀ i, 0 < len i) (v : (i : A) → Fin (len i) → V)
    (next : (i : A) → Fin (len i) → Fin (len i))
    (arcs : ∀ i j, D.adj (v i j) (v i (next i j)))
    (separate : ∀ i j (a : Fin (len i)) (b : Fin (len j)),
      v i a = v j b → v i (next i a) = v j (next j b) → i = j) :
    Fintype.card A ≤ beta D := by
  classical
  apply beta_lower_of_all
  intro π
  have hd (i : A) := cycle_descent (pos i) (fun j => (π (v i j)).val) (next i)
    (fun j h => by
      have eq := π.injective (Fin.ext h)
      exact D.irrefl _ (eq ▸ arcs i j))
  choose idx hi using hd
  let f (i : A) : V × V := (v i (idx i), v i (next i (idx i)))
  change (univ : Finset A).card ≤ (backwardSet D π).card
  apply Finset.card_le_card_of_injOn f
  · exact fun i _ => mem_filter.mpr ⟨mem_univ _, arcs i _,hi i⟩
  · intro i _ j _ he
    exact separate i j _ _ (congrArg Prod.fst he) (congrArg Prod.snd he)

theorem hasMinimum_one {D : Digraph V} [DecidableRel D.adj]
    (pos : ∀ S, IsProperCut S → (uCut D S : ℝ) / 2 < eCut D S)
    {U : Finset V} (hu : IsProperCut U) (hit : QCut D U = 1) : HasMinimumP D 1 := by
  have lb (S : Finset V) (hs : IsProperCut S) : 1 ≤ QCut D S := by
    have h : (uCut D S : ℝ) < 2 * (eCut D S : ℝ) := by linarith [pos S hs]
    have h' : (uCut D S : ℤ) < 2 * (eCut D S : ℤ) := by exact_mod_cast h
    unfold QCut
    omega
  have both (S : Finset V) (h : IsProperCut S) : 1 ≤ PCut D S :=
    le_min (lb S h) (lb Sᶜ (proper_compl h))
  exact ⟨both, U,hu,le_antisymm ((min_le_left _ _).trans hit.le) (both U hu)⟩

end ReedPartition.Basic
