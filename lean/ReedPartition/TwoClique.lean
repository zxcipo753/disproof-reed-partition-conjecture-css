module

public import ReedPartition.Substitution

@[expose] public section

namespace ReedPartition.TwoClique

open SpecGate Basic Substitution Finset
open scoped BigOperators

def w : Fin 7 → ℕ := ![2,4,5,6,5,4,2]

theorem weight_eq : sizes bandLabel univ = w := funext (by decide)

private theorem onto : Function.Surjective bandLabel :=
  onto_of_sizes (fun i => by rw [weight_eq]; exact (by decide : ∀ j, 0 < w j) i)

theorem threeFree : IsThreeFree bandGraph := filled_threeFree _ _ (by decide)

theorem strong : IsStronglyConnected bandGraph :=
  filled_strong bandTemplate bandLabel onto ![6,0,1,2,3,4,5] (by decide) (by decide)

private def coverSide : Finset (Fin 28) := classUnion bandLabel {1,0,5,4}
private def rankVertex (x : Fin 28) : ℕ :=
  (![1,0,5,4,3,2,6] (bandLabel x) : ℕ) * 28 + x.val

theorem covered : CoveredByTwoTransitiveCliques bandGraph := by
  have inj : ∀ i j, rankVertex i = rankVertex j → i = j := by decide
  refine ⟨coverSide,⟨rankVertex,fun _ _ _ _ => inj _ _,?_⟩,
    ⟨rankVertex,fun _ _ _ _ => inj _ _,?_⟩⟩ <;> decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem masks :
    ∀ J : Finset (Fin 7),
      (IsProperCut J → maskCost (Missing bandTemplate) w J < 2 * maskCost bandTemplate.adj w J) ∧
      42 * maskCost (Missing bandTemplate) w J ≤ 83 * maskCost bandTemplate.adj w J := by decide

private theorem cut_strict (S : Finset (Fin 28)) (hs : IsProperCut S) :
    (uCut bandGraph S : ℝ) / 2 < eCut bandGraph S := by
  have tr := (lemma2_2 bandTemplate bandLabel onto (by decide) (1/2) (by norm_num)).2
  have h := tr (by decide) (fun J hj => by
    rw [class_holes,class_forward,weight_eq]
    have h' : (maskCost (R := ℕ) (Missing bandTemplate) w J : ℝ) <
        2 * (maskCost (R := ℕ) bandTemplate.adj w J : ℝ) := by exact_mod_cast (masks J).1 hj
    linarith) S hs
  linarith

private def hit : Finset (Fin 28) := classUnion bandLabel {3,4}

theorem minP : HasMinimumP bandGraph 1 :=
  hasMinimum_one cut_strict (U := hit) (by decide) (by decide)

theorem ratio : cutRatio bandGraph = 42 / 83 := by
  apply ratio_eq_of_bounds
  · intro S _
    apply (lemma2_2 bandTemplate bandLabel onto (by decide) (42/83) (by norm_num)).1 _ S
    intro J
    rw [class_holes,class_forward,weight_eq]
    have h : 42 * (maskCost (R := ℕ) (Missing bandTemplate) w J : ℝ) ≤
        83 * (maskCost (R := ℕ) bandTemplate.adj w J : ℝ) := by exact_mod_cast (masks J).2
    linarith
  · intro S hs h hmin
    have h₁ := cut_strict S hs
    have h₂ := cut_strict Sᶜ (proper_compl hs)
    rw [uCut_compl] at h₂
    rw [h] at h₁ h₂
    have a : 0 < eCut bandGraph S := by exact_mod_cast (show (0:ℝ) < eCut bandGraph S by simpa using h₁)
    have b : 0 < eCut bandGraph Sᶜ := by exact_mod_cast (show (0:ℝ) < eCut bandGraph Sᶜ by simpa using h₂)
    exact False.elim ((ne_of_gt (lt_min a b)) hmin)
  · refine ⟨hit,by decide,Or.inl (by decide),?_⟩
    have h₁ : min (eCut bandGraph hit) (eCut bandGraph hitᶜ) = 42 := by decide
    have h₂ : uCut bandGraph hit = 83 := by decide
    norm_num only [h₁,h₂]

/-- Dimensions of the right side in a locked partition. At a free label below
the pivot use coordinate l, and above the pivot use h. The width-four directed
interface, when present, contributes to the external forward cost. -/
private def rightCounts (i : Fin 7) (k l h : ℕ) (j : Fin 7) : ℕ :=
  if j = i then k else if bandTemplate.adj i j then w j else
    if bandTemplate.adj j i then 0 else if j < i then l else h

private def avail (i j : Fin 7) : ℕ := w j - if j = i then 1 else 0
private def freeCount (i : Fin 7) : ℕ :=
  ∑ j, if Missing bandTemplate i j then w j else 0

private def lowLabel (i : Fin 7) : Fin 7 := ⟨(i.val+5)%7, Nat.mod_lt _ (by decide)⟩
private def highLabel (i : Fin 7) : Fin 7 := ⟨(i.val+2)%7, Nat.mod_lt _ (by decide)⟩

private theorem free_labels : ∀ i j : Fin 7, Missing bandTemplate i j →
    (j < i → j = lowLabel i) ∧ (¬ j < i → j = highLabel i) := by decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
private theorem pivot_profiles :
    ∀ (i : Fin 7) (k : Fin (w i)) (l : Fin (w (lowLabel i)+1)) (h : Fin (w (highLabel i)+1)),
    let R := rightCounts i k l h
    let L := fun j => avail i j - R j
    mass (Missing bandTemplate) R L + freeCount i < 2 * mass bandTemplate.adj R L := by decide

theorem locked (z : Fin 28) (L R : Finset (Fin 28)) (hp : LockedPivot bandGraph z L R) :
    uBetween bandGraph R L + (nonneighbors bandGraph z).card < 2 * eBetween bandGraph R L := by
  obtain ⟨dis,hu,hin,hout⟩ := hp
  let i := bandLabel z
  let s := sizes bandLabel R
  let t := sizes bandLabel L
  have availEq (j : Fin 7) : s j + t j = avail i j := by
    have dh : Disjoint (fiber bandLabel R j) (fiber bandLabel L j) :=
      disjoint_left.mpr fun _ hr hl =>
        disjoint_left.mp dis (mem_filter.mp hl).1 (mem_filter.mp hr).1
    have hu' : fiber bandLabel R j ∪ fiber bandLabel L j = fiber bandLabel ({z}ᶜ) j := by
      rw [← hu,union_comm L R]
      simp only [fiber, filter_union]
    have hv : ∀ (x : Fin 28) (v : Fin 7), sizes bandLabel ({x}ᶜ) v = avail (bandLabel x) v :=
      by decide
    change (fiber bandLabel R j).card + (fiber bandLabel L j).card = _
    rw [← card_union_of_disjoint dh,hu']
    exact hv z j
  have sle (j : Fin 7) : s j ≤ w j := by
    have := availEq j
    unfold avail at this
    omega
  have sp : s i < w i := by
    have h := availEq i
    have hw := (by decide : ∀ j, 0 < w j) i
    simp [avail] at h
    omega
  let k : Fin (w i) := ⟨s i,sp⟩
  let lo : Fin (w (lowLabel i)+1) := ⟨s (lowLabel i),Nat.lt_succ_of_le (sle _)⟩
  let hi : Fin (w (highLabel i)+1) := ⟨s (highLabel i),Nat.lt_succ_of_le (sle _)⟩
  have sr : s = rightCounts i k lo hi := by
    funext j
    unfold rightCounts
    split_ifs with he ho hn hj
    · subst j; rfl
    · have eq : fiber bandLabel R j = fiber bandLabel univ j := by
        ext x
        simp only [fiber,mem_filter,mem_univ,true_and,and_iff_right_iff_imp]
        intro hx
        exact hout x (Or.inl (hx.symm ▸ ho))
      change (fiber bandLabel R j).card = _
      rw [eq]
      exact congrFun weight_eq j
    · have eq : fiber bandLabel R j = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro x hx
        obtain ⟨hr,hxj⟩ := mem_filter.mp hx
        exact disjoint_left.mp dis (hin x (Or.inl (hxj.symm ▸ hn))) hr
      simp [s,sizes,eq]
    · exact congrArg s ((free_labels i j ⟨Ne.symm he,ho,hn⟩).1 hj)
    · exact congrArg s ((free_labels i j ⟨Ne.symm he,ho,hn⟩).2 hj)
  have tl : t = fun j => avail i j - rightCounts i k lo hi j := by
    funext j
    have h := availEq j
    rw [sr] at h
    omega
  have hz : ∀ x : Fin 28, (nonneighbors bandGraph x).card = freeCount (bandLabel x) := by decide
  have hf := forward_profile bandTemplate bandLabel R L
  have hh := holes_profile bandTemplate bandLabel R L
  change eBetween bandGraph R L = mass bandTemplate.adj s t + _ at hf
  change uBetween bandGraph R L = mass (Missing bandTemplate) s t at hh
  rw [hz,hh,hf,sr,tl]
  have := pivot_profiles i k lo hi
  dsimp only at this
  change _ + freeCount i < _
  omega

private def len (i : Fin 38) : ℕ := if i = 18 ∨ i = 19 then 5 else 4
private def next (i : Fin 38) (j : Fin (len i)) : Fin (len i) :=
  ⟨(j.val+1) % len i, Nat.mod_lt _ (by unfold len; split <;> decide)⟩

private def cycles : Fin 38 → Fin 5 → Fin 28 :=
  ![![0,12,9,4,0],
    ![1,11,6,5,1],
    ![1,14,6,2,1],
    ![1,16,6,4,1],
    ![0,15,6,3,0],
    ![1,13,9,3,1],
    ![0,14,10,5,0],
    ![0,16,10,2,0],
    ![5,21,13,7,5],
    ![4,17,13,8,4],
    ![2,20,15,8,2],
    ![3,20,12,10,3],
    ![5,19,15,9,5],
    ![2,19,16,7,2],
    ![4,21,11,7,4],
    ![2,18,14,9,2],
    ![3,18,12,8,3],
    ![3,17,14,7,3],
    ![5,24,20,11,8],
    ![4,25,18,13,10],
    ![7,24,17,15,7],
    ![10,22,18,11,10],
    ![8,25,20,14,8],
    ![9,23,18,16,9],
    ![9,25,19,11,9],
    ![10,23,21,15,10],
    ![7,22,19,12,7],
    ![6,24,21,12,6],
    ![8,22,20,16,8],
    ![6,23,19,13,6],
    ![13,26,23,20,13],
    ![16,26,22,21,16],
    ![14,26,24,19,14],
    ![11,27,23,17,11],
    ![14,27,25,21,14],
    ![15,27,24,18,15],
    ![16,27,22,17,16],
    ![12,26,25,17,12]]

private def vertex (i : Fin 38) (j : Fin (len i)) : Fin 28 :=
  cycles i ⟨j.val, lt_of_lt_of_le j.isLt (by unfold len; split <;> decide)⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem feedback : beta bandGraph = 38 := by
  have lb := packing_lower bandGraph len (by decide) vertex next (by decide) (by decide)
  have ub := beta_le_maskOrder bandTemplate bandLabel
    (fun i => (![0,3,2,1,6,5,4] i : ℕ))
    (by intro i j; exact (by decide : ∀ i j : Fin 7,
      (![0,3,2,1,6,5,4] i : ℕ) = ![0,3,2,1,6,5,4] j → i = j) i j)
  rw [weight_eq] at ub
  have val : mass (fun i j => bandTemplate.adj i j ∧
      (![0,3,2,1,6,5,4] j : ℕ) < ![0,3,2,1,6,5,4] i) w w = 38 := by decide
  rw [val] at ub
  exact le_antisymm ub (by simpa using lb)

theorem theorem1_2 : Theorem1_2_TwoCliqueStmt :=
  ⟨bandGraph,inferInstance,strong,threeFree,covered,minP,ratio,by decide,feedback,by decide,locked⟩

end ReedPartition.TwoClique
