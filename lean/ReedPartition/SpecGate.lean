module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.BooleanAlgebra
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Order.Lattice.Nat

@[expose] public section

namespace ReedPartition.SpecGate

open scoped BigOperators
universe u v

structure Digraph (V : Type u) where
  adj : V → V → Prop
  irrefl : ∀ x, ¬ adj x x

variable {V : Type u} {I : Type v}

def IsOriented (D : Digraph V) : Prop := ∀ x y, D.adj x y → ¬ D.adj y x

def IsThreeFree (D : Digraph V) : Prop :=
  IsOriented D ∧ ∀ x y z, D.adj x y → D.adj y z → ¬ D.adj z x

instance [Fintype V] (D : Digraph V) [DecidableRel D.adj] : Decidable (IsOriented D) :=
  inferInstanceAs (Decidable (∀ x y, D.adj x y → ¬ D.adj y x))

instance [Fintype V] (D : Digraph V) [DecidableRel D.adj] : Decidable (IsThreeFree D) :=
  inferInstanceAs (Decidable (IsOriented D ∧ ∀ x y z, D.adj x y → D.adj y z → ¬ D.adj z x))

def IsStronglyConnected (D : Digraph V) : Prop :=
  ∀ x y, Relation.ReflTransGen D.adj x y

def underlyingGraph (D : Digraph V) : SimpleGraph V where
  Adj x y := D.adj x y ∨ D.adj y x
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun x h => h.elim (D.irrefl x) (D.irrefl x)⟩

instance (D : Digraph V) [DecidableRel D.adj] : DecidableRel (underlyingGraph D).Adj :=
  fun x y => inferInstanceAs (Decidable (D.adj x y ∨ D.adj y x))

def Missing (D : Digraph V) (x y : V) : Prop :=
  x ≠ y ∧ ¬ D.adj x y ∧ ¬ D.adj y x

instance (D : Digraph V) [DecidableEq V] [DecidableRel D.adj] : DecidableRel (Missing D) :=
  fun x y => inferInstanceAs (Decidable (x ≠ y ∧ ¬ D.adj x y ∧ ¬ D.adj y x))

def between (r : V → V → Prop) [DecidableRel r] (S T : Finset V) : ℕ :=
  ∑ x ∈ S, ∑ y ∈ T, if r x y then 1 else 0

abbrev eBetween (D : Digraph V) [DecidableRel D.adj] := between D.adj

abbrev uBetween (D : Digraph V) [DecidableEq V] [DecidableRel D.adj] := between (Missing D)

def IsEulerian [Fintype V] (D : Digraph V) [DecidableRel D.adj] : Prop :=
  ∀ x, eBetween D {x} Finset.univ = eBetween D Finset.univ {x}

def eCut [Fintype V] [DecidableEq V] (D : Digraph V) [DecidableRel D.adj]
    (S : Finset V) : ℕ := eBetween D S Sᶜ

def uCut [Fintype V] [DecidableEq V] (D : Digraph V) [DecidableRel D.adj]
    (S : Finset V) : ℕ := uBetween D S Sᶜ

def QCut [Fintype V] [DecidableEq V] (D : Digraph V) [DecidableRel D.adj]
    (S : Finset V) : ℤ := 2 * (eCut D S : ℤ) - (uCut D S : ℤ)

def PCut [Fintype V] [DecidableEq V] (D : Digraph V) [DecidableRel D.adj]
    (S : Finset V) : ℤ := min (QCut D S) (QCut D Sᶜ)

def IsProperCut [Fintype V] [DecidableEq V] (S : Finset V) : Prop :=
  S.Nonempty ∧ Sᶜ.Nonempty

instance [Fintype V] [DecidableEq V] (S : Finset V) : Decidable (IsProperCut S) :=
  inferInstanceAs (Decidable (S.Nonempty ∧ Sᶜ.Nonempty))

def HasMinimumP [Fintype V] [DecidableEq V] (D : Digraph V) [DecidableRel D.adj]
    (k : ℤ) : Prop :=
  (∀ S, IsProperCut S → k ≤ PCut D S) ∧ ∃ S, IsProperCut S ∧ PCut D S = k

def arcCount [Fintype V] (D : Digraph V) [DecidableRel D.adj] : ℕ :=
  eBetween D Finset.univ Finset.univ

def gamma [Fintype V] [DecidableEq V] (D : Digraph V) [DecidableRel D.adj] : ℕ :=
  uBetween D Finset.univ Finset.univ / 2

def backwardSet [Fintype V] (D : Digraph V) [DecidableRel D.adj] {n : ℕ}
    (π : V ≃ Fin n) : Finset (V × V) :=
  Finset.univ.filter fun p => D.adj p.1 p.2 ∧ π p.2 < π p.1

def backwardArcs [Fintype V] (D : Digraph V) [DecidableRel D.adj] {n : ℕ}
    (π : V ≃ Fin n) : ℕ := (backwardSet D π).card

noncomputable def beta [Fintype V] (D : Digraph V) [DecidableRel D.adj] : ℕ :=
  sInf (Set.range (backwardArcs D (n := Fintype.card V)))

def IsFeedbackSet [DecidableEq V] (D : Digraph V) (F : Finset (V × V)) : Prop :=
  (∀ p ∈ F, D.adj p.1 p.2) ∧
  ∀ v, ¬ Relation.TransGen (fun x y => D.adj x y ∧ (x, y) ∉ F) v v

noncomputable def minFeedbackArcSet [DecidableEq V] (D : Digraph V) : ℕ :=
  sInf {k | ∃ F, IsFeedbackSet D F ∧ F.card = k}

/-- Real-valued entries of the cut-ratio table. Positive cost divided by zero
is infinite and does not enter a finite minimum. Lean's real division gives
the stipulated value zero when both counts vanish. -/
def finiteCutRatios [Fintype V] [DecidableEq V] (D : Digraph V) [DecidableRel D.adj] :
    Set ℝ :=
  {r | ∃ S : Finset V, IsProperCut S ∧
    (0 < uCut D S ∨ min (eCut D S) (eCut D Sᶜ) = 0) ∧
    r = (min (eCut D S) (eCut D Sᶜ) : ℕ) / (uCut D S : ℝ)}

noncomputable def cutRatio [Fintype V] [DecidableEq V] (D : Digraph V)
    [DecidableRel D.adj] : ℝ := sInf (finiteCutRatios D)

def threeFreeRatios : Set ℝ :=
  {r | ∃ (n : ℕ) (_ : 2 ≤ n) (D : Digraph (Fin n)) (d : DecidableRel D.adj),
    IsThreeFree D ∧ r = @cutRatio (Fin n) _ _ D d}

noncomputable def cCut : ℝ := sSup threeFreeRatios

def ReedPartitionConjecture : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ (D : Digraph (Fin n)) [DecidableRel D.adj],
    IsThreeFree D → ∃ S, IsProperCut S ∧ PCut D S ≤ 0

def InducesTransitiveClique (D : Digraph V) (C : Finset V) : Prop :=
  ∃ rank : V → ℕ, (Set.InjOn rank (C : Set V)) ∧
    ∀ x ∈ C, ∀ y ∈ C, D.adj x y ↔ rank x < rank y

def CoveredByTwoTransitiveCliques [Fintype V] [DecidableEq V] (D : Digraph V) : Prop :=
  ∃ C : Finset V, InducesTransitiveClique D C ∧ InducesTransitiveClique D Cᶜ

def nonneighbors [Fintype V] [DecidableEq V] (D : Digraph V) [DecidableRel D.adj]
    (z : V) : Finset V := Finset.univ.filter (Missing D z)

def LockedPivot [Fintype V] [DecidableEq V] (D : Digraph V) (z : V)
    (L R : Finset V) : Prop :=
  Disjoint L R ∧ L ∪ R = {z}ᶜ ∧
    (∀ x, D.adj x z → x ∈ L) ∧ (∀ x, D.adj z x → x ∈ R)

def CKLSLockedPivotBound (μ : ℝ) : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ (D : Digraph (Fin n)) [DecidableRel D.adj],
    IsThreeFree D → ∃ z L R, LockedPivot D z L R ∧
      (1 + μ) * (eBetween D R L : ℝ) ≤ (uBetween D R L : ℝ) + (nonneighbors D z).card

/-- A class map partitions the vertices into its fibers, allowing empty labels. -/
def IsSubstitution (T : Digraph I) (c : V → I) (D : Digraph V) : Prop :=
  ∀ x y, c x ≠ c y → D.adj x y → T.adj (c x) (c y)

def induced (D : Digraph V) (C : Finset V) : Digraph C where
  adj x y := D.adj x.val y.val
  irrefl x := D.irrefl x.val

instance (D : Digraph V) [DecidableRel D.adj] (C : Finset V) :
    DecidableRel (induced D C).adj := fun x y => ‹DecidableRel D.adj› x.val y.val

def fiber [DecidableEq I] (c : V → I) (S : Finset V) (i : I) : Finset V :=
  S.filter (fun x => c x = i)

def classUnion [Fintype V] [DecidableEq I] (c : V → I) (J : Finset I) : Finset V :=
  Finset.univ.filter (fun x => c x ∈ J)

def gammaExt [Fintype V] [DecidableEq V] [DecidableEq I] (D : Digraph V)
    [DecidableRel D.adj] (c : V → I) : ℕ :=
  between (fun x y => c x ≠ c y ∧ Missing D x y) Finset.univ Finset.univ / 2

def IsCompleteJoin [Fintype V] [DecidableEq V] (D : Digraph V) (X Y : Finset V) : Prop :=
  Disjoint X Y ∧ X ∪ Y = Finset.univ ∧ ∀ x ∈ X, ∀ y ∈ Y, (underlyingGraph D).Adj x y

noncomputable def laplacianQuadForm [Fintype V] (G : SimpleGraph V) (f : V → ℝ) : ℝ := by
  classical
  exact (∑ i, ∑ j, if G.Adj i j then (f i - f j)^2 else 0) / 2

noncomputable def lambda2 [Fintype V] (G : SimpleGraph V) : ℝ :=
  sInf {r | ∃ f : V → ℝ, (∑ v, f v) = 0 ∧ f ≠ 0 ∧
    r = laplacianQuadForm G f / ∑ v, (f v)^2}

def edgeBit (D : Digraph V) [DecidableRel D.adj] (x y : V) : ℕ :=
  if (underlyingGraph D).Adj x y then 1 else 0

/-- Increasing enumeration counts each unordered triple once. -/
def tripleCount [Fintype V] [LinearOrder V] (D : Digraph V) [DecidableRel D.adj] (k : ℕ) : ℕ :=
  ∑ x, ∑ y, ∑ z, if x < y ∧ y < z ∧ edgeBit D x y + edgeBit D y z + edgeBit D x z = k
    then 1 else 0

abbrev t1 [Fintype V] [LinearOrder V] (D : Digraph V) [DecidableRel D.adj] := tripleCount D 1
abbrev t3 [Fintype V] [LinearOrder V] (D : Digraph V) [DecidableRel D.adj] := tripleCount D 3

/-- Complete template interfaces with the ambient increasing order inside each fiber. -/
def filled [LinearOrder V] (T : Digraph I) (c : V → I) : Digraph V where
  adj x y := T.adj (c x) (c y) ∨ c x = c y ∧ x < y
  irrefl x h := h.elim (T.irrefl (c x)) (fun h' => (lt_irrefl x) h'.2)

instance [LinearOrder V] [DecidableEq I] (T : Digraph I) [DecidableRel T.adj] (c : V → I) :
    DecidableRel (filled T c).adj :=
  fun x y => inferInstanceAs (Decidable (T.adj (c x) (c y) ∨ c x = c y ∧ x < y))

def IsSuffix [LinearOrder V] (c : V → I) (S : Finset V) : Prop :=
  ∀ x ∈ S, ∀ y, c x = c y → x < y → y ∈ S

def SameProfile [DecidableEq I] (c : V → I) (S U : Finset V) : Prop :=
  ∀ i, (fiber c S i).card = (fiber c U i).card

def Lemma2_1_SuffixStmt : Prop :=
  ∀ {n k : ℕ} (T : Digraph (Fin k)) [DecidableRel T.adj] (c : Fin n → Fin k),
    IsOriented T → ∀ S : Finset (Fin n), ∃ U : Finset (Fin n),
      SameProfile c U S ∧ IsSuffix c U ∧
      ∀ A, SameProfile c A S →
        uCut (filled T c) A = uCut (filled T c) U ∧
        eCut (filled T c) U ≤ eCut (filled T c) A ∧
        (eCut (filled T c) U = eCut (filled T c) A ↔ A = U)

def Lemma2_2_SamplingStmt : Prop :=
  ∀ {n k : ℕ} (T : Digraph (Fin k)) [DecidableRel T.adj] (c : Fin n → Fin k),
    Function.Surjective c → IsOriented T → ∀ q : ℝ, 0 ≤ q →
    ((∀ J, q * (uCut (filled T c) (classUnion c J) : ℝ) ≤
        eCut (filled T c) (classUnion c J)) →
      ∀ S, q * (uCut (filled T c) S : ℝ) ≤ eCut (filled T c) S) ∧
    (2 ≤ k → (∀ J, IsProperCut J → q * (uCut (filled T c) (classUnion c J) : ℝ) <
        eCut (filled T c) (classUnion c J)) →
      ∀ S, IsProperCut S → q * (uCut (filled T c) S : ℝ) < eCut (filled T c) S)

def fiveRows : Fin 7 → ℕ := ![4, 8, 34, 65, 3, 26, 21]

def fiveTemplate : Digraph (Fin 7) where
  adj i j := (fiveRows i).testBit j.val = true
  irrefl := by decide

instance : DecidableRel fiveTemplate.adj :=
  fun i j => inferInstanceAs (Decidable ((fiveRows i).testBit j.val = true))

def fiveWeights (a b c : ℕ) : Fin 7 → ℕ := ![a, a, b, b, c, a, a]

def classOf {k : ℕ} (w : Fin k → ℕ) (v : Fin (∑ i, w i)) : Fin k :=
  (finSigmaFinEquiv.symm v : (i : Fin k) × Fin (w i)).1

abbrev fiveFamily (a b c : ℕ) := filled fiveTemplate (classOf (fiveWeights a b c))

def bandTemplate : Digraph (Fin 7) where
  adj i j := j.val + 1 = i.val ∨ i.val + 3 ≤ j.val
  irrefl i := by omega

instance : DecidableRel bandTemplate.adj :=
  fun i j => inferInstanceAs (Decidable (j.val + 1 = i.val ∨ i.val + 3 ≤ j.val))

def bandLabel (v : Fin 28) : Fin 7 :=
  if v.val < 2 then 0 else if v.val < 6 then 1 else if v.val < 11 then 2
  else if v.val < 17 then 3 else if v.val < 22 then 4 else if v.val < 26 then 5 else 6

abbrev bandGraph := filled bandTemplate bandLabel

noncomputable def rStar : ℝ := Real.sqrt ((3 + Real.sqrt 3) / 18)

def fiveRatios : Set ℝ :=
  {r | ∃ a b c : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ r = cutRatio (fiveFamily a b c)}

def Theorem1_1_FiveCliqueStmt : Prop :=
  (∀ a : ℕ, 3 ≤ a → ∃ (D : Digraph (Fin (8 * a))) (d : DecidableRel D.adj),
    letI := d
    IsStronglyConnected D ∧ IsThreeFree D ∧ HasMinimumP D 1 ∧
      beta D = 4 * a^2 - 2 * a ∧ gamma D = 8 * a^2 + 4 * a - 3 ∧
      (a = 3 → arcCount D = 195 ∧ cutRatio D = 36 / 71)) ∧ ¬ ReedPartitionConjecture

def Theorem1_2_TwoCliqueStmt : Prop :=
  ∃ (D : Digraph (Fin 28)) (d : DecidableRel D.adj),
    letI := d
    IsStronglyConnected D ∧ IsThreeFree D ∧ CoveredByTwoTransitiveCliques D ∧
      HasMinimumP D 1 ∧ cutRatio D = 42 / 83 ∧ arcCount D = 285 ∧
      beta D = 38 ∧ gamma D = 93 ∧ ∀ z L R, LockedPivot D z L R →
        uBetween D R L + (nonneighbors D z).card < 2 * eBetween D R L

def Theorem1_3_ConstantStmt : Prop :=
  IsLUB fiveRatios rStar ∧ rStar ≤ cCut ∧ cCut ≤ 1 ∧
    (CKLSLockedPivotBound (16065 / 100000) → cCut ≤ 20000 / 23213)

def Theorem1_4_SubstitutionStmt : Prop :=
  ∀ {n k : ℕ} (T : Digraph (Fin k)) (c : Fin n → Fin k)
    (D : Digraph (Fin n)) [DecidableRel D.adj],
    IsOriented T → (∀ i j l, (underlyingGraph T).Adj i j →
      (underlyingGraph T).Adj j l → ¬ (underlyingGraph T).Adj l i) →
    IsSubstitution T c D → 2 ≤ (Finset.univ.image c).card →
    (∃ J, IsProperCut (classUnion c J) ∧ PCut D (classUnion c J) ≤ 0) ∧
    2 * beta D ≤ 2 * (∑ i, beta (induced D (fiber c Finset.univ i))) + gammaExt D c

def Theorem1_5_EulerianJoinStmt : Prop :=
  ∀ {n : ℕ} (D : Digraph (Fin n)) [DecidableRel D.adj] (X Y : Finset (Fin n)),
    IsEulerian D → IsThreeFree D → IsCompleteJoin D X Y → 0 < X.card → 0 < Y.card →
    Even X.card ∧ Even Y.card ∧
    (∃ S : Finset (Fin n), 2 * S.card = n ∧
      4 * PCut D S = -((X.card : ℤ) - Y.card)^2) ∧
    lambda2 (underlyingGraph D) = min (X.card : ℝ) (Y.card : ℝ)

def Proposition5_1_TriplesStmt : Prop :=
  ∀ {n : ℕ} (D : Digraph (Fin n)) [DecidableRel D.adj],
    IsEulerian D → IsThreeFree D → 0 < arcCount D →
    lambda2 (underlyingGraph D) ≤ (n : ℝ) / 2 +
      ((t3 D : ℝ) - t1 D) / (2 * (arcCount D : ℝ))

def fourTemplate : Digraph (Fin 4) where
  adj i j := (i.val+1)%4 = j.val
  irrefl := by decide

instance : DecidableRel fourTemplate.adj :=
  fun i j => inferInstanceAs (Decidable ((i.val+1)%4 = j.val))

def residue {n : ℕ} (i : Fin n) : Fin 4 := ⟨i.val%4,Nat.mod_lt _ (by decide)⟩

abbrev cycleFour (t : ℕ) := filled fourTemplate (residue (n := 4*t))

def ReversesInterval {n : ℕ} (τ : Equiv.Perm (Fin n)) (a b : ℕ) : Prop :=
  a ≤ b ∧ b ≤ n ∧ ∀ i, (τ i).val =
    if a ≤ i.val ∧ i.val < b then a + b - 1 - i.val else i.val

def IntervalReversalStable [Fintype V] (D : Digraph V) [DecidableRel D.adj] {n : ℕ}
    (π : V ≃ Fin n) : Prop :=
  ∀ τ a b, ReversesInterval τ a b → backwardArcs D π ≤ backwardArcs D (π.trans τ)

/-- The boundaries specify nonempty consecutive half-open blocks. A pair of
positions changes order exactly when its two blocks are inverted by the block
permutation. This also fixes order within each block and outside the interval. -/
def PermutesBlocks {n : ℕ} (τ : Equiv.Perm (Fin n)) (K : ℕ) : Prop :=
  ∃ k ≤ K, ∃ b : Fin (k + 1) → ℕ, StrictMono b ∧ b (Fin.last k) ≤ n ∧
    ∃ σ : Equiv.Perm (Fin k), ∀ i j : Fin n, i < j →
      (τ j < τ i ↔ ∃ l m : Fin k, l < m ∧ σ m < σ l ∧
        (b l.castSucc ≤ i.val ∧ i.val < b l.succ) ∧
        (b m.castSucc ≤ j.val ∧ j.val < b m.succ))

def BlockPermutationStable [Fintype V] (D : Digraph V) [DecidableRel D.adj] {n : ℕ}
    (π : V ≃ Fin n) (K : ℕ) : Prop :=
  ∀ τ, PermutesBlocks τ K → backwardArcs D π ≤ backwardArcs D (π.trans τ)

def Proposition7_1_LocalOrderStmt : Prop :=
  (∀ t : ℕ, 0 < t → ∃ π : Equiv.Perm (Fin (4 * t)),
    IntervalReversalStable (cycleFour t) π ∧ backwardArcs (cycleFour t) π = 2*t^2-t ∧
    beta (cycleFour t) = t^2 ∧ gamma (cycleFour t) = 2*t^2) ∧
  ∀ K : ℕ, 2 ≤ K → ∀ ε : ℝ, 0 < ε → ∀ N : ℕ,
    ∃ (n : ℕ) (D : Digraph (Fin n)) (d : DecidableRel D.adj) (π : Equiv.Perm (Fin n)),
      letI := d
      N ≤ n ∧ IsThreeFree D ∧ 0 < gamma D ∧ IntervalReversalStable D π ∧
        BlockPermutationStable D π K ∧
        |(backwardArcs D π : ℝ) / (gamma D : ℝ) - 1| < ε ∧
        |(beta D : ℝ) / (gamma D : ℝ) - 1/2| < ε

/-- All nine numbered mathematical statements. -/
def AllResultsStmt : Prop :=
    Lemma2_1_SuffixStmt ∧
    Lemma2_2_SamplingStmt ∧
    Theorem1_1_FiveCliqueStmt ∧
    Theorem1_2_TwoCliqueStmt ∧
    Theorem1_3_ConstantStmt ∧
    Theorem1_4_SubstitutionStmt ∧
    Theorem1_5_EulerianJoinStmt ∧
    Proposition5_1_TriplesStmt ∧
    Proposition7_1_LocalOrderStmt

end ReedPartition.SpecGate
