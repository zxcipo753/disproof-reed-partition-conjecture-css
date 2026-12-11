module

public import ReedPartition.SpecGate
public import ReedPartition.FinalTheorem

@[expose] public section

namespace ReedPartition.Audit

open SpecGate
open scoped BigOperators

/-- Extract the proposition from an exported proof, preserving its quantifiers. -/
def statementOf {p : Prop} (_ : p) : Prop := p

theorem lemma2_1_rfl :
    statementOf (@FinalTheorem.lemma2_1) =
      (∀ {n k : ℕ} (T : Digraph (Fin k)) [DecidableRel T.adj] (c : Fin n → Fin k),
         IsOriented T → ∀ S : Finset (Fin n), ∃ U : Finset (Fin n),
           SameProfile c U S ∧ IsSuffix c U ∧
           ∀ A, SameProfile c A S →
             uCut (filled T c) A = uCut (filled T c) U ∧
             eCut (filled T c) U ≤ eCut (filled T c) A ∧
             (eCut (filled T c) U = eCut (filled T c) A ↔ A = U)) :=
  rfl

theorem lemma2_2_rfl :
    statementOf (@FinalTheorem.lemma2_2) =
      (∀ {n k : ℕ} (T : Digraph (Fin k)) [DecidableRel T.adj] (c : Fin n → Fin k),
         Function.Surjective c → IsOriented T → ∀ q : ℝ, 0 ≤ q →
         ((∀ J, q * (uCut (filled T c) (classUnion c J) : ℝ) ≤
             eCut (filled T c) (classUnion c J)) →
           ∀ S, q * (uCut (filled T c) S : ℝ) ≤ eCut (filled T c) S) ∧
         (2 ≤ k → (∀ J, IsProperCut J → q * (uCut (filled T c) (classUnion c J) : ℝ) <
             eCut (filled T c) (classUnion c J)) →
           ∀ S, IsProperCut S → q * (uCut (filled T c) S : ℝ) < eCut (filled T c) S)) :=
  rfl

theorem theorem1_1_rfl :
    statementOf (@FinalTheorem.theorem1_1) =
      ((∀ a : ℕ, 3 ≤ a → ∃ (D : Digraph (Fin (8 * a))) (d : DecidableRel D.adj),
         let _ : DecidableRel D.adj := d
         IsStronglyConnected D ∧ IsThreeFree D ∧ HasMinimumP D 1 ∧
           beta D = 4 * a^2 - 2 * a ∧ gamma D = 8 * a^2 + 4 * a - 3 ∧
           (a = 3 → arcCount D = 195 ∧ cutRatio D = 36 / 71)) ∧ ¬ ReedPartitionConjecture) :=
  rfl

theorem theorem1_2_rfl :
    statementOf (@FinalTheorem.theorem1_2) =
      (∃ (D : Digraph (Fin 28)) (d : DecidableRel D.adj),
         let _ : DecidableRel D.adj := d
         IsStronglyConnected D ∧ IsThreeFree D ∧ CoveredByTwoTransitiveCliques D ∧
           HasMinimumP D 1 ∧ cutRatio D = 42 / 83 ∧ arcCount D = 285 ∧
           beta D = 38 ∧ gamma D = 93 ∧ ∀ z L R, LockedPivot D z L R →
             uBetween D R L + (nonneighbors D z).card < 2 * eBetween D R L) :=
  rfl

theorem theorem1_3_rfl :
    statementOf (@FinalTheorem.theorem1_3) =
      (IsLUB fiveRatios rStar ∧ rStar ≤ cCut ∧ cCut ≤ 1 ∧
         (CKLSLockedPivotBound (16065 / 100000) → cCut ≤ 20000 / 23213)) :=
  rfl

theorem theorem1_4_rfl :
    statementOf (@FinalTheorem.theorem1_4) =
      (∀ {n k : ℕ} (T : Digraph (Fin k)) (c : Fin n → Fin k)
         (D : Digraph (Fin n)) [DecidableRel D.adj],
         IsOriented T → (∀ i j l, (underlyingGraph T).Adj i j →
           (underlyingGraph T).Adj j l → ¬ (underlyingGraph T).Adj l i) →
         IsSubstitution T c D → 2 ≤ (Finset.univ.image c).card →
         (∃ J, IsProperCut (classUnion c J) ∧ PCut D (classUnion c J) ≤ 0) ∧
         2 * beta D ≤ 2 * (∑ i, beta (induced D (fiber c Finset.univ i))) + gammaExt D c) :=
  rfl

theorem theorem1_5_rfl :
    statementOf (@FinalTheorem.theorem1_5) =
      (∀ {n : ℕ} (D : Digraph (Fin n)) [DecidableRel D.adj] (X Y : Finset (Fin n)),
         IsEulerian D → IsThreeFree D → IsCompleteJoin D X Y → 0 < X.card → 0 < Y.card →
         Even X.card ∧ Even Y.card ∧
         (∃ S : Finset (Fin n), 2 * S.card = n ∧
           4 * PCut D S = -((X.card : ℤ) - Y.card)^2) ∧
         lambda2 (underlyingGraph D) = min (X.card : ℝ) (Y.card : ℝ)) :=
  rfl

theorem proposition5_1_rfl :
    statementOf (@FinalTheorem.proposition5_1) =
      (∀ {n : ℕ} (D : Digraph (Fin n)) [DecidableRel D.adj],
         IsEulerian D → IsThreeFree D → 0 < arcCount D →
         lambda2 (underlyingGraph D) ≤ (n : ℝ) / 2 +
           ((t3 D : ℝ) - t1 D) / (2 * (arcCount D : ℝ))) :=
  rfl

theorem proposition7_1_rfl :
    statementOf (@FinalTheorem.proposition7_1) =
      ((∀ t : ℕ, 0 < t → ∃ π : Equiv.Perm (Fin (4 * t)),
         IntervalReversalStable (cycleFour t) π ∧ backwardArcs (cycleFour t) π = 2*t^2-t ∧
         beta (cycleFour t) = t^2 ∧ gamma (cycleFour t) = 2*t^2) ∧
       ∀ K : ℕ, 2 ≤ K → ∀ ε : ℝ, 0 < ε → ∀ N : ℕ,
         ∃ (n : ℕ) (D : Digraph (Fin n)) (d : DecidableRel D.adj) (π : Equiv.Perm (Fin n)),
           let _ : DecidableRel D.adj := d
           N ≤ n ∧ IsThreeFree D ∧ 0 < gamma D ∧ IntervalReversalStable D π ∧
             BlockPermutationStable D π K ∧
             |(backwardArcs D π : ℝ) / (gamma D : ℝ) - 1| < ε ∧
             |(beta D : ℝ) / (gamma D : ℝ) - 1/2| < ε) :=
  rfl

theorem exports_match_spec :
    statementOf (@FinalTheorem.lemma2_1) = Lemma2_1_SuffixStmt ∧
    statementOf (@FinalTheorem.lemma2_2) = Lemma2_2_SamplingStmt ∧
    statementOf (@FinalTheorem.theorem1_1) = Theorem1_1_FiveCliqueStmt ∧
    statementOf (@FinalTheorem.theorem1_2) = Theorem1_2_TwoCliqueStmt ∧
    statementOf (@FinalTheorem.theorem1_3) = Theorem1_3_ConstantStmt ∧
    statementOf (@FinalTheorem.theorem1_4) = Theorem1_4_SubstitutionStmt ∧
    statementOf (@FinalTheorem.theorem1_5) = Theorem1_5_EulerianJoinStmt ∧
    statementOf (@FinalTheorem.proposition5_1) = Proposition5_1_TriplesStmt ∧
    statementOf (@FinalTheorem.proposition7_1) = Proposition7_1_LocalOrderStmt :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem radical_rfl : rStar = Real.sqrt ((3 + Real.sqrt 3) / 18) := rfl

theorem universal_ratio_rfl :
    cCut = sSup {r : ℝ | ∃ (n : ℕ) (_ : 2 ≤ n) (D : Digraph (Fin n))
      (d : DecidableRel D.adj), IsThreeFree D ∧ r = @cutRatio (Fin n) _ _ D d} := rfl

theorem locked_pivot_bound_rfl (μ : ℝ) :
    CKLSLockedPivotBound μ =
      (∀ n : ℕ, 2 ≤ n → ∀ (D : Digraph (Fin n)) [DecidableRel D.adj],
        IsThreeFree D → ∃ z L R, LockedPivot D z L R ∧
        (1 + μ) * (eBetween D R L : ℝ) ≤ (uBetween D R L : ℝ) + (nonneighbors D z).card) := rfl

theorem feedback_set_equivalence {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) [DecidableRel D.adj] : beta D = minFeedbackArcSet D :=
  Basic.beta_eq_minFeedbackArcSet D

theorem bundle_rfl :
    statementOf FinalTheorem.all_results =
      (Lemma2_1_SuffixStmt ∧
       Lemma2_2_SamplingStmt ∧
       Theorem1_1_FiveCliqueStmt ∧
       Theorem1_2_TwoCliqueStmt ∧
       Theorem1_3_ConstantStmt ∧
       Theorem1_4_SubstitutionStmt ∧
       Theorem1_5_EulerianJoinStmt ∧
       Proposition5_1_TriplesStmt ∧
       Proposition7_1_LocalOrderStmt) := rfl

theorem verified_bundle : SpecGate.AllResultsStmt := FinalTheorem.all_results

end ReedPartition.Audit
