module

public import ReedPartition.Basic
public import ReedPartition.Substitution
public import ReedPartition.FiveClique
public import ReedPartition.TwoClique
public import ReedPartition.CutConstant
public import ReedPartition.TriangleFreeSub
public import ReedPartition.EulerianLaplacian
public import ReedPartition.LocalOptima

@[expose] public section

namespace ReedPartition.FinalTheorem

open SpecGate

theorem lemma2_1 : Lemma2_1_SuffixStmt := @Substitution.lemma2_1

theorem lemma2_2 : Lemma2_2_SamplingStmt := @Substitution.lemma2_2

theorem theorem1_1 : Theorem1_1_FiveCliqueStmt := @FiveClique.theorem1_1

theorem theorem1_2 : Theorem1_2_TwoCliqueStmt := @TwoClique.theorem1_2

theorem theorem1_3 : Theorem1_3_ConstantStmt := @CutConstant.theorem1_3

theorem theorem1_4 : Theorem1_4_SubstitutionStmt := @TriangleFreeSub.theorem1_4

theorem theorem1_5 : Theorem1_5_EulerianJoinStmt := @EulerianLaplacian.theorem1_5

theorem proposition5_1 : Proposition5_1_TriplesStmt := @EulerianLaplacian.proposition5_1

theorem proposition7_1 : Proposition7_1_LocalOrderStmt := @LocalOptima.proposition7_1

abbrev AllResultsStmt : Prop := SpecGate.AllResultsStmt

theorem all_results : AllResultsStmt :=
  ⟨@lemma2_1, @lemma2_2, theorem1_1, theorem1_2, theorem1_3,
   @theorem1_4, @theorem1_5, @proposition5_1, proposition7_1⟩

end ReedPartition.FinalTheorem
