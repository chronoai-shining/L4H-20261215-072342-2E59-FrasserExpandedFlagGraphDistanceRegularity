import Target
import Mathlib

universe a b

private abbrev FanoPoint := ULift.{a} (Fin 7)
private abbrev FanoBlock := ULift.{b} (Fin 7)

/-- The seven blocks are the translates of the difference set {0, 1, 3}. -/
private def fanoIncidence (p : FanoPoint.{a}) (b : FanoBlock.{b}) : Prop :=
  let d := (p.down.val + 7 - b.down.val) % 7
  d = 0 ∨ d = 1 ∨ d = 3

private instance (p : FanoPoint.{a}) (b : FanoBlock.{b}) : Decidable (fanoIncidence p b) := by
  unfold fanoIncidence
  infer_instance

private theorem fano_unique_block :
    ∀ ⦃p q : FanoPoint.{a}⦄, p ≠ q → ∃! b : FanoBlock.{b}, fanoIncidence p b ∧ fanoIncidence q b := by
  have h : ∀ p q : FanoPoint.{a}, p ≠ q →
      ((Finset.univ : Finset FanoBlock.{b}).filter (fun b => fanoIncidence p b ∧ fanoIncidence q b)).card = 1 := by
    decide
  intro p q hne
  obtain ⟨b,hb⟩ := Finset.card_eq_one.mp (h p q hne)
  refine ⟨b,?_,?_⟩
  · have hm : b ∈ (Finset.univ : Finset FanoBlock.{b}).filter
        (fun b => fanoIncidence p b ∧ fanoIncidence q b) := by rw [hb]; simp
    exact (Finset.mem_filter.mp hm).2
  · intro c hc
    have hm : c ∈ (Finset.univ : Finset FanoBlock.{b}).filter
        (fun b => fanoIncidence p b ∧ fanoIncidence q b) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc⟩
    exact Finset.mem_singleton.mp (hb ▸ hm)

private theorem fano_block_size (b : FanoBlock.{b}) :
    Nat.card {p : FanoPoint.{a} // fanoIncidence p b} = 3 := by
  have h : ∀ b : FanoBlock.{b}, ((Finset.univ : Finset FanoPoint.{a}).filter
    (fun p => fanoIncidence p b)).card = 3 := by decide
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype (fun p => fanoIncidence p b)]
  exact h b

private abbrev FanoVertex := FrasserExpandedFlagVertex fanoIncidence.{a,b} 2

private abbrev fanoGraph : SimpleGraph FanoVertex.{a,b} :=
  frasserExpandedFlagGraph fanoIncidence 2

private instance : DecidableRel (fanoGraph.{a,b}.Adj) :=
  fun x y =>
    match x, y with
    | .inl x, .inl y => inferInstanceAs (Decidable (x.1 = y.1 ∧ x ≠ y))
    | .inl x, .inr y => inferInstanceAs (Decidable (x.1 = y.val.1))
    | .inr x, .inl y => inferInstanceAs (Decidable (y.1 = x.val.1))
    | .inr x, .inr y => inferInstanceAs (Decidable (x.val.2 = y.val.2 ∧ x ≠ y))

private def pointZero : FanoVertex.{a,b} := Sum.inl (⟨0⟩,0)
private def pointTwin : FanoVertex.{a,b} := Sum.inl (⟨0⟩,1)
private def flagZero : FanoVertex.{a,b} := Sum.inr ⟨(⟨0⟩,⟨0⟩),by decide⟩

private theorem fano_common_neighbor_card (x y : FanoVertex.{a,b}) :
    Nat.card {z : FanoVertex // fanoGraph.dist x z = 1 ∧ fanoGraph.dist y z = 1} =
      ((Finset.univ : Finset FanoVertex).filter (fun z => fanoGraph.Adj x z ∧ fanoGraph.Adj y z)).card := by
  have he : (fun z => fanoGraph.dist x z = 1 ∧ fanoGraph.dist y z = 1) =
      (fun z => fanoGraph.Adj x z ∧ fanoGraph.Adj y z) := by
    funext z
    simp only [SimpleGraph.dist_eq_one_iff_adj]
  rw [he,Nat.card_eq_fintype_card,Fintype.card_subtype]

private theorem fano_not_distance_regular : ¬ wishpool_target_prop.{a,b} := by
  intro h
  obtain ⟨_,c,hc⟩ := h FanoPoint.{a} FanoBlock.{b} fanoIncidence 2 3 (by simp [FanoPoint,FanoBlock]) (by decide)
    fano_unique_block fano_block_size (by decide)
  have hPoint := hc pointZero.{a,b} pointTwin 1 1
  have hFlag := hc pointZero.{a,b} flagZero 1 1
  have hp : fanoGraph.dist pointZero.{a,b} pointTwin = 1 :=
    SimpleGraph.dist_eq_one_iff_adj.mpr (by decide)
  have hf : fanoGraph.dist pointZero.{a,b} flagZero = 1 :=
    SimpleGraph.dist_eq_one_iff_adj.mpr (by decide)
  change Nat.card {z : FanoVertex // fanoGraph.dist pointZero.{a,b} z = 1 ∧
    fanoGraph.dist pointTwin z = 1} = c 1 1 (fanoGraph.dist pointZero.{a,b} pointTwin) at hPoint
  change Nat.card {z : FanoVertex // fanoGraph.dist pointZero.{a,b} z = 1 ∧
    fanoGraph.dist flagZero z = 1} = c 1 1 (fanoGraph.dist pointZero.{a,b} flagZero) at hFlag
  rw [fano_common_neighbor_card,hp] at hPoint
  rw [fano_common_neighbor_card,hf] at hFlag
  have hpc : ((Finset.univ : Finset FanoVertex).filter
    (fun z => fanoGraph.Adj pointZero.{a,b} z ∧ fanoGraph.Adj pointTwin z)).card = 3 := by decide
  have hfc : ((Finset.univ : Finset FanoVertex).filter
    (fun z => fanoGraph.Adj pointZero.{a,b} z ∧ fanoGraph.Adj flagZero z)).card = 1 := by decide
  omega

theorem wishpool_disproof : ¬ _root_.wishpool_target_prop :=
  fano_not_distance_regular
