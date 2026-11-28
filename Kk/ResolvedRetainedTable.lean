import Kk.ResolvedDiaryRetention
import Kk.OneGapFiniteSelection
import Mathlib.Tactic

/-!
# Literal retained graph reconstruction from block and coding data

Auxiliary blocks are cliques, with zero edges to all prior blocks.
The only remaining ordinary bits are columns into retained coding
vertices. Thus a normalized block partition, marked coding ranks,
and the selected columns determine the complete retained table.
-/

namespace Kk
open SuccessorTree.V10

theorem resolvedFairEventEdge_same_block
    (s0 : ResolvedBareStage 4 (resolvedEvenTail 0)) (hEmpty : s0.old = ∅)
    (p q : Nat) (hNe : p ≠ q)
    (hSame : resolvedFairVertexEventIndex s0 p = resolvedFairVertexEventIndex s0 q) :
    resolvedFairEventEdge s0 p q = true := by
  let k := resolvedFairVertexEventIndex s0 p
  have hp : resolvedFairEventVertex s0 p ∈ (resolvedFairEvent s0 k).block :=
    resolvedFairEventVertex_mem_block s0 p
  have hq : resolvedFairEventVertex s0 q ∈ (resolvedFairEvent s0 k).block := by
    rw [show k = resolvedFairVertexEventIndex s0 q from hSame]
    exact resolvedFairEventVertex_mem_block s0 q
  have hpPost : resolvedFairEventVertex s0 p ∈ (resolvedFairEvent s0 k).postOld :=
    Finset.mem_union.mpr (Or.inr (List.mem_toFinset.mpr hp))
  have hqPost : resolvedFairEventVertex s0 q ∈ (resolvedFairEvent s0 k).postOld :=
    Finset.mem_union.mpr (Or.inr (List.mem_toFinset.mpr hq))
  have hDistinct : resolvedFairEventVertex s0 p ≠ resolvedFairEventVertex s0 q :=
    fun he => hNe (resolvedFairEventVertex_injective s0 hEmpty he)
  exact (resolvedFairEvent_agreement s0 k _ _ (Or.inl hpPost) (Or.inl hqPost)).trans
    ((resolvedFairEvent_certificate s0 k).block_clique _ (List.mem_toFinset.mpr hp)
      _ (List.mem_toFinset.mpr hq) hDistinct)

/-- Complete ordinary graph equality follows from the normalized block
partition and selected columns. No full graph-table equality is an
input. The two event schedules may be entirely different. -/
theorem resolvedRetainedTables_eq_of_blocks_and_columns
    (s t : ResolvedBareStage 4 (resolvedEvenTail 0))
    (hs : s.old = ∅) (ht : t.old = ∅)
    {m d : Nat} (f g : Fin m → Nat) (hf : StrictMono f) (hg : StrictMono g)
    (a b : Fin d → Nat)
    (hCodesF : ∀ i, (resolvedFairEvent s (resolvedFairVertexEventIndex s (f i))).kind =
      .code ↔ ∃ j, f i = resolvedFairEventCodePosition s (a j))
    (hCodesG : ∀ i, (resolvedFairEvent t (resolvedFairVertexEventIndex t (g i))).kind =
      .code ↔ ∃ j, g i = resolvedFairEventCodePosition t (b j))
    (hRanks : ∀ i j, f i = resolvedFairEventCodePosition s (a j) ↔
      g i = resolvedFairEventCodePosition t (b j))
    (hBlocks : ∀ i j, resolvedFairVertexEventIndex s (f i) =
      resolvedFairVertexEventIndex s (f j) ↔
      resolvedFairVertexEventIndex t (g i) = resolvedFairVertexEventIndex t (g j))
    (hColumns : ∀ i j, resolvedFairEventEdge s (f i) (resolvedFairEventCodePosition s (a j)) =
      resolvedFairEventEdge t (g i) (resolvedFairEventCodePosition t (b j))) :
    ∀ i j, resolvedFairEventEdge s (f i) (f j) =
      resolvedFairEventEdge t (g i) (g j) := by
  have hOrdered : ∀ i j : Fin m, i < j →
      resolvedFairEventEdge s (f i) (f j) = resolvedFairEventEdge t (g i) (g j) := by
    intro i j hij
    by_cases hSame : resolvedFairVertexEventIndex s (f i) =
        resolvedFairVertexEventIndex s (f j)
    · exact (resolvedFairEventEdge_same_block s hs _ _ (ne_of_lt (hf hij)) hSame).trans
        (resolvedFairEventEdge_same_block t ht _ _ (ne_of_lt (hg hij))
          ((hBlocks i j).mp hSame)).symm
    · by_cases hCode : (resolvedFairEvent s (resolvedFairVertexEventIndex s (f j))).kind = .code
      · obtain ⟨l,hl⟩ := (hCodesF j).mp hCode
        have hl' := (hRanks j l).mp hl
        have h := hColumns i l
        rwa [← hl,← hl'] at h
      · have hCode' : (resolvedFairEvent t (resolvedFairVertexEventIndex t (g j))).kind ≠ .code := by
          intro h
          obtain ⟨l,hl⟩ := (hCodesG j).mp h
          exact hCode ((hCodesF j).mpr ⟨l,(hRanks j l).mpr hl⟩)
        have hLt := lt_of_le_of_ne (resolvedFairVertexEventIndex_mono s (hf hij).le) hSame
        have hLt' := lt_of_le_of_ne (resolvedFairVertexEventIndex_mono t (hg hij).le)
          (fun h => hSame ((hBlocks i j).mpr h))
        exact (resolvedFairEventEdge_auxiliary_prior_zero s hs _ _ hLt hCode).1.trans
          (resolvedFairEventEdge_auxiliary_prior_zero t ht _ _ hLt' hCode').1.symm
  intro i j
  rcases lt_trichotomy i j with h | h | h
  · exact hOrdered i j h
  · subst j
    exact (resolvedFairEventEdge_loops s (f i)).trans (resolvedFairEventEdge_loops t (g i)).symm
  · exact (resolvedFairEventEdge_sym s (f i) (f j)).trans
      ((hOrdered j i h).trans (resolvedFairEventEdge_sym t (g j) (g i)))

/-- The block reconstruction also identifies the full padded L+/E
code, not only its underlying ordinary graph. -/
theorem resolvedRetainedCodes_eq_of_blocks_and_columns
    (s t : ResolvedBareStage 4 (resolvedEvenTail 0))
    (hs : s.old = ∅) (ht : t.old = ∅)
    {m d : Nat} (f g : Fin m → Nat) (hf : StrictMono f) (hg : StrictMono g)
    (a b : Fin d → Nat)
    (hCodesF : ∀ i, (resolvedFairEvent s (resolvedFairVertexEventIndex s (f i))).kind =
      .code ↔ ∃ j, f i = resolvedFairEventCodePosition s (a j))
    (hCodesG : ∀ i, (resolvedFairEvent t (resolvedFairVertexEventIndex t (g i))).kind =
      .code ↔ ∃ j, g i = resolvedFairEventCodePosition t (b j))
    (hRanks : ∀ i j, f i = resolvedFairEventCodePosition s (a j) ↔
      g i = resolvedFairEventCodePosition t (b j))
    (hBlocks : ∀ i j, resolvedFairVertexEventIndex s (f i) =
      resolvedFairVertexEventIndex s (f j) ↔
      resolvedFairVertexEventIndex t (g i) = resolvedFairVertexEventIndex t (g j))
    (hColumns : ∀ i j, resolvedFairEventEdge s (f i) (resolvedFairEventCodePosition s (a j)) =
      resolvedFairEventEdge t (g i) (resolvedFairEventCodePosition t (b j))) :
    oneGapFiniteRetainedCode (resolvedFairEventEdge s) f =
      oneGapFiniteRetainedCode (resolvedFairEventEdge t) g :=
  oneGapFiniteRetainedCode_eq_of_graph (resolvedFairEventEdge s) (resolvedFairEventEdge t)
    f g hf hg (resolvedRetainedTables_eq_of_blocks_and_columns s t hs ht f g hf hg a b
      hCodesF hCodesG hRanks hBlocks hColumns)

end Kk
