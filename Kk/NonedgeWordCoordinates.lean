import Kk.NonedgeBlockDecoder
import Kk.ResolvedRetainedTable
import Kk.OneGapInverseSource
import Mathlib.Tactic

/-!
# Normalized coordinates of a retained block word

Read the same positive normalized batch schedule in two actual
realizations. Each occurrence contributes its entire literal block.
The common sizes, coding labels and columns determine both retained
graph tables. This is a local descriptor interface, not yet the
construction of the realization from an arbitrary selected pair.
-/

namespace Kk
open NonedgeHistory
open SuccessorTree.V10

structure RetainedWordRealization
    (s0 : ResolvedBareStage 4 (resolvedEvenTail 0))
    {n : Nat} (word : Fin n → DiaryBlock) where
  positions : Finset Nat
  target : Bool → Nat
  occurrence : Fin n → Nat
  increasing : StrictMono occurrence
  size_eq : ∀ a, (resolvedFairEventBlock s0 (occurrence a)).length = (word a).size
  code_iff : ∀ a, (resolvedFairEvent s0 (occurrence a)).kind = .code ↔
    ∃ b, (word a).code = some b
  coding_label : ∀ a b, (word a).code = some b ↔
    occurrence a = resolvedFairCodingEvent s0 (target b)
  column_eq : ∀ a p, resolvedFairEventBoundary s0 (occurrence a) ≤ p →
    p < resolvedFairEventBoundary s0 (occurrence a+1) → ∀ b : Bool,
      resolvedFairEventEdge s0 p (resolvedFairEventCodePosition s0 (target b)) =
        if b then (word a).bits.2 else (word a).bits.1
  complete : ∀ p, p ∈ positions ↔ ∃ a,
    resolvedFairEventBoundary s0 (occurrence a) ≤ p ∧
    p < resolvedFairEventBoundary s0 (occurrence a+1)

def diaryWordSize {n : Nat} (word : Fin n → DiaryBlock) (a : Nat) : Nat :=
  if ha : a < n then (word ⟨a,ha⟩).size else 1

theorem diaryWordSize_positive {n : Nat} (word : Fin n → DiaryBlock)
    (h : ∀ a, 0 < (word a).size) : ∀ a, 0 < diaryWordSize word a := by
  intro a
  by_cases ha : a < n
  · simpa [diaryWordSize,ha] using h ⟨a,ha⟩
  · simp [diaryWordSize,ha]

namespace RetainedWordRealization

variable {s0 : ResolvedBareStage 4 (resolvedEvenTail 0)}
variable {n : Nat} {word : Fin n → DiaryBlock}

theorem word_positive (R : RetainedWordRealization s0 word) :
    ∀ a, 0 < (word a).size := by
  intro a
  rw [← R.size_eq]
  exact resolvedFairEventBlock_positive s0 (R.occurrence a)

def wordIndex (word : Fin n → DiaryBlock) (h : ∀ a, 0 < (word a).size)
    (k : Nat) (hk : k < oneGapBatchBoundary (diaryWordSize word) n) : Fin n :=
  ⟨oneGapBatchIndex (diaryWordSize word) (diaryWordSize_positive word h) k,
    (oneGapBatchLocation_before_boundary (diaryWordSize word)
      (diaryWordSize_positive word h) k n).mpr hk⟩

def wordOffset (word : Fin n → DiaryBlock) (h : ∀ a, 0 < (word a).size)
    (k : Nat) : Nat :=
  (oneGapBatchLocation (diaryWordSize word) (diaryWordSize_positive word h) k).2.val

theorem wordOffset_lt (word : Fin n → DiaryBlock) (h : ∀ a, 0 < (word a).size)
    (k : Nat) (hk : k < oneGapBatchBoundary (diaryWordSize word) n) :
    wordOffset word h k < (word (wordIndex word h k hk)).size := by
  let loc := oneGapBatchLocation (diaryWordSize word) (diaryWordSize_positive word h) k
  have hi : loc.1 < n := (wordIndex word h k hk).isLt
  have hh := loc.2.isLt
  change loc.2.val < diaryWordSize word loc.1 at hh
  have hSize : diaryWordSize word loc.1 =
      (word (wordIndex word h k hk)).size := by
    change diaryWordSize word loc.1 = (word ⟨loc.1,hi⟩).size
    exact dif_pos hi
  rw [hSize] at hh
  exact hh

noncomputable def position (R : RetainedWordRealization s0 word)
    (k : Fin (oneGapBatchBoundary (diaryWordSize word) n)) : Nat :=
  resolvedFairEventBoundary s0 (R.occurrence (wordIndex word R.word_positive k.val k.isLt)) +
    wordOffset word R.word_positive k.val

theorem position_bounds (R : RetainedWordRealization s0 word)
    (k : Fin (oneGapBatchBoundary (diaryWordSize word) n)) :
    let a := wordIndex word R.word_positive k.val k.isLt
    resolvedFairEventBoundary s0 (R.occurrence a) ≤ R.position k ∧
      R.position k < resolvedFairEventBoundary s0 (R.occurrence a+1) := by
  dsimp only
  have hb := wordOffset_lt word R.word_positive k.val k.isLt
  rw [← R.size_eq] at hb
  unfold position
  unfold resolvedFairEventBoundary
  rw [oneGapBatchBoundary_succ]
  exact ⟨Nat.le_add_right _ _,Nat.add_lt_add_left hb _⟩

theorem position_event (R : RetainedWordRealization s0 word)
    (k : Fin (oneGapBatchBoundary (diaryWordSize word) n)) :
    resolvedFairVertexEventIndex s0 (R.position k) =
      R.occurrence (wordIndex word R.word_positive k.val k.isLt) :=
  (oneGapBatchIndex_eq_iff _ (resolvedFairEventBlock_positive s0) _ _).mpr
    (R.position_bounds k)

theorem position_strictMono (R : RetainedWordRealization s0 word) :
    StrictMono R.position := by
  intro k l hkl
  let size := diaryWordSize word
  let hp := diaryWordSize_positive word R.word_positive
  let a := wordIndex word R.word_positive k.val k.isLt
  let b := wordIndex word R.word_positive l.val l.isLt
  have hOrder := (oneGapBatchPosition_lt_iff size hp
    (oneGapBatchLocation size hp k.val) (oneGapBatchLocation size hp l.val)).mp
    (by rw [oneGapBatchPosition_location,oneGapBatchPosition_location]; exact hkl)
  change a.val < b.val ∨ (a.val = b.val ∧
    wordOffset word R.word_positive k.val < wordOffset word R.word_positive l.val) at hOrder
  rcases hOrder with h | ⟨he,h⟩
  · have hOcc : R.occurrence a < R.occurrence b := R.increasing h
    have hBound := (oneGapBatchBoundary_strictMono _
      (resolvedFairEventBlock_positive s0)).monotone (Nat.succ_le_of_lt hOcc)
    exact (R.position_bounds k).2.trans_le (hBound.trans (R.position_bounds l).1)
  · have hab : a = b := Fin.ext he
    change resolvedFairEventBoundary s0 (R.occurrence a) +
        wordOffset word R.word_positive k.val <
      resolvedFairEventBoundary s0 (R.occurrence b) +
        wordOffset word R.word_positive l.val
    rw [hab]
    exact Nat.add_lt_add_left h _

theorem position_at (R : RetainedWordRealization s0 word)
    (a : Fin n) (j : Nat) (hj : j < (word a).size) :
    ∃ k : Fin (oneGapBatchBoundary (diaryWordSize word) n),
      (wordIndex word R.word_positive k.val k.isLt) = a ∧
      R.position k = resolvedFairEventBoundary s0 (R.occurrence a)+j := by
  let size := diaryWordSize word
  let hp := diaryWordSize_positive word R.word_positive
  have hsize : j < size a.val := by simpa [size,diaryWordSize,a.isLt] using hj
  let t : (m : Nat) × Fin (size m) := ⟨a.val,⟨j,hsize⟩⟩
  let k := oneGapBatchPosition size t
  have hBounds := oneGapBatchPosition_bounds size t
  have hle := (oneGapBatchBoundary_strictMono size hp).monotone (Nat.succ_le_of_lt a.isLt)
  have hk : k < oneGapBatchBoundary size n := hBounds.2.trans_le hle
  let K : Fin (oneGapBatchBoundary size n) := ⟨k,hk⟩
  have ht : oneGapBatchLocation size hp k = t := oneGapBatchLocation_position size hp t
  have hi : wordIndex word R.word_positive K.val K.isLt = a := by
    apply Fin.ext
    exact congrArg (fun z : (m : Nat) × Fin (size m) => z.1) ht
  have ho : wordOffset word R.word_positive K.val = j :=
    congrArg (fun z : (m : Nat) × Fin (size m) => z.2.val) ht
  refine ⟨K,hi,?_⟩
  unfold position
  rw [hi,ho]

theorem position_range (R : RetainedWordRealization s0 word) :
    Set.range R.position = (R.positions : Set Nat) := by
  ext p
  constructor
  · rintro ⟨k,rfl⟩
    exact (R.complete _).mpr ⟨_,R.position_bounds k⟩
  · intro hp
    obtain ⟨a,h0,h1⟩ := (R.complete p).mp hp
    have hb : resolvedFairEventBoundary s0 (R.occurrence a+1) =
        resolvedFairEventBoundary s0 (R.occurrence a)+(word a).size := by
      unfold resolvedFairEventBoundary
      rw [oneGapBatchBoundary_succ,R.size_eq]
    let j := p-resolvedFairEventBoundary s0 (R.occurrence a)
    have hj : j < (word a).size := by dsimp [j]; omega
    obtain ⟨k,_,hk⟩ := R.position_at a j hj
    exact ⟨k,by rw [hk]; dsimp [j]; omega⟩

theorem position_coding_iff (R : RetainedWordRealization s0 word)
    (k : Fin (oneGapBatchBoundary (diaryWordSize word) n)) (b : Bool) :
    R.position k = resolvedFairEventCodePosition s0 (R.target b) ↔
      (word (wordIndex word R.word_positive k.val k.isLt)).code = some b := by
  let a := wordIndex word R.word_positive k.val k.isLt
  constructor
  · intro he
    apply (R.coding_label a b).mpr
    rw [← R.position_event k,he,resolvedFairVertexEventIndex_codePosition]
  · intro he
    have hCode := (R.coding_label a b).mp he
    have hSize : (resolvedFairEventBlock s0 (R.occurrence a)).length = 1 := by
      rw [hCode]
      simp [resolvedFairEventBlock,(resolvedFairCodingEvent_spec s0 (R.target b)).2]
    have hb := R.position_bounds k
    have hEnd : resolvedFairEventBoundary s0 (R.occurrence a+1) =
        resolvedFairEventBoundary s0 (R.occurrence a)+1 := by
      unfold resolvedFairEventBoundary
      rw [oneGapBatchBoundary_succ,hSize]
    change resolvedFairEventBoundary s0 (R.occurrence a) ≤ R.position k ∧
      R.position k < resolvedFairEventBoundary s0 (R.occurrence a+1) at hb
    change R.position k = resolvedFairEventBoundary s0 (resolvedFairCodingEvent s0 (R.target b))
    rw [← hCode]
    omega

theorem graph_eq
    (R : RetainedWordRealization s0 word) (hs : s0.old = ∅)
    {t0 : ResolvedBareStage 4 (resolvedEvenTail 0)} (T : RetainedWordRealization t0 word)
    (ht : t0.old = ∅) :
    ∀ k l, resolvedFairEventEdge s0 (R.position k) (R.position l) =
      resolvedFairEventEdge t0 (T.position k) (T.position l) := by
  let a : Fin 2 → Nat := fun j => R.target (decide (j = 1))
  let b : Fin 2 → Nat := fun j => T.target (decide (j = 1))
  apply resolvedRetainedTables_eq_of_blocks_and_columns s0 t0 hs ht
    R.position T.position R.position_strictMono T.position_strictMono a b
  · intro k
    rw [R.position_event,R.code_iff]
    constructor
    · rintro ⟨c,hc⟩
      cases c
      · exact ⟨0,(R.position_coding_iff k false).mpr hc⟩
      · exact ⟨1,(R.position_coding_iff k true).mpr hc⟩
    · rintro ⟨j,hj⟩
      exact ⟨decide (j = 1),(R.position_coding_iff k _).mp hj⟩
  · intro k
    rw [T.position_event,T.code_iff]
    constructor
    · rintro ⟨c,hc⟩
      cases c
      · exact ⟨0,(T.position_coding_iff k false).mpr hc⟩
      · exact ⟨1,(T.position_coding_iff k true).mpr hc⟩
    · rintro ⟨j,hj⟩
      exact ⟨decide (j = 1),(T.position_coding_iff k _).mp hj⟩
  · intro k j
    exact (R.position_coding_iff k (decide (j = 1))).trans
      (T.position_coding_iff k (decide (j = 1))).symm
  · intro k l
    simp only [R.position_event,T.position_event,
      R.increasing.injective.eq_iff,T.increasing.injective.eq_iff]
  · intro k j
    exact (R.column_eq _ _ (R.position_bounds k).1 (R.position_bounds k).2
      (decide (j = 1))).trans
      (T.column_eq _ _ (T.position_bounds k).1 (T.position_bounds k).2
        (decide (j = 1))).symm

theorem finiteCode_eq_finsetCode (G : Nat → Nat → Bool) {m : Nat}
    (f : Fin m → Nat) (hf : StrictMono f) (P : Finset Nat)
    (hRange : Set.range f = (P : Set Nat)) :
    oneGapFiniteRetainedCode G f =
      oneGapRetainedCode G (oneGapFinsetSelectionExtend P) P.card := by
  obtain ⟨hm,hEq⟩ := strictMono_fin_same_range_cast f (P.orderEmbOfFin rfl)
    hf (P.orderEmbOfFin rfl).strictMono (by rw [P.range_orderEmbOfFin rfl]; exact hRange)
  subst m
  symm
  apply oneGapFiniteRetainedCode_extension_independent G f hf
    (oneGapFinsetSelectionExtend P) (oneGapFinsetSelectionExtend_strictMono P)
  intro i
  exact (oneGapFiniteSelectionExtend_apply (P.orderEmbOfFin rfl) i).trans (hEq i).symm

theorem fullCode_eq
    (R : RetainedWordRealization s0 word) (hs : s0.old = ∅)
    {t0 : ResolvedBareStage 4 (resolvedEvenTail 0)} (T : RetainedWordRealization t0 word)
    (ht : t0.old = ∅) :
    oneGapRetainedCode (resolvedFairEventEdge s0)
      (oneGapFinsetSelectionExtend R.positions) R.positions.card =
    oneGapRetainedCode (resolvedFairEventEdge t0)
      (oneGapFinsetSelectionExtend T.positions) T.positions.card := by
  rw [← finiteCode_eq_finsetCode _ R.position R.position_strictMono _ R.position_range,
    ← finiteCode_eq_finsetCode _ T.position T.position_strictMono _ T.position_range]
  exact oneGapFiniteRetainedCode_eq_of_graph _ _ R.position T.position
    R.position_strictMono T.position_strictMono (R.graph_eq hs T ht)

/-- Both coding prefixes end at the same normalized block boundary. -/
theorem codingPrefix_eq
    (R : RetainedWordRealization s0 word) (hs : s0.old = ∅)
    {t0 : ResolvedBareStage 4 (resolvedEvenTail 0)} (T : RetainedWordRealization t0 word)
    (ht : t0.old = ∅) (a : Fin n) (b : Bool) (hc : (word a).code = some b) :
    let P := R.positions.filter (fun p => p ≤ resolvedFairEventCodePosition s0 (R.target b))
    let Q := T.positions.filter (fun p => p ≤ resolvedFairEventCodePosition t0 (T.target b))
    oneGapRetainedCode (resolvedFairEventEdge s0) (oneGapFinsetSelectionExtend P) P.card =
      oneGapRetainedCode (resolvedFairEventEdge t0) (oneGapFinsetSelectionExtend Q) Q.card := by
  dsimp only
  let size := diaryWordSize word
  let m := oneGapBatchBoundary size (a.val+1)
  have hm : m ≤ oneGapBatchBoundary size n :=
    (oneGapBatchBoundary_strictMono size
      (diaryWordSize_positive word R.word_positive)).monotone (Nat.succ_le_of_lt a.isLt)
  let f : Fin m → Nat := fun k => R.position (Fin.castLE hm k)
  let g : Fin m → Nat := fun k => T.position (Fin.castLE hm k)
  have hf : StrictMono f := fun _ _ h => R.position_strictMono h
  have hg : StrictMono g := fun _ _ h => T.position_strictMono h
  have hRange {v0 : ResolvedBareStage 4 (resolvedEvenTail 0)}
      (V : RetainedWordRealization v0 word) :
      Set.range (fun k : Fin m => V.position (Fin.castLE hm k)) =
        ((V.positions.filter
          (fun p => p ≤ resolvedFairEventCodePosition v0 (V.target b))) : Set Nat) := by
    let hp := diaryWordSize_positive word V.word_positive
    have hCode := (V.coding_label a b).mp hc
    have hSize : (resolvedFairEventBlock v0 (V.occurrence a)).length = 1 := by
      rw [hCode]
      simp [resolvedFairEventBlock,(resolvedFairCodingEvent_spec v0 (V.target b)).2]
    have hEnd : resolvedFairEventBoundary v0 (V.occurrence a+1) =
        resolvedFairEventCodePosition v0 (V.target b)+1 := by
      unfold resolvedFairEventCodePosition resolvedFairEventBoundary
      rw [oneGapBatchBoundary_succ,hSize,hCode]
    have hCut (k : Fin (oneGapBatchBoundary size n)) :
        k.val < m ↔ V.position k ≤ resolvedFairEventCodePosition v0 (V.target b) := by
      let z := wordIndex word V.word_positive k.val k.isLt
      have hIndex : k.val < m ↔ z.val ≤ a.val := by
        change k.val < oneGapBatchBoundary size (a.val+1) ↔
          (oneGapBatchLocation size hp k.val).1 ≤ a.val
        exact (oneGapBatchLocation_before_boundary size hp k.val (a.val+1)).symm.trans
          Nat.lt_succ_iff
      rw [hIndex]
      constructor
      · intro hza
        have hOcc := V.increasing.monotone (show z ≤ a from hza)
        have hb := (oneGapBatchBoundary_strictMono _
          (resolvedFairEventBlock_positive v0)).monotone (Nat.succ_le_succ hOcc)
        have hk : V.position k < resolvedFairEventBoundary v0 (V.occurrence a+1) :=
          (V.position_bounds k).2.trans_le hb
        rw [hEnd] at hk
        omega
      · intro hPos
        by_contra hza
        have hlt : a < z := lt_of_not_ge hza
        have hOcc := V.increasing hlt
        have hb := (oneGapBatchBoundary_strictMono _
          (resolvedFairEventBlock_positive v0)).monotone (Nat.succ_le_of_lt hOcc)
        have hk : resolvedFairEventBoundary v0 (V.occurrence a+1) ≤ V.position k :=
          hb.trans (V.position_bounds k).1
        rw [hEnd] at hk
        omega
    ext p
    constructor
    · rintro ⟨k,rfl⟩
      exact Finset.mem_filter.mpr ⟨(V.complete _).mpr ⟨_,V.position_bounds (Fin.castLE hm k)⟩,
        (hCut (Fin.castLE hm k)).mp k.isLt⟩
    · intro h
      obtain ⟨hMem,hPos⟩ := Finset.mem_filter.mp h
      obtain ⟨k,hk⟩ := (Set.ext_iff.mp V.position_range p).mpr hMem
      have hlt := (hCut k).mpr (by rw [hk]; exact hPos)
      refine ⟨⟨k.val,hlt⟩,?_⟩
      exact hk
  rw [← finiteCode_eq_finsetCode _ f hf _ (hRange R),
    ← finiteCode_eq_finsetCode _ g hg _ (hRange T)]
  exact oneGapFiniteRetainedCode_eq_of_graph _ _ f g hf hg
    (fun k l => R.graph_eq hs T ht (Fin.castLE hm k) (Fin.castLE hm l))

end RetainedWordRealization
end Kk
