import Kk.NonedgeActualWord
import Kk.OneGapInverseSource
import Mathlib.Tactic

/-!
# Equal actual histories determine both source codes

The orientation is recovered from the chronological order of the
two coded blocks in the common word. This avoids identifying the
negative split child with the first coded original.
-/

namespace Kk
open NonedgeHistory SuccessorTree.V10

@[simp] theorem nativeWordTarget_survivor (i j : Nat) (b : Bool) :
    nativeWordTarget i j b b = j := by simp [nativeWordTarget]

@[simp] theorem nativeWordTarget_first (i j : Nat) (b : Bool) :
    nativeWordTarget i j b (!b) = i := by cases b <;> rfl

theorem nativeNonedge_selectedCode_mem
    (s0 : ResolvedBareStage 4 (resolvedEvenTail 0)) (i j v : Nat)
    (hij : i < j) (hv : v = i ∨ v = j) :
    resolvedFairEventCodePosition s0 v ∈
      resolvedFairRetainedPositions s0 (resolvedDiaryKeep s0 {i,j}) j := by
  classical
  apply (resolvedFairRetainedPositions_mem_iff s0 _ j _).mpr
  refine ⟨(resolvedFairEventCodePosition_strictMono s0).monotone ?_,?_⟩
  · rcases hv with rfl | rfl
    · exact hij.le
    · exact le_rfl
  · rw [resolvedFairVertexEventIndex_codePosition]
    unfold resolvedDiaryKeep
    rw [resolvedFairSelectedKeep_code]
    apply decide_eq_true
    rcases hv with rfl | rfl <;> simp

theorem RetainedWordRealization.code_label_occurs
    {s0 : ResolvedBareStage 4 (resolvedEvenTail 0)} {n : Nat}
    {word : Fin n → DiaryBlock} (R : RetainedWordRealization s0 word)
    (b : Bool) (hMem : resolvedFairEventCodePosition s0 (R.target b) ∈ R.positions) :
    ∃ a, (word a).code = some b := by
  obtain ⟨a,h0,h1⟩ := (R.complete _).mp hMem
  have hIndex := resolvedFairEvent_interval_index s0 (R.occurrence a)
    (resolvedFairEventCodePosition s0 (R.target b)) h0 h1
  rw [resolvedFairVertexEventIndex_codePosition] at hIndex
  exact ⟨a,(R.coding_label a b).mpr hIndex.symm⟩

/-- The chronological first coding label agrees in two realizations
of a common word, because the two actual code occurrences are
strictly ordered. -/
theorem nativeWord_orientations_eq
    {s0 t0 : ResolvedBareStage 4 (resolvedEvenTail 0)} {n : Nat}
    {word : Fin n → DiaryBlock}
    (R : RetainedWordRealization s0 word) (T : RetainedWordRealization t0 word)
    (i j v w : Nat) (hij : i < j) (hvw : v < w)
    (b c : Bool)
    (hR : R.target = nativeWordTarget i j b)
    (hT : T.target = nativeWordTarget v w c)
    (hFirst : ∃ a, (word a).code = some (!b))
    (hLast : ∃ a, (word a).code = some b) :
    b = c := by
  obtain ⟨a,ha⟩ := hFirst
  obtain ⟨z,hz⟩ := hLast
  have hRa := (R.coding_label a (!b)).mp ha
  have hRz := (R.coding_label z b).mp hz
  rw [hR,nativeWordTarget_first] at hRa
  rw [hR,nativeWordTarget_survivor] at hRz
  have hlt : R.occurrence a < R.occurrence z := by
    rw [hRa,hRz]
    exact resolvedFairCodingEvent_strictMono s0 hij
  have haz : a < z := R.increasing.lt_iff_lt.mp hlt
  have hTa := (T.coding_label a (!b)).mp ha
  have hTz := (T.coding_label z b).mp hz
  by_contra hne
  have hc : c = !b := by
    cases b <;> cases c <;> simp_all
  have hb : b = !c := by rw [hc]; cases b <;> rfl
  have h1 : T.target (!b) = w := by rw [← hc,hT,nativeWordTarget_survivor]
  have h2 : T.target b = v := by rw [hb,hT,nativeWordTarget_first]
  rw [h1] at hTa
  rw [h2] at hTz
  have hBad := T.increasing haz
  rw [hTa,hTz] at hBad
  exact (not_lt_of_ge ((resolvedFairCodingEvent_strictMono t0).monotone hvw.le)) hBad

/-- A history determines the complete compressed codes of its
chronologically earlier and later selected originals. -/
theorem nativeNonedge_equalHistory_codes
    (s0 t0 : ResolvedBareStage 4 (resolvedEvenTail 0)) (hs : s0.old = ∅) (ht : t0.old = ∅)
    (i j v w : Nat) (hij : i < j) (hvw : v < w)
    (hn : s0.edge (2*i) (2*j) = false) (hm : t0.edge (2*v) (2*w) = false)
    (he : nativeNonedgeHistory s0 hs i j hij hn = nativeNonedgeHistory t0 ht v w hvw hm) :
    let P := resolvedFairRetainedPositions s0 (resolvedDiaryKeep s0 {i,j}) j
    let Q := resolvedFairRetainedPositions t0 (resolvedDiaryKeep t0 {v,w}) w
    ∀ a : Fin 2,
      let P' := P.filter (fun p => p ≤ resolvedFairEventCodePosition s0 ((![i,j] : Fin 2 → Nat) a))
      let Q' := Q.filter (fun p => p ≤ resolvedFairEventCodePosition t0 ((![v,w] : Fin 2 → Nat) a))
      oneGapRetainedCode (resolvedFairEventEdge s0) (oneGapFinsetSelectionExtend P') P'.card =
        oneGapRetainedCode (resolvedFairEventEdge t0) (oneGapFinsetSelectionExtend Q') Q'.card := by
  dsimp only
  let b := nativeNonedgeLeftFirst s0 hs i j hij
  let c := nativeNonedgeLeftFirst t0 ht v w hvw
  let H := nativeNonedgeHistory t0 ht v w hvw hm
  let word := historyBlocks H
  have hExists := nativeNonedge_exists_wordRealization s0 hs i j hij hn
  dsimp only at hExists
  rw [he] at hExists
  obtain ⟨R,hRPos,hR⟩ := hExists
  obtain ⟨T,hTPos,hT⟩ := nativeNonedge_exists_wordRealization t0 ht v w hvw hm
  have hRF : R.target (!b) = i := by rw [hR,nativeWordTarget_first]
  have hRL : R.target b = j := by rw [hR,nativeWordTarget_survivor]
  obtain ⟨a,ha⟩ := R.code_label_occurs (!b) (by
    rw [hRF,hRPos]
    exact nativeNonedge_selectedCode_mem s0 i j i hij (Or.inl rfl))
  obtain ⟨z,hz⟩ := R.code_label_occurs b (by
    rw [hRL,hRPos]
    exact nativeNonedge_selectedCode_mem s0 i j j hij (Or.inr rfl))
  have hOrient : b = c := nativeWord_orientations_eq R T i j v w hij hvw b c
    hR hT ⟨a,ha⟩ ⟨z,hz⟩
  have hTF : T.target (!b) = v := by rw [hOrient,hT,nativeWordTarget_first]
  have hTL : T.target b = w := by rw [hOrient,hT,nativeWordTarget_survivor]
  intro l
  fin_cases l
  · have h := R.codingPrefix_eq hs T ht a (!b) ha
    dsimp only at h
    rw [hRF,hTF,hRPos,hTPos] at h
    exact h
  · have h := R.codingPrefix_eq hs T ht z b hz
    dsimp only at h
    rw [hRL,hTL,hRPos,hTPos] at h
    exact h

end Kk
