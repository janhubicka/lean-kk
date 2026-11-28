import Kk.NonedgeActualHistory
import Kk.ResolvedNativeRetention
import Mathlib.Tactic

/-!
# Exact visibility of native nonedge events

Before the first split two selected columns are identical, so the
whole two-target age is the pullback of one unary age. After the split
distinctness makes the no-split test automatic. After the earlier
code there is just one target. The parser's visible labels agree with
the selected-only retention flags, including the first marker and
both selected codes.
-/

namespace Kk
open NonedgeHistory NonedgeProfileBridge

theorem resolvedTargetAge_duplicate_pair
    (E : Nat → Nat → Bool) (P : Finset Nat) (v w : Nat)
    (h : ∀ q ∈ P, E q v = E q w) :
    resolvedTargetAge E 4 P (![v,w] : Fin 2 → Nat) =
      fun _ => resolvedTargetAge E 4 P (fun _ : Fin 1 => v) unaryDiarySupport := by
  let f : Fin 1 → Nat := fun _ => v
  let pi : Fin 2 → Fin 1 := fun _ => 0
  have hDup : resolvedTargetAge E 4 P (![v,w] : Fin 2 → Nat) =
      resolvedTargetAge E 4 P (fun i => f (pi i)) := by
    unfold resolvedTargetAge
    apply resolvedOldCanonical_congr_columns
    intro q hq i
    fin_cases i
    · rfl
    · exact (h q hq).symm
  rw [hDup,resolvedTargetAge_reindex E P f pi (by decide)]
  funext U
  rw [unaryDiarySupport_unique (integerGraphSupportImage pi U)]

theorem nativeUnaryRank_eq_iff
    (s0 : ResolvedBareStage 4 (resolvedEvenTail 0)) (hEmpty : s0.old = ∅)
    (v k : Nat) (hk : k < resolvedFairCodingEvent s0 v) :
    nativeUnaryRank s0 v (k+1) = nativeUnaryRank s0 v k ↔
      nativePostAge s0 k (fun _ : Fin 1 => v) =
        nativePreAge s0 k (fun _ : Fin 1 => v) := by
  let f : Fin 1 → Nat := fun _ => v
  let F := nativePreAge s0 k f
  let G := nativePreAge s0 (k+1) f
  have hF : IsIntegerGraphAge 1 4 F := nativePreAge_is_age s0 k f (fun _ => hk.le)
  have hG : IsIntegerGraphAge 1 4 G := nativePreAge_is_age s0 (k+1) f (fun _ => hk)
  have hNext : G = nativePostAge s0 k f :=
    nativePreAge_succ_eq_postAge s0 hEmpty k f (fun _ => hk)
  change diaryReadRank (G unaryDiarySupport) = diaryReadRank (F unaryDiarySupport) ↔
    nativePostAge s0 k f = F
  rw [← hNext]
  constructor
  · intro he
    apply (unaryDiaryAge_eq_iff G F).mpr
    have h := congrArg capacity he
    rwa [capacity_diaryReadRank _ (hG.1 _),capacity_diaryReadRank _ (hF.1 _)] at h
  · intro he
    rw [he]

theorem nativePairProfile_eq_iff
    (s0 : ResolvedBareStage 4 (resolvedEvenTail 0)) (hEmpty : s0.old = ∅)
    (v w k : Nat) (hv : k < resolvedFairCodingEvent s0 v)
    (hw : k < resolvedFairCodingEvent s0 w) :
    nativePairProfile s0 v w (k+1) = nativePairProfile s0 v w k ↔
      nativePostAge s0 k (![v,w] : Fin 2 → Nat) =
        nativePreAge s0 k (![v,w] : Fin 2 → Nat) := by
  let f : Fin 2 → Nat := ![v,w]
  have ht (i : Fin 2) : k < resolvedFairCodingEvent s0 (f i) := by
    fin_cases i
    · exact hv
    · exact hw
  have hNext := nativePreAge_succ_eq_postAge s0 hEmpty k f ht
  rw [← hNext]
  have hF := (nativePairProfile_spec s0 v w k hv.le hw.le).1
  have hG := (nativePairProfile_spec s0 v w (k+1) hv hw).1
  constructor
  · intro he
    exact hG.symm.trans ((congrArg toAge he).trans hF)
  · intro he
    exact toAge_injective (hG.trans (he.trans hF.symm))

/-- An unselected code is omitted, and an auxiliary event is kept
exactly when the native whole-event neutrality test fails. -/
theorem resolvedDiaryKeep_aux_iff
    (s0 : ResolvedBareStage 4 (resolvedEvenTail 0))
    (S : Finset Nat) (k : Nat)
    (hAux : (resolvedFairEvent s0 k).kind ≠ .code) :
    resolvedDiaryKeep s0 S k = true ↔ ¬ resolvedDiaryAuxNeutral s0 S k := by
  classical
  unfold resolvedDiaryKeep
  rw [resolvedFairSelectedKeep_auxiliary s0 S _ k hAux]
  unfold resolvedDiaryAuxKeep
  simp

theorem resolvedDiaryFuture_pair_before
    (s0 : ResolvedBareStage 4 (resolvedEvenTail 0)) (i j k : Nat)
    (hi : k < resolvedFairCodingEvent s0 i)
    (hj : k < resolvedFairCodingEvent s0 j) :
    ∀ x, x ∈ resolvedDiaryFuture s0 {i,j} k ↔
      ∃ z : Fin 2, (![i,j] : Fin 2 → Nat) z = x := by
  intro x
  constructor
  · intro hx
    have h := (Finset.mem_filter.mp hx).1
    rcases Finset.mem_insert.mp h with h | h
    · exact ⟨0,h.symm⟩
    · exact ⟨1,(Finset.mem_singleton.mp h).symm⟩
  · rintro ⟨z,rfl⟩
    fin_cases z
    · exact Finset.mem_filter.mpr ⟨by simp,hi⟩
    · exact Finset.mem_filter.mpr ⟨by simp,hj⟩

theorem resolvedDiaryFuture_pair_after
    (s0 : ResolvedBareStage 4 (resolvedEvenTail 0)) (i j k : Nat)
    (hi : resolvedFairCodingEvent s0 i ≤ k)
    (hj : k < resolvedFairCodingEvent s0 j) :
    ∀ x, x ∈ resolvedDiaryFuture s0 {i,j} k ↔
      ∃ z : Fin 1, (fun _ : Fin 1 => j) z = x := by
  intro x
  constructor
  · intro hx
    obtain ⟨hS,hk⟩ := Finset.mem_filter.mp hx
    rcases Finset.mem_insert.mp hS with rfl | h
    · exact False.elim ((not_lt_of_ge hi) hk)
    · exact ⟨0,(Finset.mem_singleton.mp h).symm⟩
  · rintro ⟨z,rfl⟩
    exact Finset.mem_filter.mpr ⟨by simp,hj⟩

/-- Prior to the first split every native column, including the entire
new block, is the same on both selected originals. -/
theorem nativeNonedge_columns_before_split
    (s0 : ResolvedBareStage 4 (resolvedEvenTail 0)) (hEmpty : s0.old = ∅)
    (i j : Nat) (hij : i < j) (k : Nat)
    (hk : k < resolvedFairVertexEventIndex s0
      (nativeNonedgeSplitPosition s0 hEmpty i j hij)) :
    ∀ q ∈ (resolvedFairEvent s0 k).postOld,
      (resolvedFairEvent s0 k).edge q (2*i) =
        (resolvedFairEvent s0 k).edge q (2*j) := by
  let p := nativeNonedgeSplitPosition s0 hEmpty i j hij
  let s := resolvedFairVertexEventIndex s0 p
  obtain ⟨hp,hOld,_hNe,_hMarker,hStart,_hEnd⟩ :=
    nativeNonedgeSplitPosition_spec s0 hEmpty i j hij
  have hsc : s < resolvedFairCodingEvent s0 i :=
    resolvedFairEvent_index_lt_code s0 p i hp
  have hi := hk.trans hsc
  have hj := hi.trans (resolvedFairCodingEvent_strictMono s0 hij)
  have hBound : resolvedFairEventBoundary s0 (k+1) ≤ p := by
    rw [show p = resolvedFairEventBoundary s0 s from hStart]
    exact (oneGapBatchBoundary_strictMono _ (resolvedFairEventBlock_positive s0)).monotone
      (Nat.succ_le_of_lt hk)
  intro q hq
  have hq' := hq
  rw [← resolvedFairEventBoundary_post_image s0 hEmpty k] at hq'
  obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp hq'
  have hl' := (Finset.mem_range.mp hl).trans_le hBound
  exact (resolvedFairEvent_column_at s0 k l i hq hi.le).symm.trans
    ((hOld l hl').trans (resolvedFairEvent_column_at s0 k l j hq hj.le))

theorem nativeNonedge_before_split_neutral_iff
    (s0 : ResolvedBareStage 4 (resolvedEvenTail 0)) (hEmpty : s0.old = ∅)
    (i j : Nat) (hij : i < j) (k : Nat)
    (hk : k < resolvedFairVertexEventIndex s0
      (nativeNonedgeSplitPosition s0 hEmpty i j hij)) :
    resolvedDiaryAuxNeutral s0 {i,j} k ↔
      nativeUnaryRank s0 i (k+1) = nativeUnaryRank s0 i k := by
  let p := nativeNonedgeSplitPosition s0 hEmpty i j hij
  let s := resolvedFairVertexEventIndex s0 p
  let e := resolvedFairEvent s0 k
  have hp := (nativeNonedgeSplitPosition_spec s0 hEmpty i j hij).1
  have hi := hk.trans (resolvedFairEvent_index_lt_code s0 p i hp)
  have hj := hi.trans (resolvedFairCodingEvent_strictMono s0 hij)
  have hCols := nativeNonedge_columns_before_split s0 hEmpty i j hij k hk
  have hPre : ∀ q ∈ e.preOld, e.edge q (2*i) = e.edge q (2*j) :=
    fun q hq => hCols q (Finset.mem_union.mpr (Or.inl hq))
  have hA := resolvedDiaryAuxNeutral_native_iff s0 hEmpty {i,j} k
    (![i,j] : Fin 2 → Nat) (resolvedDiaryFuture_pair_before s0 i j k hi hj)
  dsimp only at hA
  have hTarget : (fun z : Fin 2 => 2*(![i,j] : Fin 2 → Nat) z) =
      (![2*i,2*j] : Fin 2 → Nat) := by
    funext z
    fin_cases z <;> rfl
  rw [hTarget] at hA
  have hPostEq := resolvedTargetAge_duplicate_pair e.edge e.postOld (2*i) (2*j) hCols
  have hPreEq := resolvedTargetAge_duplicate_pair e.edge e.preOld (2*i) (2*j) hPre
  have hUnary := nativeUnaryRank_eq_iff s0 hEmpty i k hi
  rw [hA]
  constructor
  · intro h
    apply hUnary.mpr
    apply (unaryDiaryAge_eq_iff _ _).mpr
    have he := h.1
    rw [hPostEq,hPreEq] at he
    exact congrFun he leftSupport
  · intro he
    have hu := hUnary.mp he
    change resolvedTargetAge e.edge 4 e.postOld (fun _ : Fin 1 => 2*i) =
      resolvedTargetAge e.edge 4 e.preOld (fun _ : Fin 1 => 2*i) at hu
    constructor
    · rw [hPostEq,hPreEq,hu]
    · intro a b _ q hq
      have hBits (z : Fin 2) : e.edge q (2*(![i,j] : Fin 2 → Nat) z) = e.edge q (2*i) := by
        fin_cases z
        · rfl
        · exact (hCols q (Finset.mem_union.mpr (Or.inr (List.mem_toFinset.mpr hq)))).symm
      exact (hBits a).trans (hBits b).symm

/-- Once the split is in the old pool, equality of complete ages is
the only neutrality test; the two distinct labels cannot split again. -/
theorem nativeNonedge_pair_neutral_iff
    (s0 : ResolvedBareStage 4 (resolvedEvenTail 0)) (hEmpty : s0.old = ∅)
    (i j : Nat) (hij : i < j) (k : Nat)
    (hs : resolvedFairVertexEventIndex s0
      (nativeNonedgeSplitPosition s0 hEmpty i j hij) < k)
    (hk : k < resolvedFairCodingEvent s0 i) :
    resolvedDiaryAuxNeutral s0 {i,j} k ↔
      nativePairProfile s0 i j (k+1) = nativePairProfile s0 i j k := by
  let p := nativeNonedgeSplitPosition s0 hEmpty i j hij
  let e := resolvedFairEvent s0 k
  obtain ⟨_,_,hNe,_,hStart,_⟩ := nativeNonedgeSplitPosition_spec s0 hEmpty i j hij
  have hj := hk.trans (resolvedFairCodingEvent_strictMono s0 hij)
  have hP : p < resolvedFairEventBoundary s0 k := by
    rw [show p = resolvedFairEventBoundary s0 (resolvedFairVertexEventIndex s0 p) from hStart]
    exact oneGapBatchBoundary_strictMono _ (resolvedFairEventBlock_positive s0) hs
  obtain ⟨q,hq,hBad⟩ :=
    nativeNonedge_distinct_after_split s0 hEmpty i j p k hP hk.le hj.le hNe
  have hA := resolvedDiaryAuxNeutral_native_iff s0 hEmpty {i,j} k
    (![i,j] : Fin 2 → Nat) (resolvedDiaryFuture_pair_before s0 i j k hk hj)
  dsimp only at hA
  have hPair := nativePairProfile_eq_iff s0 hEmpty i j k hk hj
  rw [hA]
  constructor
  · intro h
    exact hPair.mpr h.1
  · intro he
    refine ⟨hPair.mp he,?_⟩
    intro a b hOld x hx
    fin_cases a <;> fin_cases b
    · rfl
    · exact False.elim (hBad (hOld q hq))
    · exact False.elim (hBad (hOld q hq).symm)
    · rfl

theorem nativeNonedge_after_code_neutral_iff
    (s0 : ResolvedBareStage 4 (resolvedEvenTail 0)) (hEmpty : s0.old = ∅)
    (i j k : Nat) (hi : resolvedFairCodingEvent s0 i ≤ k)
    (hj : k < resolvedFairCodingEvent s0 j) :
    resolvedDiaryAuxNeutral s0 {i,j} k ↔
      nativeUnaryRank s0 j (k+1) = nativeUnaryRank s0 j k := by
  have h := resolvedDiaryAuxNeutral_native_iff s0 hEmpty {i,j} k
    (fun _ : Fin 1 => j) (resolvedDiaryFuture_pair_after s0 i j k hi hj)
  dsimp only at h
  rw [h]
  have hu := nativeUnaryRank_eq_iff s0 hEmpty j k hj
  exact ⟨fun h => hu.mpr h.1,fun he => ⟨hu.mp he,by intros; rfl⟩⟩

/-- The unique first separating marker is genuinely visible, whether
or not the old permitted age drops at its singleton marker. -/
theorem nativeNonedge_split_not_neutral
    (s0 : ResolvedBareStage 4 (resolvedEvenTail 0)) (hEmpty : s0.old = ∅)
    (i j : Nat) (hij : i < j) :
    ¬ resolvedDiaryAuxNeutral s0 {i,j}
      (resolvedFairVertexEventIndex s0 (nativeNonedgeSplitPosition s0 hEmpty i j hij)) := by
  let p := nativeNonedgeSplitPosition s0 hEmpty i j hij
  let s := resolvedFairVertexEventIndex s0 p
  obtain ⟨hp,hOld,hNe,_,hStart,hEnd⟩ :=
    nativeNonedgeSplitPosition_spec s0 hEmpty i j hij
  have hi := resolvedFairEvent_index_lt_code s0 p i hp
  have hj := hi.trans (resolvedFairCodingEvent_strictMono s0 hij)
  have hI : i ∈ resolvedDiaryFuture s0 {i,j} s := Finset.mem_filter.mpr ⟨by simp,hi⟩
  have hJ : j ∈ resolvedDiaryFuture s0 {i,j} s := Finset.mem_filter.mpr ⟨by simp,hj⟩
  intro h
  apply hNe
  exact h.2 i hI j hJ (fun q hq => hOld q (by rwa [hStart]))
    p (by rw [← hStart]) (by rw [hEnd]; omega)

/-- Exactly the labels emitted by the phase parser are kept in the
selected-only envelope. This is a statement about the actual flags,
not an additional assumption about the retained graph. -/
theorem nativeNonedge_phaseEvent_visible_iff
    (s0 : ResolvedBareStage 4 (resolvedEvenTail 0)) (hEmpty : s0.old = ∅)
    (i j : Nat) (hij : i < j) (k : Nat)
    (hk : k ≤ resolvedFairCodingEvent s0 j) :
    let s := resolvedFairVertexEventIndex s0 (nativeNonedgeSplitPosition s0 hEmpty i j hij)
    let c := resolvedFairCodingEvent s0 i
    let d := resolvedFairCodingEvent s0 j
    let b := nativeNonedgeLeftFirst s0 hEmpty i j hij
    phaseEvent (nativeNonedgeUnary s0 i j) (nativeNonedgePair s0 i j b) s c d b k ≠ none ↔
      resolvedDiaryKeep s0 {i,j} k = true := by
  classical
  dsimp only
  let p := nativeNonedgeSplitPosition s0 hEmpty i j hij
  let s := resolvedFairVertexEventIndex s0 p
  let c := resolvedFairCodingEvent s0 i
  let d := resolvedFairCodingEvent s0 j
  let b := nativeNonedgeLeftFirst s0 hEmpty i j hij
  let u := nativeNonedgeUnary s0 i j
  let f := nativeNonedgePair s0 i j b
  have hsc : s < c := resolvedFairEvent_index_lt_code s0 p i
    (nativeNonedgeSplitPosition_spec s0 hEmpty i j hij).1
  have hcd : c < d := resolvedFairCodingEvent_strictMono s0 hij
  have hsd : s < d := hsc.trans hcd
  change phaseEvent u f s c d b k ≠ none ↔ resolvedDiaryKeep s0 {i,j} k = true
  by_cases hs : k = s
  · subst k
    have hMarker := (nativeNonedgeSplitPosition_spec s0 hEmpty i j hij).2.2.2.1
    have hAux : (resolvedFairEvent s0 s).kind ≠ .code := by rw [hMarker]; decide
    rw [resolvedDiaryKeep_aux_iff s0 {i,j} s hAux]
    simpa [phaseEvent] using nativeNonedge_split_not_neutral s0 hEmpty i j hij
  by_cases hc : k = c
  · subst k
    have hKeep : resolvedDiaryKeep s0 {i,j} c = true := by
      unfold resolvedDiaryKeep
      rw [resolvedFairSelectedKeep_code]
      simp
    simp [phaseEvent,show c ≠ s by omega,hKeep]
  by_cases hd : k = d
  · subst k
    have hKeep : resolvedDiaryKeep s0 {i,j} d = true := by
      unfold resolvedDiaryKeep
      rw [resolvedFairSelectedKeep_code]
      simp
    simp [phaseEvent,show d ≠ s by omega,show d ≠ c by omega,hKeep]
  have hOmitCode (hCode : (resolvedFairEvent s0 k).kind = .code) :
      resolvedDiaryKeep s0 {i,j} k ≠ true := by
    have hK := resolvedFairEvent_code_eq_roundCode s0 hEmpty k hCode
    intro hKeep
    unfold resolvedDiaryKeep at hKeep
    rw [hK,resolvedFairSelectedKeep_code] at hKeep
    have hm : (resolvedFairEventLocation s0 k).1 ∈ ({i,j} : Finset Nat) :=
      of_decide_eq_true hKeep
    rcases Finset.mem_insert.mp hm with he | he
    · exact hc (hK.trans (congrArg (resolvedFairCodingEvent s0) he))
    · exact hd (hK.trans (congrArg (resolvedFairCodingEvent s0) (Finset.mem_singleton.mp he)))
  have hUnaryCase (v : Nat) (hv : k < resolvedFairCodingEvent s0 v)
      (hLabel : phaseEvent u f s c d b k =
        if nativeUnaryRank s0 v k = nativeUnaryRank s0 v (k+1) then none
        else some (.lowerOne (nativeUnaryRank s0 v (k+1))))
      (hNeutral : resolvedDiaryAuxNeutral s0 {i,j} k ↔
        nativeUnaryRank s0 v (k+1) = nativeUnaryRank s0 v k) :
      phaseEvent u f s c d b k ≠ none ↔ resolvedDiaryKeep s0 {i,j} k = true := by
    rw [hLabel]
    by_cases hCode : (resolvedFairEvent s0 k).kind = .code
    · have he := nativeCode_neutral s0 hEmpty k hCode (fun _ : Fin 1 => v) (fun _ => hv)
      have hRank : nativeUnaryRank s0 v (k+1) = nativeUnaryRank s0 v k :=
        congrArg (fun F : IntegerGraphSupport 1 4 → Nat => diaryReadRank (F unaryDiarySupport)) he
      simp [hRank,hOmitCode hCode]
    · rw [resolvedDiaryKeep_aux_iff s0 {i,j} k hCode,hNeutral]
      by_cases he : nativeUnaryRank s0 v (k+1) = nativeUnaryRank s0 v k
      · simp [he]
      · have he' := Ne.symm he
        simp [he,he']
  by_cases hb : k < s
  · have hkc := hb.trans hsc
    have hu : u k = nativeUnaryRank s0 i k := if_pos hkc.le
    have hu' : u (k+1) = nativeUnaryRank s0 i (k+1) := if_pos (Nat.succ_le_of_lt hkc)
    apply hUnaryCase i hkc
    · simp [phaseEvent,hs,hc,hd,hb,hu,hu']
    · exact nativeNonedge_before_split_neutral_iff s0 hEmpty i j hij k hb
  by_cases hkc : k < c
  · have hsk : s < k := by omega
    have hkd := hkc.trans hcd
    have hLabel : phaseEvent u f s c d b k =
        if f k = f (k+1) then none else some (.lowerPair (f (k+1))) := by
      simp [phaseEvent,hs,hc,hd,hb,show ¬ c < k by omega,hsk,hkc]
    rw [hLabel]
    have hOrient : f (k+1) = f k ↔
        nativePairProfile s0 i j (k+1) = nativePairProfile s0 i j k := by
      unfold f nativeNonedgePair
      cases b
      · simp only [Bool.false_eq_true,if_false,nativePairProfile_swap s0 i j]
        constructor
        · intro he
          have h1 := congrArg Prod.fst he
          have h2 := congrArg (fun a : Bounds => a.2.1) he
          have h3 := congrArg (fun a : Bounds => a.2.2) he
          exact Prod.ext h2 (Prod.ext h1 h3)
        · intro he
          rw [he]
      · simp
    by_cases hCode : (resolvedFairEvent s0 k).kind = .code
    · let a : Fin 2 → Nat := ![i,j]
      have ha (z : Fin 2) : k < resolvedFairCodingEvent s0 (a z) := by
        fin_cases z
        · exact hkc
        · exact hkd
      have he := nativeCode_neutral s0 hEmpty k hCode a ha
      have hProf : nativePairProfile s0 i j (k+1) = nativePairProfile s0 i j k :=
        congrArg diaryReadBounds he
      have hEq := hOrient.mpr hProf
      simp [hEq,hOmitCode hCode]
    · rw [resolvedDiaryKeep_aux_iff s0 {i,j} k hCode,
        nativeNonedge_pair_neutral_iff s0 hEmpty i j hij k hsk hkc,← hOrient]
      by_cases he : f (k+1) = f k
      · simp [he]
      · have he' := Ne.symm he
        simp [he,he']
  · have hck : c < k := by omega
    have hkd : k < d := by omega
    have hu : u k = nativeUnaryRank s0 j k := if_neg (not_le_of_gt hck)
    have hu' : u (k+1) = nativeUnaryRank s0 j (k+1) := if_neg (by omega)
    apply hUnaryCase j hkd
    · simp [phaseEvent,hs,hc,hd,hb,hck,hkd,hu,hu']
    · exact nativeNonedge_after_code_neutral_iff s0 hEmpty i j k hck.le hkd

end Kk
