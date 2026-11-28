import Kk.NonedgeWordRealization
import Mathlib.Tactic

/-!
# Actual realization of the nonedge history word

Match each nonempty emitted descriptor to the complete actual
block, then apply the exhaustive chronological indexing theorem.
The oriented target labels are determined by the first separating
marker; the selected chronological order is kept separately.
-/

namespace Kk
open NonedgeHistory NonedgeProfileBridge

def nativeWordTarget (i j : Nat) (b : Bool) (right : Bool) : Nat :=
  if right = b then j else i

theorem nativeWordTarget_left (i j : Nat) (b : Bool) :
    nativeWordTarget i j b false = (if b then i else j) := by
  cases b <;> rfl

theorem nativeWordTarget_right (i j : Nat) (b : Bool) :
    nativeWordTarget i j b true = (if b then j else i) := by
  cases b <;> rfl

/-- The earlier and later code labels are determined by the survivor
bit. This is also valid for the complete ordinary columns. -/
theorem nativeWordTarget_code_descriptor
    (s0 : ResolvedBareStage 4 (resolvedEvenTail 0))
    (i j : Nat) (hij : i < j) (hn : s0.edge (2*i) (2*j) = false)
    (b : Bool) (later : Bool) :
    let v := if later then j else i
    let label := if later then b else !b
    NativeDescriptorMatches s0 (nativeWordTarget i j b)
      (resolvedFairCodingEvent s0 v) ⟨1,some label,(false,false)⟩ := by
  dsimp only
  let v := if later then j else i
  let label := if later then b else !b
  have hv : v = i ∨ v = j := by cases later <;> simp [v]
  have hG := nativeNonedge_code_geometry s0 i j v hn hv
  refine ⟨hG.2.1,?_,?_,?_⟩
  · exact ⟨fun _ => ⟨label,rfl⟩,fun _ => hG.1⟩
  · intro r
    change some label = some r ↔ resolvedFairCodingEvent s0 v =
      resolvedFairCodingEvent s0 (nativeWordTarget i j b r)
    rw [(resolvedFairCodingEvent_strictMono s0).injective.eq_iff]
    have hne : i ≠ j := ne_of_lt hij
    cases later <;> cases b <;> cases r <;> simp [v,label,nativeWordTarget,hne,Ne.symm hne]
  · intro x hx hy r
    have h := hG.2.2 x hx hy
    cases b <;> cases r <;> first
      | exact congrArg Prod.fst h
      | exact congrArg Prod.snd h

theorem nativeNonedge_localDescriptor_match
    (s0 : ResolvedBareStage 4 (resolvedEvenTail 0)) (hEmpty : s0.old = ∅)
    (i j : Nat) (hij : i < j) (hn : s0.edge (2*i) (2*j) = false)
    (k : Nat) (hk : k ≤ resolvedFairCodingEvent s0 j) (D : DiaryBlock)
    (hD : nativeNonedgeDecodedOccurrence s0 hEmpty i j hij k = some D) :
    NativeDescriptorMatches s0
      (nativeWordTarget i j (nativeNonedgeLeftFirst s0 hEmpty i j hij)) k D := by
  classical
  let p := nativeNonedgeSplitPosition s0 hEmpty i j hij
  let s := resolvedFairVertexEventIndex s0 p
  let c := resolvedFairCodingEvent s0 i
  let d := resolvedFairCodingEvent s0 j
  let b := nativeNonedgeLeftFirst s0 hEmpty i j hij
  let u := nativeNonedgeUnary s0 i j
  let f := nativeNonedgePair s0 i j b
  let target := nativeWordTarget i j b
  change NativeDescriptorMatches s0 target k D
  change (phaseEvent u f s c d b k).map (decodeBlock b (phaseState u f s c d k)) =
    some D at hD
  have hsc : s < c := resolvedFairEvent_index_lt_code s0 p i
    (nativeNonedgeSplitPosition_spec s0 hEmpty i j hij).1
  have hcd : c < d := resolvedFairCodingEvent_strictMono s0 hij
  have hsd := hsc.trans hcd
  have hk' : k ≤ d := hk
  have hLeft : target false = (if b then i else j) := nativeWordTarget_left i j b
  have hRight : target true = (if b then j else i) := nativeWordTarget_right i j b
  have hB : ∀ r : Bool, target r = i ∨ target r = j := by
    intro r
    unfold target nativeWordTarget
    split
    · exact Or.inr rfl
    · exact Or.inl rfl
  have hUbefore (l : Nat) (hl : l ≤ c) : u l = nativeUnaryRank s0 i l := if_pos hl
  have hUafter (l : Nat) (hl : c < l) : u l = nativeUnaryRank s0 j l := if_neg (not_le_of_gt hl)
  by_cases hs : k = s
  · subst k
    have hState : phaseState u f s c d s = .beforeSplit (u s) := if_pos le_rfl
    have hEvent : phaseEvent u f s c d b s = some .split := by simp [phaseEvent]
    rw [hState,hEvent] at hD
    have he : D = ⟨1,none,(false,true)⟩ := (Option.some.inj hD).symm
    subst D
    have hG := nativeNonedge_firstSplit_geometry s0 hEmpty i j hij
    apply NativeDescriptorMatches.auxiliary s0 target s 1 (false,true) hG.1 hG.2.1
    intro x hx hy
    rw [hLeft,hRight]
    exact hG.2.2 x hx hy
  by_cases hc : k = c
  · subst k
    have hState : phaseState u f s c d c = .pair (f c) := by
      simp [phaseState,not_le_of_gt hsc]
    have hEvent : phaseEvent u f s c d b c = some (if b then .codeLeft else .codeRight) := by
      simp [phaseEvent,ne_of_gt hsc]
    rw [hState,hEvent] at hD
    have he : D = ⟨1,some (!b),(false,false)⟩ := by
      cases hb : b
      · have h : some (⟨1,some true,(false,false)⟩ : DiaryBlock) = some D := by
          simpa [hb, decodeBlock] using hD
        exact (Option.some.inj h).symm
      · have h : some (⟨1,some false,(false,false)⟩ : DiaryBlock) = some D := by
          simpa [hb, decodeBlock] using hD
        exact (Option.some.inj h).symm
    rw [he]
    exact nativeWordTarget_code_descriptor s0 i j hij hn b false
  by_cases hd : k = d
  · subst k
    have hState : phaseState u f s c d d = .afterCode (u d) := by
      simp [phaseState,not_le_of_gt hsd,not_le_of_gt hcd]
    have hEvent : phaseEvent u f s c d b d = some .codeLast := by
      simp [phaseEvent,ne_of_gt hsd,ne_of_gt hcd]
    rw [hState,hEvent] at hD
    have he : D = ⟨1,some b,(false,false)⟩ := (Option.some.inj hD).symm
    rw [he]
    exact nativeWordTarget_code_descriptor s0 i j hij hn b true
  by_cases hks : k < s
  · have hkc := hks.trans hsc
    have hState : phaseState u f s c d k = .beforeSplit (u k) := if_pos hks.le
    have hEvent : phaseEvent u f s c d b k =
        if u k = u (k+1) then none else some (.lowerOne (u (k+1))) := by
      simp [phaseEvent,hs,hc,hd,hks]
    rw [hState,hEvent] at hD
    by_cases he : u k = u (k+1)
    · simp [he] at hD
    · have hD' : D = ⟨3-capacity (u (k+1)),none,(true,true)⟩ := by
        rw [if_neg he] at hD
        exact (Option.some.inj hD).symm
      rw [hD']
      have hRank : nativeUnaryRank s0 i (k+1) ≠ nativeUnaryRank s0 i k := by
        intro h
        exact he ((hUbefore k hkc.le).trans (h.symm.trans
          (hUbefore (k+1) (Nat.succ_le_of_lt hkc)).symm))
      have hG := nativeUnaryRank_strict_geometry s0 hEmpty i k hkc hRank
      rw [hUbefore (k+1) (Nat.succ_le_of_lt hkc)]
      apply NativeDescriptorMatches.auxiliary s0 target k _ (true,true) hG.1 hG.2.1
      intro x hx hy
      have hI := hG.2.2 x hx hy
      have hJ : resolvedFairEventEdge s0 x (resolvedFairEventCodePosition s0 j) = true := by
        have hCols := nativeNonedge_columns_before_split s0 hEmpty i j hij k hks
        have hMem := resolvedFairEvent_position_in_block s0 k x hx hy
        have hPost : resolvedFairEventVertex s0 x ∈ (resolvedFairEvent s0 k).postOld :=
          Finset.mem_union.mpr (Or.inr (List.mem_toFinset.mpr hMem))
        have hINative := hI
        rw [resolvedFairEvent_column_interval s0 k x i hx hy hkc.le] at hINative
        rw [resolvedFairEvent_column_interval s0 k x j hx hy (hkc.trans hcd).le]
        exact (hCols _ hPost).symm.trans hINative
      have hAll (r : Bool) :
          resolvedFairEventEdge s0 x (resolvedFairEventCodePosition s0 (target r)) = true := by
        rcases hB r with h | h
        · rw [h]; exact hI
        · rw [h]; exact hJ
      exact Prod.ext (hAll false) (hAll true)
  by_cases hkc : k < c
  · have hsk : s < k := by omega
    have hkd := hkc.trans hcd
    have hState : phaseState u f s c d k = .pair (f k) := by
      simp [phaseState,not_le_of_gt hsk,hkc.le]
    have hEvent : phaseEvent u f s c d b k =
        if f k = f (k+1) then none else some (.lowerPair (f (k+1))) := by
      simp [phaseEvent,hs,hc,hd,hks,show ¬ c < k by omega,hsk,hkc]
    rw [hState,hEvent] at hD
    by_cases he : f k = f (k+1)
    · simp [he] at hD
    · rw [if_neg he] at hD
      have hD' : D = ⟨pairCoverBlockSize (f (k+1)) (f k),none,
        (essentialPairSupport (f (k+1)) (f k)).positive⟩ := (Option.some.inj hD).symm
      rw [hD']
      let v := target false
      let w := target true
      have hv : k < resolvedFairCodingEvent s0 v := by
        rcases hB false with h | h
        · simpa only [v,h] using hkc
        · simpa only [v,h] using hkd
      have hw : k < resolvedFairCodingEvent s0 w := by
        rcases hB true with h | h
        · simpa only [w,h] using hkc
        · simpa only [w,h] using hkd
      have hF (l : Nat) : f l = nativePairProfile s0 v w l := by
        change nativeNonedgePair s0 i j b l = nativePairProfile s0 (target false) (target true) l
        rw [hLeft,hRight]
        cases hb : b <;> simp [nativeNonedgePair,hb]
      have hStart : p = resolvedFairEventBoundary s0 s :=
        (nativeNonedgeSplitPosition_spec s0 hEmpty i j hij).2.2.2.2.1
      have hP : p < resolvedFairEventBoundary s0 k := by
        rw [hStart]
        exact oneGapBatchBoundary_strictMono _ (resolvedFairEventBlock_positive s0) hsk
      obtain ⟨z,hz,hNe⟩ := nativeNonedge_distinct_after_split s0 hEmpty i j p k
        hP hkc.le hkd.le (nativeNonedgeSplitPosition_spec s0 hEmpty i j hij).2.2.1
      have hDistinct : ∃ z ∈ (resolvedFairEvent s0 k).preOld,
          (resolvedFairEvent s0 k).edge z (2*v) ≠ (resolvedFairEvent s0 k).edge z (2*w) := by
        refine ⟨z,hz,?_⟩
        change (resolvedFairEvent s0 k).edge z (2*target false) ≠
          (resolvedFairEvent s0 k).edge z (2*target true)
        rw [hLeft,hRight]
        cases hb : b
        · exact hNe.symm
        · exact hNe
      have hStrict : nativePairProfile s0 v w (k+1) ≠ nativePairProfile s0 v w k := by
        intro h
        exact he ((hF k).trans (h.symm.trans (hF (k+1)).symm))
      have hG := nativePairProfile_strict_geometry s0 hEmpty v w k hv hw hDistinct hStrict
      rw [hF k,hF (k+1)]
      exact NativeDescriptorMatches.auxiliary s0 target k _ _ hG.1 hG.2.1 hG.2.2
  · have hck : c < k := by omega
    have hkd : k < d := by omega
    have hState : phaseState u f s c d k = .afterCode (u k) := by
      simp [phaseState,not_le_of_gt (hsc.trans hck),not_le_of_gt hck,hkd.le]
    have hEvent : phaseEvent u f s c d b k =
        if u k = u (k+1) then none else some (.lowerOne (u (k+1))) := by
      simp [phaseEvent,hs,hc,hd,hks,hck,hkd]
    rw [hState,hEvent] at hD
    by_cases he : u k = u (k+1)
    · simp [he] at hD
    · rw [if_neg he] at hD
      have hD' : D = ⟨3-capacity (u (k+1)),none,(!b,b)⟩ := (Option.some.inj hD).symm
      rw [hD',hUafter (k+1) (by omega)]
      have hRank : nativeUnaryRank s0 j (k+1) ≠ nativeUnaryRank s0 j k := by
        intro h
        exact he ((hUafter k hck).trans (h.symm.trans
          (hUafter (k+1) (by omega)).symm))
      have hG := nativeUnaryRank_strict_geometry s0 hEmpty j k hkd hRank
      apply NativeDescriptorMatches.auxiliary s0 target k _ (!b,b) hG.1 hG.2.1
      intro x hx hy
      have hJ := hG.2.2 x hx hy
      have hI := resolvedFairEvent_auxiliary_pastCode_zero s0 hEmpty i k x hck hG.1 hx hy
      rw [hLeft,hRight]
      cases hb : b
      · exact Prod.ext hJ hI
      · exact Prod.ext hI hJ

/-- Actual realizability of the word decoded from every native
selected nonedge. There is no local geometry hypothesis left. -/
theorem nativeNonedge_exists_wordRealization
    (s0 : ResolvedBareStage 4 (resolvedEvenTail 0)) (hEmpty : s0.old = ∅)
    (i j : Nat) (hij : i < j) (hn : s0.edge (2*i) (2*j) = false) :
    let word := historyBlocks (nativeNonedgeHistory s0 hEmpty i j hij hn)
    ∃ R : RetainedWordRealization s0 (fun a : Fin word.length => word.get a),
      R.positions = resolvedFairRetainedPositions s0 (resolvedDiaryKeep s0 {i,j}) j ∧
      R.target = nativeWordTarget i j (nativeNonedgeLeftFirst s0 hEmpty i j hij) :=
  nativeNonedge_exists_wordRealization_of_local s0 hEmpty i j hij hn _
    (fun k hk D hD => nativeNonedge_localDescriptor_match s0 hEmpty i j hij hn k hk D hD)

end Kk
