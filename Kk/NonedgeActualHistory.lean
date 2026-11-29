import Kk.NonedgeNativeParser
import Mathlib.Tactic

/-!
# An actual accepted history of every selected nonedge

The first separating marker supplies the orientation. Boundary ages
are read from the native old pools, not supplied by a putative
abstract diary. The two terminal positions and the first split give
all phase boundaries. No additional selected terminal is used.

The conclusion is membership in the independently counted History
type. Identification of its visible labels with the retained blocks,
and the exact source/colour transfer, are separate obligations.
-/

namespace Kk
open NonedgeHistory NonedgeProfileBridge

set_option maxHeartbeats 800000

theorem nativePreAge_reindex {a b : Nat}
    (s0 : ResolvedBareStage 4 (resolvedEvenTail 0)) (k : Nat)
    (f : Fin b → Nat) (pi : Fin a → Fin b) :
    nativePreAge s0 k (fun i => f (pi i)) =
      (fun U => nativePreAge s0 k f (integerGraphSupportImage pi U)) :=
  resolvedTargetAge_reindex (resolvedFairEvent s0 k).edge
    (resolvedFairEvent s0 k).preOld (fun i => 2*f i) pi (by decide)

/-- Unary capacities are the corresponding singleton coordinates of
the actual pair age, irrespective of whether the old columns agree. -/
theorem nativeUnaryRank_eq_pair_left
    (s0 : ResolvedBareStage 4 (resolvedEvenTail 0)) (v w k : Nat) :
    nativeUnaryRank s0 v k = (nativePairProfile s0 v w k).1 := by
  let f : Fin 2 → Nat := ![v,w]
  let pi : Fin 1 → Fin 2 := fun _ => 0
  have hT : integerGraphSupportImage pi unaryDiarySupport = leftSupport := by
    apply Subtype.ext
    simp [integerGraphSupportImage,unaryDiarySupport,leftSupport,pi]
  have h := congrFun (nativePreAge_reindex s0 k f pi) unaryDiarySupport
  rw [hT] at h
  exact congrArg diaryReadRank h

theorem nativeUnaryRank_eq_pair_right
    (s0 : ResolvedBareStage 4 (resolvedEvenTail 0)) (v w k : Nat) :
    nativeUnaryRank s0 w k = (nativePairProfile s0 v w k).2.1 := by
  let f : Fin 2 → Nat := ![v,w]
  let pi : Fin 1 → Fin 2 := fun _ => 1
  have hT : integerGraphSupportImage pi unaryDiarySupport = rightSupport := by
    apply Subtype.ext
    simp [integerGraphSupportImage,unaryDiarySupport,rightSupport,pi]
  have h := congrFun (nativePreAge_reindex s0 k f pi) unaryDiarySupport
  rw [hT] at h
  exact congrArg diaryReadRank h

/-- Exchanging the two terminal labels exchanges only singleton
coordinates; the complete joint capacity is unchanged. -/
theorem nativePairProfile_swap
    (s0 : ResolvedBareStage 4 (resolvedEvenTail 0)) (v w k : Nat) :
    nativePairProfile s0 w v k =
      ((nativePairProfile s0 v w k).2.1,
        (nativePairProfile s0 v w k).1,(nativePairProfile s0 v w k).2.2) := by
  let f : Fin 2 → Nat := ![v,w]
  let pi : Fin 2 → Fin 2 := ![1,0]
  have hF : (fun i => f (pi i)) = (![w,v] : Fin 2 → Nat) := by
    funext i
    fin_cases i <;> rfl
  have hT : integerGraphSupportImage pi jointSupport = jointSupport := by
    apply Subtype.ext
    simp [integerGraphSupportImage,jointSupport,pi,Finset.pair_comm]
  have h := congrFun (nativePreAge_reindex s0 k f pi) jointSupport
  rw [hF,hT] at h
  apply Prod.ext
  · exact (nativeUnaryRank_eq_pair_left s0 w v k).symm.trans
      (nativeUnaryRank_eq_pair_right s0 v w k)
  · apply Prod.ext
    · exact (nativeUnaryRank_eq_pair_right s0 w v k).symm.trans
        (nativeUnaryRank_eq_pair_left s0 v w k)
    · exact congrArg diaryReadRank h

/-- The actual first marker imposes the split profile. Both old
singleton ranks agree, so either selected name can be used in the
preceding unary phase. -/
theorem nativePairProfile_split
    (s0 : ResolvedBareStage 4 (resolvedEvenTail 0)) (hEmpty : s0.old = ∅)
    (p v w : Nat)
    (hv : resolvedFairVertexEventIndex s0 p < resolvedFairCodingEvent s0 v)
    (hw : resolvedFairVertexEventIndex s0 p < resolvedFairCodingEvent s0 w)
    (hKind : (resolvedFairEvent s0 (resolvedFairVertexEventIndex s0 p)).kind = .marker)
    (hStart : p = resolvedFairEventBoundary s0 (resolvedFairVertexEventIndex s0 p))
    (hOld : ∀ q < p,
      resolvedFairEventEdge s0 q (resolvedFairEventCodePosition s0 v) =
        resolvedFairEventEdge s0 q (resolvedFairEventCodePosition s0 w))
    (hNeg : resolvedFairEventEdge s0 p (resolvedFairEventCodePosition s0 v) = false)
    (hPos : resolvedFairEventEdge s0 p (resolvedFairEventCodePosition s0 w) = true) :
    let k := resolvedFairVertexEventIndex s0 p
    nativePairProfile s0 v w (k+1) = splitProfile (nativeUnaryRank s0 v k) ∧
      nativeUnaryRank s0 v k = nativeUnaryRank s0 w k := by
  classical
  dsimp only
  let k := resolvedFairVertexEventIndex s0 p
  let e := resolvedFairEvent s0 k
  let target : Fin 2 → Nat := ![v,w]
  let a : Fin 2 → Nat := ![2*v,2*w]
  have hA : (fun i => 2*target i) = a := by
    funext i
    fin_cases i <;> rfl
  have ht : ∀ i, k < resolvedFairCodingEvent s0 (target i) := by
    intro i
    fin_cases i
    · exact hv
    · exact hw
  have hCert := resolvedFairEvent_certificate s0 k
  have hOldNative := (resolvedFairEvent_oldColumns_iff s0 hEmpty k v w hv.le hw.le).mp
    (fun q hq => hOld q (by rwa [hStart]))
  obtain ⟨x,hBlock⟩ := hCert.marker_block_singleton hKind
  have hpMem : resolvedFairEventVertex s0 p ∈ e.block :=
    resolvedFairEventVertex_mem_block s0 p
  have hpPost : resolvedFairEventVertex s0 p ∈ e.postOld :=
    Finset.mem_union.mpr (Or.inr (List.mem_toFinset.mpr hpMem))
  have hName (q : Nat) (hq : q ∈ e.block) :
      q = resolvedFairEventVertex s0 p := by
    have hqEq : q = x := by
      change q ∈ (resolvedFairEvent s0 k).block at hq
      rw [hBlock] at hq
      exact List.mem_singleton.mp hq
    have hpEq : resolvedFairEventVertex s0 p = x := by
      change resolvedFairEventVertex s0 p ∈ (resolvedFairEvent s0 k).block at hpMem
      rw [hBlock] at hpMem
      exact List.mem_singleton.mp hpMem
    exact hqEq.trans hpEq.symm
  have hNeg' : ∀ q ∈ e.block, e.edge q (2*v) = false := by
    intro q hq
    rw [hName q hq]
    exact (resolvedFairEvent_column_at s0 k p v hpPost hv.le).symm.trans hNeg
  have hPos' : ∀ q ∈ e.block, e.edge q (2*w) = true := by
    intro q hq
    rw [hName q hq]
    exact (resolvedFairEvent_column_at s0 k p w hpPost hw.le).symm.trans hPos
  obtain ⟨r,hBefore,hAfter⟩ := hCert.nonedge_first_split hKind (2*v) (2*w)
    (resolvedFairEvent_later_original_live s0 k v hv)
    (resolvedFairEvent_later_original_live s0 k w hw) hOldNative hNeg' hPos'
  have hPre : nativePreAge s0 k target = toAge (r,r,r) := by
    unfold nativePreAge
    rw [hA]
    exact hBefore
  have hPost : nativePostAge s0 k target = toAge (splitProfile r) := by
    unfold nativePostAge
    rw [hA]
    exact hAfter
  have hPair : nativePairProfile s0 v w k = (r,r,r) := by
    change diaryReadBounds (nativePreAge s0 k target) = _
    rw [hPre,diaryReadBounds_toAge]
  have hV := nativeUnaryRank_eq_pair_left s0 v w k
  have hW := nativeUnaryRank_eq_pair_right s0 v w k
  rw [hPair] at hV hW
  have hNext : nativePairProfile s0 v w (k+1) = splitProfile r := by
    change diaryReadBounds (nativePreAge s0 (k+1) target) = _
    rw [nativePreAge_succ_eq_postAge s0 hEmpty k target ht,hPost,diaryReadBounds_toAge]
  exact ⟨hNext.trans (congrArg splitProfile hV).symm,hV.trans hW.symm⟩

/-- At the earlier selected code, its rank is one and the joint
capacity equals the surviving rank. Saturation also identifies the
next unary rank with the right singleton coordinate of this profile. -/
theorem nativePairProfile_code_first
    (s0 : ResolvedBareStage 4 (resolvedEvenTail 0)) (hEmpty : s0.old = ∅)
    (i j : Nat) (hij : i < j)
    (hNonedge : s0.edge (2*i) (2*j) = false) :
    let c := resolvedFairCodingEvent s0 i
    let p := nativePairProfile s0 i j c
    IsProfile p ∧ leftCapacity p = 1 ∧
      jointCapacity p = rightCapacity p ∧ nativeUnaryRank s0 j (c+1) = p.2.1 := by
  dsimp only
  let c := resolvedFairCodingEvent s0 i
  let p := nativePairProfile s0 i j c
  let target : Fin 2 → Nat := ![i,j]
  let a : Fin 2 → Nat := ![2*i,2*j]
  let e := resolvedFairEvent s0 c
  have hA : (fun z => 2*target z) = a := by
    funext z
    fin_cases z <;> rfl
  have hKind := (resolvedFairCodingEvent_spec s0 i).1
  have hlt : c < resolvedFairCodingEvent s0 j := resolvedFairCodingEvent_strictMono s0 hij
  have hj : 2*j ∈ resolvedEvenTail i := by
    change (2*j) % 2 = 0 ∧ 2*i ≤ 2*j
    omega
  have hi : 2*i ∈ resolvedEvenTail i := resolvedEvenTail_coding i
  have hNative : e.edge (2*i) (2*j) = false := by
    have ha : resolvedFairEdge s0 (2*i) (2*j) = e.edge (2*i) (2*j) := by
      apply resolvedFairEvent_agreement s0 c
      · right
        rw [show c = resolvedFairCodingEvent s0 i from rfl,resolvedFairCodingEvent_location]
        exact hi
      · right
        rw [show c = resolvedFairCodingEvent s0 i from rfl,resolvedFairCodingEvent_location]
        exact hj
    exact ha.symm.trans ((resolvedFairEdge_even_eq s0 i j).trans hNonedge)
  obtain ⟨q,hq,hAge,hLeft,hJoint⟩ :=
    (resolvedFairCodingEvent_certificate s0 i).nonedge_code_left_profile
      hKind (2*j) hj (by omega) hNative
  have hRead : p = q := by
    change diaryReadBounds (nativePreAge s0 c target) = q
    have hPre : nativePreAge s0 c target = toAge q := by
      unfold nativePreAge
      rw [hA]
      exact hAge
    rw [hPre,diaryReadBounds_toAge]
  have hNeutral := nativeCode_neutral s0 hEmpty c hKind (fun _ : Fin 1 => j)
    (fun _ => hlt)
  have hUnary : nativeUnaryRank s0 j (c+1) = nativeUnaryRank s0 j c :=
    congrArg (fun F : IntegerGraphSupport 1 4 → Nat => diaryReadRank (F unaryDiarySupport)) hNeutral
  change IsProfile p ∧ leftCapacity p = 1 ∧ jointCapacity p = rightCapacity p ∧
    nativeUnaryRank s0 j (c+1) = p.2.1
  refine ⟨?_,?_,?_,hUnary.trans (nativeUnaryRank_eq_pair_right s0 i j c)⟩
  · rw [hRead]
    exact hq
  · rw [hRead]
    exact hLeft
  · rw [hRead]
    exact hJoint

/-- Actual first split position; this is independent of the choice
of a retained envelope. -/
noncomputable def nativeNonedgeSplitPosition
    (s0 : ResolvedBareStage 4 (resolvedEvenTail 0)) (hEmpty : s0.old = ∅)
    (i j : Nat) (hij : i < j) : Nat :=
  Classical.choose (resolvedFairEvent_firstSplit s0 hEmpty i j hij)

theorem nativeNonedgeSplitPosition_spec
    (s0 : ResolvedBareStage 4 (resolvedEvenTail 0)) (hEmpty : s0.old = ∅)
    (i j : Nat) (hij : i < j) :
    let p := nativeNonedgeSplitPosition s0 hEmpty i j hij
    p < resolvedFairEventCodePosition s0 i ∧
      (∀ q < p,
        resolvedFairEventEdge s0 q (resolvedFairEventCodePosition s0 i) =
          resolvedFairEventEdge s0 q (resolvedFairEventCodePosition s0 j)) ∧
      resolvedFairEventEdge s0 p (resolvedFairEventCodePosition s0 i) ≠
        resolvedFairEventEdge s0 p (resolvedFairEventCodePosition s0 j) ∧
      (resolvedFairEvent s0 (resolvedFairVertexEventIndex s0 p)).kind = .marker ∧
      p = resolvedFairEventBoundary s0 (resolvedFairVertexEventIndex s0 p) ∧
      resolvedFairEventBoundary s0 (resolvedFairVertexEventIndex s0 p+1) = p+1 :=
  Classical.choose_spec (resolvedFairEvent_firstSplit s0 hEmpty i j hij)

noncomputable def nativeNonedgeLeftFirst
    (s0 : ResolvedBareStage 4 (resolvedEvenTail 0)) (hEmpty : s0.old = ∅)
    (i j : Nat) (hij : i < j) : Bool :=
  !(resolvedFairEventEdge s0 (nativeNonedgeSplitPosition s0 hEmpty i j hij)
    (resolvedFairEventCodePosition s0 i))

noncomputable def nativeNonedgeUnary
    (s0 : ResolvedBareStage 4 (resolvedEvenTail 0)) (i j k : Nat) : Rank :=
  if k ≤ resolvedFairCodingEvent s0 i then nativeUnaryRank s0 i k
  else nativeUnaryRank s0 j k

noncomputable def nativeNonedgePair
    (s0 : ResolvedBareStage 4 (resolvedEvenTail 0)) (i j : Nat)
    (leftFirst : Bool) (k : Nat) : Bounds :=
  if leftFirst then nativePairProfile s0 i j k
  else nativePairProfile s0 j i k

noncomputable def nativeNonedgeEvents
    (s0 : ResolvedBareStage 4 (resolvedEvenTail 0)) (hEmpty : s0.old = ∅)
    (i j : Nat) (hij : i < j) : List Event :=
  let p := nativeNonedgeSplitPosition s0 hEmpty i j hij
  let b := nativeNonedgeLeftFirst s0 hEmpty i j hij
  visibleEvents (phaseEvent (nativeNonedgeUnary s0 i j) (nativeNonedgePair s0 i j b)
    (resolvedFairVertexEventIndex s0 p) (resolvedFairCodingEvent s0 i)
    (resolvedFairCodingEvent s0 j) b) 0 (resolvedFairCodingEvent s0 j+1)

/-- A separator remains in every later complete old prefix. -/
theorem nativeNonedge_distinct_after_split
    (s0 : ResolvedBareStage 4 (resolvedEvenTail 0)) (hEmpty : s0.old = ∅)
    (i j p k : Nat)
    (hP : p < resolvedFairEventBoundary s0 k)
    (hi : k ≤ resolvedFairCodingEvent s0 i)
    (hj : k ≤ resolvedFairCodingEvent s0 j)
    (hNe : resolvedFairEventEdge s0 p (resolvedFairEventCodePosition s0 i) ≠
      resolvedFairEventEdge s0 p (resolvedFairEventCodePosition s0 j)) :
    ∃ q ∈ (resolvedFairEvent s0 k).preOld,
      (resolvedFairEvent s0 k).edge q (2*i) ≠ (resolvedFairEvent s0 k).edge q (2*j) := by
  have hOld := (resolvedFairEventVertex_prefix s0 hEmpty k _).mp ⟨p,hP,rfl⟩
  have hPost : resolvedFairEventVertex s0 p ∈ (resolvedFairEvent s0 k).postOld :=
    Finset.mem_union.mpr (Or.inl hOld)
  refine ⟨_,hOld,?_⟩
  intro he
  exact hNe ((resolvedFairEvent_column_at s0 k p i hPost hi).trans
    (he.trans (resolvedFairEvent_column_at s0 k p j hPost hj).symm))

/-- The actual chronological event list of a selected nonedge is
accepted by the verified machine. The proof derives all phase
conditions from the actual event certificates. -/
theorem nativeNonedgeTrace_correct
    (s0 : ResolvedBareStage 4 (resolvedEvenTail 0)) (hEmpty : s0.old = ∅)
    (i j : Nat) (hij : i < j) (hNonedge : s0.edge (2*i) (2*j) = false) :
    let s := resolvedFairVertexEventIndex s0 (nativeNonedgeSplitPosition s0 hEmpty i j hij)
    let c := resolvedFairCodingEvent s0 i
    let d := resolvedFairCodingEvent s0 j
    let b := nativeNonedgeLeftFirst s0 hEmpty i j hij
    let state := phaseState (nativeNonedgeUnary s0 i j) (nativeNonedgePair s0 i j b) s c d
    let event := phaseEvent (nativeNonedgeUnary s0 i j) (nativeNonedgePair s0 i j b) s c d b
    Accepts initialState (nativeNonedgeEvents s0 hEmpty i j hij) ∧
      state 0 = initialState ∧
      ∀ k ≤ d, StutteringStep (state k) (state (k+1)) (event k) := by
  dsimp only
  classical
  let p := nativeNonedgeSplitPosition s0 hEmpty i j hij
  let s := resolvedFairVertexEventIndex s0 p
  let c := resolvedFairCodingEvent s0 i
  let d := resolvedFairCodingEvent s0 j
  let b := nativeNonedgeLeftFirst s0 hEmpty i j hij
  let u := nativeNonedgeUnary s0 i j
  let f := nativeNonedgePair s0 i j b
  obtain ⟨hp,hOld,hNe,hMarker,hStart,_hEnd⟩ :=
    nativeNonedgeSplitPosition_spec s0 hEmpty i j hij
  have hsc : s < c := resolvedFairEvent_index_lt_code s0 p i hp
  have hcd : c < d := resolvedFairCodingEvent_strictMono s0 hij
  have hsd : s < d := hsc.trans hcd
  have hu0 : u 0 = 2 := by
    change (if 0 ≤ c then nativeUnaryRank s0 i 0 else nativeUnaryRank s0 j 0) = 2
    rw [if_pos (Nat.zero_le c)]
    exact nativeUnaryRank_initial s0 hEmpty i
  have hUnary (k : Nat) (hk : k < s ∨ (c < k ∧ k < d)) :
      u (k+1) = u k ∨ capacity (u (k+1))+1 = capacity (u k) := by
    rcases hk with hk | ⟨hc,hd⟩
    · have hk' : k < c := hk.trans hsc
      change (if k+1 ≤ c then nativeUnaryRank s0 i (k+1) else nativeUnaryRank s0 j (k+1)) =
        (if k ≤ c then nativeUnaryRank s0 i k else nativeUnaryRank s0 j k) ∨
        capacity (if k+1 ≤ c then nativeUnaryRank s0 i (k+1) else nativeUnaryRank s0 j (k+1))+1 =
        capacity (if k ≤ c then nativeUnaryRank s0 i k else nativeUnaryRank s0 j k)
      rw [if_pos (Nat.succ_le_of_lt hk'),if_pos hk'.le]
      exact nativeUnaryRank_step s0 hEmpty i k hk'
    · change (if k+1 ≤ c then nativeUnaryRank s0 i (k+1) else nativeUnaryRank s0 j (k+1)) =
        (if k ≤ c then nativeUnaryRank s0 i k else nativeUnaryRank s0 j k) ∨
        capacity (if k+1 ≤ c then nativeUnaryRank s0 i (k+1) else nativeUnaryRank s0 j (k+1))+1 =
        capacity (if k ≤ c then nativeUnaryRank s0 i k else nativeUnaryRank s0 j k)
      rw [if_neg (by omega),if_neg (by omega : ¬ k ≤ c)]
      exact nativeUnaryRank_step s0 hEmpty j k hd
  have hSplit : f (s+1) = splitProfile (u s) := by
    have hb : b = !(resolvedFairEventEdge s0 p (resolvedFairEventCodePosition s0 i)) := rfl
    have hu : u s = nativeUnaryRank s0 i s := if_pos hsc.le
    cases hi : resolvedFairEventEdge s0 p (resolvedFairEventCodePosition s0 i) <;>
      cases hj : resolvedFairEventEdge s0 p (resolvedFairEventCodePosition s0 j)
    · exact False.elim (hNe (hi.trans hj.symm))
    · have hb' : b = true := by rw [hb,hi]; rfl
      have h := nativePairProfile_split s0 hEmpty p i j hsc hsd
        hMarker hStart hOld hi hj
      change (if b then nativePairProfile s0 i j (s+1) else nativePairProfile s0 j i (s+1)) =
        splitProfile (u s)
      rw [hb',hu]
      exact h.1
    · have hb' : b = false := by rw [hb,hi]; rfl
      have h := nativePairProfile_split s0 hEmpty p j i hsd hsc
        hMarker hStart (fun q hq => (hOld q hq).symm) hj hi
      change (if b then nativePairProfile s0 i j (s+1) else nativePairProfile s0 j i (s+1)) =
        splitProfile (u s)
      rw [hb',hu]
      exact h.1.trans (congrArg splitProfile h.2)
    · exact False.elim (hNe (hi.trans hj.symm))
  have hPair (k : Nat) (hsk : s < k) (hkc : k < c) :
      f (k+1) = f k ∨ Covers (f (k+1)) (f k) := by
    have hkd : k < d := hkc.trans hcd
    have hP : p < resolvedFairEventBoundary s0 k := by
      rw [show p = resolvedFairEventBoundary s0 s from hStart]
      exact oneGapBatchBoundary_strictMono _ (resolvedFairEventBlock_positive s0) hsk
    have hdij := nativeNonedge_distinct_after_split s0 hEmpty i j p k
      hP hkc.le hkd.le hNe
    by_cases hb : b = true
    · simpa only [f,nativeNonedgePair,hb,if_true] using
        nativePairProfile_step s0 hEmpty i j k hkc hkd hdij
    · have hb' : b = false := by
        cases he : b with
        | false => rfl
        | true => exact False.elim (hb he)
      obtain ⟨q,hq,hneq⟩ := hdij
      have hrev : ∃ q ∈ (resolvedFairEvent s0 k).preOld,
          (resolvedFairEvent s0 k).edge q (2*j) ≠ (resolvedFairEvent s0 k).edge q (2*i) :=
        ⟨q,hq,hneq.symm⟩
      simpa only [f,nativeNonedgePair,hb',Bool.false_eq_true,if_false] using
        nativePairProfile_step s0 hEmpty j i k hkd hkc hrev
  have hCode0 := nativePairProfile_code_first s0 hEmpty i j hij hNonedge
  have hU : u (c+1) = nativeUnaryRank s0 j (c+1) := if_neg (by omega)
  have hCode : if b then
      IsProfile (f c) ∧ leftCapacity (f c) = 1 ∧
      jointCapacity (f c) = rightCapacity (f c) ∧ u (c+1) = (f c).2.1
      else IsProfile (f c) ∧ rightCapacity (f c) = 1 ∧
      jointCapacity (f c) = leftCapacity (f c) ∧ u (c+1) = (f c).1 := by
    by_cases hb : b = true
    · simp only [hb,if_true,f,nativeNonedgePair,hU]
      exact hCode0
    · have hb' : b = false := by
        cases he : b with
        | false => rfl
        | true => exact False.elim (hb he)
      simp only [hb',Bool.false_eq_true,if_false,f,nativeNonedgePair,hU,
        nativePairProfile_swap s0 i j c]
      rcases hCode0 with ⟨hProf,hOne,hJoint,hRank⟩
      refine ⟨?_,hOne,hJoint,hRank⟩
      refine ⟨hProf.2.1,hProf.1,?_⟩
      let p := nativePairProfile s0 i j c
      change jointCapacity p ≤ rightCapacity p + leftCapacity p
      rw [Nat.add_comm (rightCapacity p) (leftCapacity p)]
      exact hProf.2.2
  have hLast : capacity (u d) = 1 := by
    have hu : u d = nativeUnaryRank s0 j d := if_neg (not_le_of_gt hcd)
    rw [hu]
    exact nativeUnaryRank_last s0 j
  exact ⟨phaseEvents_accepted u f s c d b hsc hcd hu0 hUnary hSplit hPair hCode hLast,
    phaseState_initial u f s c d hu0,
    fun k hk => phaseEvent_step u f s c d b hsc hcd hUnary hSplit hPair hCode hLast k hk⟩

theorem nativeNonedgeEvents_accepted
    (s0 : ResolvedBareStage 4 (resolvedEvenTail 0)) (hEmpty : s0.old = ∅)
    (i j : Nat) (hij : i < j) (hNonedge : s0.edge (2*i) (2*j) = false) :
    Accepts initialState (nativeNonedgeEvents s0 hEmpty i j hij) :=
  (nativeNonedgeTrace_correct s0 hEmpty i j hij hNonedge).1

/-- The actual history map on increasing nonedge indices of the fair
resolved copy. Its codomain has the independently verified size 24. -/
noncomputable def nativeNonedgeHistory
    (s0 : ResolvedBareStage 4 (resolvedEvenTail 0)) (hEmpty : s0.old = ∅)
    (i j : Nat) (hij : i < j) (hNonedge : s0.edge (2*i) (2*j) = false) : History :=
  ⟨nativeNonedgeEvents s0 hEmpty i j hij,
    nativeNonedgeEvents_accepted s0 hEmpty i j hij hNonedge⟩

end Kk
