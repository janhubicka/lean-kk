import Kk.NonedgeVisibility
import Kk.NonedgeActualBlockDescriptor
import Kk.NonedgeDecodedChronology
import Mathlib.Tactic

/-!
# Literal geometry of the actual visible occurrences

The abstract descriptor of a strict native unary or pair transition
is recovered on every chronological vertex of its block. The two
distinguished code events have singleton blocks, and the nonedge
hypothesis makes both selected columns zero. A later auxiliary block
has zero edges to the already coded selected original by birth
geometry, not by a projected age test.
-/

namespace Kk
open NonedgeHistory NonedgeProfileBridge

/-- An ordinary coordinate in the interval of k reads a native
member of the entire event block, and has event index k. -/
theorem resolvedFairEvent_interval_index
    (s0 : ResolvedBareStage 4 (resolvedEvenTail 0)) (k x : Nat)
    (h0 : resolvedFairEventBoundary s0 k ≤ x)
    (h1 : x < resolvedFairEventBoundary s0 (k+1)) :
    resolvedFairVertexEventIndex s0 x = k :=
  (oneGapBatchIndex_eq_iff _ (resolvedFairEventBlock_positive s0) x k).mpr ⟨h0,h1⟩

theorem resolvedFairEvent_column_interval
    (s0 : ResolvedBareStage 4 (resolvedEvenTail 0)) (k x v : Nat)
    (h0 : resolvedFairEventBoundary s0 k ≤ x)
    (h1 : x < resolvedFairEventBoundary s0 (k+1))
    (hv : k ≤ resolvedFairCodingEvent s0 v) :
    resolvedFairEventEdge s0 x (resolvedFairEventCodePosition s0 v) =
      (resolvedFairEvent s0 k).edge (resolvedFairEventVertex s0 x) (2*v) := by
  have hMem := resolvedFairEvent_position_in_block s0 k x h0 h1
  exact resolvedFairEvent_column_at s0 k x v
    (Finset.mem_union.mpr (Or.inr (List.mem_toFinset.mpr hMem))) hv

/-- A strict unary rank change is not an unselected code; the
literal block is positive on its live representative and has
the exact length dictated by the lower rank. -/
theorem nativeUnaryRank_strict_geometry
    (s0 : ResolvedBareStage 4 (resolvedEvenTail 0)) (hEmpty : s0.old = ∅)
    (v k : Nat) (hv : k < resolvedFairCodingEvent s0 v)
    (hStrict : nativeUnaryRank s0 v (k+1) ≠ nativeUnaryRank s0 v k) :
    (resolvedFairEvent s0 k).kind ≠ .code ∧
    (resolvedFairEventBlock s0 k).length = 3-capacity (nativeUnaryRank s0 v (k+1)) ∧
    ∀ x, resolvedFairEventBoundary s0 k ≤ x →
      x < resolvedFairEventBoundary s0 (k+1) →
      resolvedFairEventEdge s0 x (resolvedFairEventCodePosition s0 v) = true := by
  let f : Fin 1 → Nat := fun _ => v
  let e := resolvedFairEvent s0 k
  have hNe : nativePostAge s0 k f ≠ nativePreAge s0 k f :=
    fun he => hStrict ((nativeUnaryRank_eq_iff s0 hEmpty v k hv).mpr he)
  have hAux : e.kind ≠ .code := by
    intro hc
    apply hNe
    exact (nativePreAge_succ_eq_postAge s0 hEmpty k f (fun _ => hv)).symm.trans
      (nativeCode_neutral s0 hEmpty k hc f (fun _ => hv))
  obtain ⟨a,b,ha,hb,_hUnit,hLen,hBits⟩ :=
    (resolvedFairEvent_certificate s0 k).unary_aux_descriptor hAux (2*v)
      (resolvedFairEvent_later_original_live s0 k v hv) hNe
  have hRead : nativeUnaryRank s0 v (k+1) = b := by
    change diaryReadRank (nativePreAge s0 (k+1) f unaryDiarySupport) = b
    rw [nativePreAge_succ_eq_postAge s0 hEmpty k f (fun _ => hv)]
    have he : nativePostAge s0 k f unaryDiarySupport = capacity b := hb
    rw [he,diaryReadRank_capacity]
  refine ⟨hAux,?_,?_⟩
  · rw [hRead]
    exact hLen
  · intro x hx0 hx1
    rw [resolvedFairEvent_column_interval s0 k x v hx0 hx1 hv.le]
    exact hBits _ (resolvedFairEvent_position_in_block s0 k x hx0 hx1)

/-- The strict pair transition gives both literal columns in the
chosen orientation, and the entire block has the decoded size. -/
theorem nativePairProfile_strict_geometry
    (s0 : ResolvedBareStage 4 (resolvedEvenTail 0)) (hEmpty : s0.old = ∅)
    (v w k : Nat) (hv : k < resolvedFairCodingEvent s0 v)
    (hw : k < resolvedFairCodingEvent s0 w)
    (hDistinct : ∃ q ∈ (resolvedFairEvent s0 k).preOld,
      (resolvedFairEvent s0 k).edge q (2*v) ≠ (resolvedFairEvent s0 k).edge q (2*w))
    (hStrict : nativePairProfile s0 v w (k+1) ≠ nativePairProfile s0 v w k) :
    let p := nativePairProfile s0 v w k
    let q := nativePairProfile s0 v w (k+1)
    (resolvedFairEvent s0 k).kind ≠ .code ∧
      (resolvedFairEventBlock s0 k).length = pairCoverBlockSize q p ∧
      ∀ x, resolvedFairEventBoundary s0 k ≤ x →
        x < resolvedFairEventBoundary s0 (k+1) →
        (resolvedFairEventEdge s0 x (resolvedFairEventCodePosition s0 v),
          resolvedFairEventEdge s0 x (resolvedFairEventCodePosition s0 w)) =
          (essentialPairSupport q p).positive := by
  dsimp only
  let target : Fin 2 → Nat := ![v,w]
  let a : Fin 2 → Nat := ![2*v,2*w]
  let e := resolvedFairEvent s0 k
  let p := nativePairProfile s0 v w k
  let q := nativePairProfile s0 v w (k+1)
  have ht (z : Fin 2) : k < resolvedFairCodingEvent s0 (target z) := by
    fin_cases z
    · exact hv
    · exact hw
  have hA : (fun z => 2*target z) = a := by
    funext z
    fin_cases z <;> rfl
  have hNe : nativePostAge s0 k target ≠ nativePreAge s0 k target :=
    fun he => hStrict ((nativePairProfile_eq_iff s0 hEmpty v w k hv hw).mpr he)
  have hAux : e.kind ≠ .code := by
    intro hc
    apply hNe
    exact (nativePreAge_succ_eq_postAge s0 hEmpty k target ht).symm.trans
      (nativeCode_neutral s0 hEmpty k hc target ht)
  have hUp : resolvedTargetAge e.edge 4 e.preOld a = toAge p := by
    have h := (nativePairProfile_spec s0 v w k hv.le hw.le).1.symm
    change nativePreAge s0 k target = toAge p at h
    unfold nativePreAge at h
    rw [hA] at h
    exact h
  have hLow : resolvedTargetAge e.edge 4 e.postOld a = toAge q := by
    have h := (nativePairProfile_spec s0 v w (k+1) hv hw).1.symm
    change nativePreAge s0 (k+1) target = toAge q at h
    rw [nativePreAge_succ_eq_postAge s0 hEmpty k target ht] at h
    unfold nativePostAge at h
    rw [hA] at h
    exact h
  obtain ⟨_hCover,hSize,hBits⟩ :=
    (resolvedFairEvent_certificate s0 k).nonedge_pair_aux_descriptor hAux (2*v) (2*w)
      (resolvedFairEvent_later_original_live s0 k v hv)
      (resolvedFairEvent_later_original_live s0 k w hw) hDistinct p q hUp hLow hStrict
  refine ⟨hAux,hSize,?_⟩
  intro x hx0 hx1
  rw [resolvedFairEvent_column_interval s0 k x v hx0 hx1 hv.le,
    resolvedFairEvent_column_interval s0 k x w hx0 hx1 hw.le]
  exact hBits _ (resolvedFairEvent_position_in_block s0 k x hx0 hx1)

theorem nativeNonedge_firstSplit_geometry
    (s0 : ResolvedBareStage 4 (resolvedEvenTail 0)) (hEmpty : s0.old = ∅)
    (i j : Nat) (hij : i < j) :
    let p := nativeNonedgeSplitPosition s0 hEmpty i j hij
    let s := resolvedFairVertexEventIndex s0 p
    let b := nativeNonedgeLeftFirst s0 hEmpty i j hij
    (resolvedFairEvent s0 s).kind ≠ .code ∧
      (resolvedFairEventBlock s0 s).length = 1 ∧
      ∀ x, resolvedFairEventBoundary s0 s ≤ x →
        x < resolvedFairEventBoundary s0 (s+1) →
        (resolvedFairEventEdge s0 x (resolvedFairEventCodePosition s0 (if b then i else j)),
          resolvedFairEventEdge s0 x (resolvedFairEventCodePosition s0 (if b then j else i))) =
          (false,true) := by
  dsimp only
  let p := nativeNonedgeSplitPosition s0 hEmpty i j hij
  let s := resolvedFairVertexEventIndex s0 p
  let b := nativeNonedgeLeftFirst s0 hEmpty i j hij
  obtain ⟨_,_,hne,hMark,hStart,hEnd⟩ :=
    nativeNonedgeSplitPosition_spec s0 hEmpty i j hij
  have hS : p = resolvedFairEventBoundary s0 s := hStart
  have hE : resolvedFairEventBoundary s0 (s+1) = p+1 := hEnd
  obtain ⟨x,hBlock⟩ := (resolvedFairEvent_certificate s0 s).marker_block_singleton hMark
  refine ⟨by rw [show (resolvedFairEvent s0 s).kind = .marker from hMark]; decide,?_,?_⟩
  · change (resolvedFairEvent s0 s).block.length = 1
    rw [hBlock]
    rfl
  · intro y h0 h1
    have he : y = p := by omega
    subst y
    have hb : b = !(resolvedFairEventEdge s0 p (resolvedFairEventCodePosition s0 i)) := rfl
    change (resolvedFairEventEdge s0 p (resolvedFairEventCodePosition s0 (if b then i else j)),
      resolvedFairEventEdge s0 p (resolvedFairEventCodePosition s0 (if b then j else i))) =
      (false,true)
    cases hi : resolvedFairEventEdge s0 p (resolvedFairEventCodePosition s0 i) <;>
      cases hj : resolvedFairEventEdge s0 p (resolvedFairEventCodePosition s0 j)
    · exact False.elim (hne (hi.trans hj.symm))
    · have hb' : b = true := by rw [hb,hi]; rfl
      rw [hb']
      exact Prod.ext hi hj
    · have hb' : b = false := by rw [hb,hi]; rfl
      rw [hb']
      exact Prod.ext hj hi
    · exact False.elim (hne (hi.trans hj.symm))

/-- A selected coding occurrence consists of its actual singleton
coding position. Both columns into the selected nonedge are zero. -/
theorem nativeNonedge_code_geometry
    (s0 : ResolvedBareStage 4 (resolvedEvenTail 0))
    (i j v : Nat) (hn : s0.edge (2*i) (2*j) = false)
    (hv : v = i ∨ v = j) :
    let k := resolvedFairCodingEvent s0 v
    (resolvedFairEvent s0 k).kind = .code ∧
      (resolvedFairEventBlock s0 k).length = 1 ∧
      ∀ x, resolvedFairEventBoundary s0 k ≤ x →
        x < resolvedFairEventBoundary s0 (k+1) →
        (resolvedFairEventEdge s0 x (resolvedFairEventCodePosition s0 i),
          resolvedFairEventEdge s0 x (resolvedFairEventCodePosition s0 j)) =
          (false,false) := by
  dsimp only
  let k := resolvedFairCodingEvent s0 v
  have hKind := (resolvedFairCodingEvent_spec s0 v).1
  have hLen : (resolvedFairEventBlock s0 k).length = 1 := by
    change (resolvedFairEvent s0 k).block.length = 1
    rw [(resolvedFairCodingEvent_spec s0 v).2]
    rfl
  have hEnd : resolvedFairEventBoundary s0 (k+1) =
      resolvedFairEventBoundary s0 k+1 := by
    unfold resolvedFairEventBoundary
    rw [oneGapBatchBoundary_succ,hLen]
  refine ⟨hKind,hLen,?_⟩
  intro x hx0 hx1
  have he : x = resolvedFairEventCodePosition s0 v := by
    change x = resolvedFairEventBoundary s0 k
    change resolvedFairEventBoundary s0 k ≤ x at hx0
    change x < resolvedFairEventBoundary s0 (k+1) at hx1
    rw [hEnd] at hx1
    omega
  rw [he]
  rcases hv with hv | hv
  · rw [hv]
    exact Prod.ext (resolvedFairEventEdge_loops s0 _)
      ((resolvedFairEventEdge_originals s0 i j).trans hn)
  · rw [hv]
    exact Prod.ext ((resolvedFairEventEdge_sym s0 _ _).trans
      ((resolvedFairEventEdge_originals s0 i j).trans hn))
      (resolvedFairEventEdge_loops s0 _)

/-- The column into an already coded terminal is zero on every
later auxiliary block. -/
theorem resolvedFairEvent_auxiliary_pastCode_zero
    (s0 : ResolvedBareStage 4 (resolvedEvenTail 0)) (hEmpty : s0.old = ∅)
    (v k x : Nat) (hv : resolvedFairCodingEvent s0 v < k)
    (hAux : (resolvedFairEvent s0 k).kind ≠ .code)
    (hx0 : resolvedFairEventBoundary s0 k ≤ x)
    (hx1 : x < resolvedFairEventBoundary s0 (k+1)) :
    resolvedFairEventEdge s0 x (resolvedFairEventCodePosition s0 v) = false := by
  have hi := resolvedFairEvent_interval_index s0 k x hx0 hx1
  have hc := resolvedFairVertexEventIndex_codePosition s0 v
  have hlt : resolvedFairVertexEventIndex s0 (resolvedFairEventCodePosition s0 v) <
      resolvedFairVertexEventIndex s0 x := by rw [hi,hc]; exact hv
  exact (resolvedFairEventEdge_auxiliary_prior_zero s0 hEmpty
    (resolvedFairEventCodePosition s0 v) x hlt (by rwa [hi])).2

end Kk
