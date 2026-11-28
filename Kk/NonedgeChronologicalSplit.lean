import Kk.ResolvedDiaryRetention
import Kk.ResolvedEventDescriptor
import Mathlib.Tactic

/-!
# The actual first separating marker of a pair

The first differing ordinary column occurs strictly before the first
selected coding event, since saturation uses an actual singleton
coded class. The earliest difference cannot be a cover or a code:
both preserve equality of the complete old columns. Hence it is
a singleton marker. This gives a global chronological split location
and orientation, rather than assuming the phase boundary of a diary.
-/

namespace Kk

theorem resolvedFairEvent_original_live_le
    (s0 : ResolvedBareStage 4 (resolvedEvenTail 0)) (k i : Nat)
    (hi : k ≤ resolvedFairCodingEvent s0 i) :
    2*i ∈ resolvedEvenTail (resolvedFairEventLocation s0 k).1 := by
  rcases lt_or_eq_of_le hi with h | h
  · exact resolvedFairEvent_later_original_live s0 k i h
  · rw [h,resolvedFairCodingEvent_location]
    exact resolvedEvenTail_coding i

theorem resolvedFairEvent_index_lt_code
    (s0 : ResolvedBareStage 4 (resolvedEvenTail 0)) (p i : Nat)
    (hp : p < resolvedFairEventCodePosition s0 i) :
    resolvedFairVertexEventIndex s0 p < resolvedFairCodingEvent s0 i := by
  have hLe := resolvedFairVertexEventIndex_mono s0 hp.le
  rw [resolvedFairVertexEventIndex_codePosition] at hLe
  apply lt_of_le_of_ne hLe
  intro hEq
  have hb := (resolvedFairEventBoundary_bounds s0 p).1
  rw [hEq] at hb
  exact (not_le_of_gt hp) hb

theorem resolvedFairEvent_column_at
    (s0 : ResolvedBareStage 4 (resolvedEvenTail 0)) (k p i : Nat)
    (hp : resolvedFairEventVertex s0 p ∈ (resolvedFairEvent s0 k).postOld)
    (hi : k ≤ resolvedFairCodingEvent s0 i) :
    resolvedFairEventEdge s0 p (resolvedFairEventCodePosition s0 i) =
      (resolvedFairEvent s0 k).edge (resolvedFairEventVertex s0 p) (2*i) := by
  unfold resolvedFairEventEdge
  rw [resolvedFairEventVertex_coded]
  exact resolvedFairEvent_agreement s0 k _ _ (Or.inl hp)
    (Or.inr (resolvedFairEvent_original_live_le s0 k i hi))

theorem resolvedFairEvent_oldColumns_iff
    (s0 : ResolvedBareStage 4 (resolvedEvenTail 0)) (hEmpty : s0.old = ∅)
    (k i j : Nat)
    (hi : k ≤ resolvedFairCodingEvent s0 i)
    (hj : k ≤ resolvedFairCodingEvent s0 j) :
    (∀ p < resolvedFairEventBoundary s0 k,
      resolvedFairEventEdge s0 p (resolvedFairEventCodePosition s0 i) =
        resolvedFairEventEdge s0 p (resolvedFairEventCodePosition s0 j)) ↔
      ∀ q ∈ (resolvedFairEvent s0 k).preOld,
        (resolvedFairEvent s0 k).edge q (2*i) =
          (resolvedFairEvent s0 k).edge q (2*j) := by
  constructor
  · intro h q hq
    obtain ⟨p,hp,rfl⟩ := (resolvedFairEventVertex_prefix s0 hEmpty k q).mpr hq
    have hPost : resolvedFairEventVertex s0 p ∈ (resolvedFairEvent s0 k).postOld :=
      Finset.mem_union.mpr (Or.inl hq)
    exact (resolvedFairEvent_column_at s0 k p i hPost hi).symm.trans
      ((h p hp).trans (resolvedFairEvent_column_at s0 k p j hPost hj))
  · intro h p hp
    have hOld := (resolvedFairEventVertex_prefix s0 hEmpty k _).mp ⟨p,hp,rfl⟩
    have hPost : resolvedFairEventVertex s0 p ∈ (resolvedFairEvent s0 k).postOld :=
      Finset.mem_union.mpr (Or.inl hOld)
    exact (resolvedFairEvent_column_at s0 k p i hPost hi).trans
      ((h _ hOld).trans (resolvedFairEvent_column_at s0 k p j hPost hj).symm)

theorem ResolvedEventCertificate.code_columns_distinct {W : Set Nat} {r : Nat}
    {e : ResolvedEvent} (h : ResolvedEventCertificate W r e)
    (hKind : e.kind = .code) (v : Nat) (hv : v ∈ W) (hne : v ≠ r) :
    ∃ p ∈ e.preOld, e.edge p r ≠ e.edge p v := by
  classical
  cases h with
  | marker => simp at hKind
  | cover => simp at hKind
  | code s hr hSat hExact hSingleton hConst =>
      by_contra hn
      push_neg at hn
      apply hne
      exact hSingleton v hv ((hExact v hv r hr).mpr (fun p hp => (hn p hp).symm))

theorem resolvedFairEvent_firstCode_columns_distinct
    (s0 : ResolvedBareStage 4 (resolvedEvenTail 0)) (hEmpty : s0.old = ∅)
    (i j : Nat) (hij : i < j) :
    ∃ p < resolvedFairEventCodePosition s0 i,
      resolvedFairEventEdge s0 p (resolvedFairEventCodePosition s0 i) ≠
        resolvedFairEventEdge s0 p (resolvedFairEventCodePosition s0 j) := by
  classical
  let k := resolvedFairCodingEvent s0 i
  have hj : k ≤ resolvedFairCodingEvent s0 j :=
    (resolvedFairCodingEvent_strictMono s0 hij).le
  have hLive : 2*j ∈ resolvedEvenTail i := by
    change (2*j) % 2 = 0 ∧ 2*i ≤ 2*j
    omega
  have hNative := (resolvedFairCodingEvent_certificate s0 i).code_columns_distinct
    (resolvedFairCodingEvent_spec s0 i).1 (2*j) hLive (by omega)
  by_contra hn
  push_neg at hn
  have hCols := (resolvedFairEvent_oldColumns_iff s0 hEmpty k i j le_rfl hj).mp hn
  obtain ⟨p,hp,hBad⟩ := hNative
  exact hBad (hCols p hp)

/-- Every event block preceding the first selected code lies wholly
in a round in which both terminals are still live. The actual first
different column must belong to a private singleton marker. -/
theorem resolvedFairEvent_firstSplit
    (s0 : ResolvedBareStage 4 (resolvedEvenTail 0)) (hEmpty : s0.old = ∅)
    (i j : Nat) (hij : i < j) :
    ∃ p : Nat,
      p < resolvedFairEventCodePosition s0 i ∧
      (∀ q < p,
        resolvedFairEventEdge s0 q (resolvedFairEventCodePosition s0 i) =
          resolvedFairEventEdge s0 q (resolvedFairEventCodePosition s0 j)) ∧
      resolvedFairEventEdge s0 p (resolvedFairEventCodePosition s0 i) ≠
        resolvedFairEventEdge s0 p (resolvedFairEventCodePosition s0 j) ∧
      (resolvedFairEvent s0 (resolvedFairVertexEventIndex s0 p)).kind = .marker ∧
      p = resolvedFairEventBoundary s0 (resolvedFairVertexEventIndex s0 p) ∧
      resolvedFairEventBoundary s0 (resolvedFairVertexEventIndex s0 p+1) = p+1 := by
  classical
  let B : Nat → Prop := fun p =>
    p < resolvedFairEventCodePosition s0 i ∧
      resolvedFairEventEdge s0 p (resolvedFairEventCodePosition s0 i) ≠
        resolvedFairEventEdge s0 p (resolvedFairEventCodePosition s0 j)
  have hExists : ∃ p, B p :=
    resolvedFairEvent_firstCode_columns_distinct s0 hEmpty i j hij
  let p := Nat.find hExists
  have hp : B p := Nat.find_spec hExists
  have hBefore (q : Nat) (hq : q < p) :
      resolvedFairEventEdge s0 q (resolvedFairEventCodePosition s0 i) =
        resolvedFairEventEdge s0 q (resolvedFairEventCodePosition s0 j) := by
    by_contra hn
    exact Nat.find_min hExists hq ⟨hq.trans hp.1,hn⟩
  let k := resolvedFairVertexEventIndex s0 p
  have hb := resolvedFairEventBoundary_bounds s0 p
  have hi := resolvedFairEvent_index_lt_code s0 p i hp.1
  have hj := hi.trans (resolvedFairCodingEvent_strictMono s0 hij)
  have hLiveI := resolvedFairEvent_later_original_live s0 k i hi
  have hLiveJ := resolvedFairEvent_later_original_live s0 k j hj
  have hOld := (resolvedFairEvent_oldColumns_iff s0 hEmpty k i j hi.le hj.le).mp
    (fun q hq => hBefore q (hq.trans_le hb.1))
  have hCert := resolvedFairEvent_certificate s0 k
  have hMember := resolvedFairEventVertex_mem_block s0 p
  have hPost : resolvedFairEventVertex s0 p ∈ (resolvedFairEvent s0 k).postOld :=
    Finset.mem_union.mpr (Or.inr (List.mem_toFinset.mpr hMember))
  have hNe : (resolvedFairEvent s0 k).edge (resolvedFairEventVertex s0 p) (2*i) ≠
      (resolvedFairEvent s0 k).edge (resolvedFairEventVertex s0 p) (2*j) := by
    intro h
    exact hp.2 ((resolvedFairEvent_column_at s0 k p i hPost hi.le).trans
      (h.trans (resolvedFairEvent_column_at s0 k p j hPost hj.le).symm))
  have hMarker : (resolvedFairEvent s0 k).kind = .marker := by
    cases hKind : (resolvedFairEvent s0 k).kind
    · rfl
    · exact False.elim (hNe (hCert.cover_no_split hKind _ hMember
        (2*i) (2*j) hLiveI hLiveJ hOld))
    · have hBlock := hCert.code_block hKind
      have he : resolvedFairEventVertex s0 p = 2*(resolvedFairEventLocation s0 k).1 := by
        have hm : resolvedFairEventVertex s0 p ∈ (resolvedFairEvent s0 k).block := hMember
        rw [hBlock] at hm
        exact List.mem_singleton.mp hm
      apply False.elim
      apply hNe
      rw [he]
      exact hCert.code_no_split hKind (2*i) (2*j) hLiveI hLiveJ hOld
  obtain ⟨v,hv⟩ := hCert.marker_block_singleton hMarker
  have hLen : (resolvedFairEventBlock s0 k).length = 1 := by
    change (resolvedFairEvent s0 k).block.length = 1
    simp [hv]
  have hEnd : resolvedFairEventBoundary s0 (k+1) =
      resolvedFairEventBoundary s0 k + 1 := by
    unfold resolvedFairEventBoundary
    rw [oneGapBatchBoundary_succ,hLen]
  change resolvedFairEventBoundary s0 k ≤ p ∧ p < resolvedFairEventBoundary s0 (k+1) at hb
  have hStart : p = resolvedFairEventBoundary s0 k := by omega
  have hFinish : resolvedFairEventBoundary s0 (k+1) = p+1 := by omega
  exact ⟨p,hp.1,hBefore,hp.2,hMarker,hStart,hFinish⟩

/-- The first separating position is unique, independently of any
choice of envelope or any finite history enumerator. -/
theorem resolvedFairEvent_firstSplit_unique
    (s0 : ResolvedBareStage 4 (resolvedEvenTail 0)) (i j p q : Nat)
    (hp : ∀ r < p,
      resolvedFairEventEdge s0 r (resolvedFairEventCodePosition s0 i) =
        resolvedFairEventEdge s0 r (resolvedFairEventCodePosition s0 j))
    (hp' : resolvedFairEventEdge s0 p (resolvedFairEventCodePosition s0 i) ≠
      resolvedFairEventEdge s0 p (resolvedFairEventCodePosition s0 j))
    (hq : ∀ r < q,
      resolvedFairEventEdge s0 r (resolvedFairEventCodePosition s0 i) =
        resolvedFairEventEdge s0 r (resolvedFairEventCodePosition s0 j))
    (hq' : resolvedFairEventEdge s0 q (resolvedFairEventCodePosition s0 i) ≠
      resolvedFairEventEdge s0 q (resolvedFairEventCodePosition s0 j)) :
    p = q := by
  rcases lt_trichotomy p q with h | h | h
  · exact False.elim (hp' (hq p h))
  · exact h
  · exact False.elim (hq' (hp q h))

end Kk
