import Kk.NonedgeActualHistory
import Kk.NonedgeBlockDecoder
import Mathlib.Tactic

/-!
# The actual chronological word

The native legality proof supplies each stuttering transition. The
literal descriptor depends on the survivor label only after the
first code, and that code sets the label. Thus we can initialize it
to its eventual value without changing the decoded word.
-/

namespace Kk.NonedgeHistory

theorem decodeBlock_before_survivor_irrelevant (b c : Bool) (s : State) (e : Event)
    (h : match s with | .afterCode _ => False | _ => True) :
    decodeBlock b s e = decodeBlock c s e := by
  cases s <;> cases e <;> simp_all [decodeBlock]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem next_survivor_same_if_afterCode :
    ∀ b c : Bool, ∀ s : State, ∀ e : Event, ∀ t : State,
      next s e = some t →
      (match s with | .afterCode _ => False | _ => True) →
      (match t with | .afterCode _ => True | _ => False) →
      nextSurvivor b e = nextSurvivor c e := by
  let (s : State) : Decidable (match s with | .afterCode _ => False | _ => True) := by
    cases s <;> infer_instance
  let (t : State) : Decidable (match t with | .afterCode _ => True | _ => False) := by
    cases t <;> infer_instance
  decide

theorem decodeBlocks_survivor_irrelevant_before
    (b c : Bool) (s : State) (es : List Event) (h : Accepts s es)
    (hPhase : match s with | .afterCode _ => False | _ => True) :
    decodeBlocks b s es = decodeBlocks c s es := by
  induction es generalizing b c s with
  | nil => rfl
  | cons e es ih =>
      cases he : next s e with
      | none => simp [Accepts,he] at h
      | some t =>
          have ht : Accepts t es := by simpa [Accepts,he] using h
          simp only [decodeBlocks,he,List.cons.injEq]
          refine ⟨decodeBlock_before_survivor_irrelevant b c s e hPhase,?_⟩
          by_cases hSame : nextSurvivor b e = nextSurvivor c e
          · rw [hSame]
          · have htPhase : match t with | .afterCode _ => False | _ => True := by
              cases ht' : t with
              | beforeSplit r => trivial
              | pair p => trivial
              | done => trivial
              | afterCode r =>
                  exact hSame (next_survivor_same_if_afterCode b c s e t he hPhase
                    (by rw [ht']; trivial))
            exact ih (nextSurvivor b e) (nextSurvivor c e) t ht htPhase

def chronologicalBlocks (descriptor : Nat → Option DiaryBlock) (k : Nat) : Nat → List DiaryBlock
  | 0 => []
  | n+1 =>
      match descriptor k with
      | none => chronologicalBlocks descriptor (k+1) n
      | some d => d :: chronologicalBlocks descriptor (k+1) n

theorem decodeChronological_fixed_survivor (b : Bool) (state : Nat → State)
    (event : Nat → Option Event) (k n : Nat)
    (h : ∀ j, k ≤ j → j < k+n → ∀ e, event j = some e → nextSurvivor b e = b) :
    decodeChronological b state event k n =
      chronologicalBlocks (fun j => (event j).map (decodeBlock b (state j))) k n := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
      have ht : ∀ j, k+1 ≤ j → j < k+1+n → ∀ e,
          event j = some e → nextSurvivor b e = b :=
        fun j h0 h1 e he => h j (by omega) (by omega) e he
      cases he : event k with
      | none => simpa only [decodeChronological,chronologicalBlocks,he,Option.map_none]
          using ih (k+1) ht
      | some e =>
          have hb := h k le_rfl (by omega) e he
          simp only [decodeChronological,chronologicalBlocks,he,Option.map_some,hb]
          rw [ih (k+1) ht]

theorem chronologicalBlocks_congr (a b : Nat → Option DiaryBlock) (k n : Nat)
    (h : ∀ j, k ≤ j → j < k+n → a j = b j) :
    chronologicalBlocks a k n = chronologicalBlocks b k n := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
      have he := h k le_rfl (by omega)
      have ht := ih (k+1) (fun j h0 h1 => h j (by omega) (by omega))
      simp only [chronologicalBlocks,he,ht]

theorem phaseEvent_survivor (u : Nat → Rank) (f : Nat → Bounds)
    (s c d : Nat) (b : Bool) (k : Nat) (e : Event)
    (h : phaseEvent u f s c d b k = some e) :
    nextSurvivor b e = b := by
  unfold phaseEvent at h
  split at h
  · injection h with he
    subst e
    rfl
  · split at h
    · injection h with he
      subst e
      cases b <;> rfl
    · split at h
      · injection h with he
        subst e
        rfl
      · split at h
        · split at h
          · contradiction
          · injection h with he
            subst e
            rfl
        · split at h
          · split at h
            · contradiction
            · injection h with he
              subst e
              rfl
          · contradiction

end Kk.NonedgeHistory

namespace Kk
open NonedgeHistory

noncomputable def nativeNonedgePhaseState
    (s0 : ResolvedBareStage 4 (resolvedEvenTail 0)) (hEmpty : s0.old = ∅)
    (i j : Nat) (hij : i < j) : Nat → State :=
  let s := resolvedFairVertexEventIndex s0 (nativeNonedgeSplitPosition s0 hEmpty i j hij)
  let b := nativeNonedgeLeftFirst s0 hEmpty i j hij
  phaseState (nativeNonedgeUnary s0 i j) (nativeNonedgePair s0 i j b)
    s (resolvedFairCodingEvent s0 i) (resolvedFairCodingEvent s0 j)

noncomputable def nativeNonedgePhaseEvent
    (s0 : ResolvedBareStage 4 (resolvedEvenTail 0)) (hEmpty : s0.old = ∅)
    (i j : Nat) (hij : i < j) : Nat → Option Event :=
  let s := resolvedFairVertexEventIndex s0 (nativeNonedgeSplitPosition s0 hEmpty i j hij)
  let b := nativeNonedgeLeftFirst s0 hEmpty i j hij
  phaseEvent (nativeNonedgeUnary s0 i j) (nativeNonedgePair s0 i j b)
    s (resolvedFairCodingEvent s0 i) (resolvedFairCodingEvent s0 j) b

noncomputable def nativeNonedgeDecodedOccurrence
    (s0 : ResolvedBareStage 4 (resolvedEvenTail 0)) (hEmpty : s0.old = ∅)
    (i j : Nat) (hij : i < j) (k : Nat) : Option DiaryBlock :=
  (nativeNonedgePhaseEvent s0 hEmpty i j hij k).map
    (decodeBlock (nativeNonedgeLeftFirst s0 hEmpty i j hij)
      (nativeNonedgePhaseState s0 hEmpty i j hij k))

theorem nativeNonedge_decodedWord
    (s0 : ResolvedBareStage 4 (resolvedEvenTail 0)) (hEmpty : s0.old = ∅)
    (i j : Nat) (hij : i < j) (hn : s0.edge (2*i) (2*j) = false) :
    chronologicalBlocks (nativeNonedgeDecodedOccurrence s0 hEmpty i j hij) 0
      (resolvedFairCodingEvent s0 j+1) =
      historyBlocks (nativeNonedgeHistory s0 hEmpty i j hij hn) := by
  let state := nativeNonedgePhaseState s0 hEmpty i j hij
  let event := nativeNonedgePhaseEvent s0 hEmpty i j hij
  let b := nativeNonedgeLeftFirst s0 hEmpty i j hij
  let n := resolvedFairCodingEvent s0 j+1
  let es := nativeNonedgeEvents s0 hEmpty i j hij
  have h := nativeNonedgeTrace_correct s0 hEmpty i j hij hn
  have hStart : state 0 = initialState := h.2.1
  have hStep : ∀ k, 0 ≤ k → k < 0+n →
      StutteringStep (state k) (state (k+1)) (event k) := by
    intro k _ hk
    have hk' : k < resolvedFairCodingEvent s0 j + 1 := by simpa only [n,Nat.zero_add] using hk
    exact h.2.2 k (Nat.lt_succ_iff.mp hk')
  have hSurvivor : ∀ k, 0 ≤ k → k < 0+n → ∀ e,
      event k = some e → nextSurvivor b e = b := by
    intro k _ _ e he
    exact phaseEvent_survivor _ _ _ _ _ b k e he
  have hFixed := decodeChronological_fixed_survivor b state event 0 n hSurvivor
  have hDecode := decodeChronological_eq b state event 0 n hStep
  change chronologicalBlocks (fun k => (event k).map (decodeBlock b (state k))) 0 n =
    decodeBlocks false initialState es
  rw [← hFixed,hDecode,hStart]
  exact decodeBlocks_survivor_irrelevant_before b false initialState es h.1 (by trivial)

end Kk
