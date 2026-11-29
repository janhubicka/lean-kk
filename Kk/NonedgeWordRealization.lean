import Kk.NonedgeNativeGeometry
import Kk.NonedgeWordCoordinates
import Mathlib.Tactic

/-!
# Realize the decoded word by the actual retained occurrences

The finite filter preserves all and only the visible occurrences
and their chronological order. The actual local geometry is stated
as one descriptor predicate. It supplies the normalized-coordinate
interface without an assumption of equality of whole graph tables.
-/

namespace Kk.NonedgeHistory

/-- Keep the indexing assertion's list argument outside the dependent
existential. Replacing a list by an equal list is then ordinary
congruence, not a rewrite inside the types of its Fin indices. -/
def ChronologicalIndexing (f : Nat → Option DiaryBlock) (k n : Nat)
    (word : List DiaryBlock) : Prop :=
  ∃ g : Fin word.length → Nat,
    StrictMono g ∧
    (∀ a, f (g a) = some (word.get a)) ∧
    ∀ j, (∃ a, g a = j) ↔ k ≤ j ∧ j < k+n ∧ f j ≠ none

private theorem chronologicalBlocks_indexed (f : Nat → Option DiaryBlock)
    (k n : Nat) : ChronologicalIndexing f k n (chronologicalBlocks f k n) := by
  induction n generalizing k with
  | zero =>
      change ChronologicalIndexing f k 0 []
      unfold ChronologicalIndexing
      refine ⟨Fin.elim0,?_,?_,?_⟩
      · intro a
        exact Fin.elim0 a
      · intro a
        exact Fin.elim0 a
      · intro j
        constructor
        · rintro ⟨a,_⟩
          exact Fin.elim0 a
        · intro h
          omega
  | succ n ih =>
      obtain ⟨g,hMono,hWord,hRange⟩ := ih (k+1)
      cases he : f k with
      | none =>
          have hList : chronologicalBlocks f k (n+1) =
              chronologicalBlocks f (k+1) n := by
            rw [chronologicalBlocks,he]
          have hGood : ChronologicalIndexing f k (n+1)
              (chronologicalBlocks f (k+1) n) := by
            unfold ChronologicalIndexing
            refine ⟨g,hMono,hWord,?_⟩
            intro j
            rw [hRange]
            constructor
            · intro h
              exact ⟨by omega,by omega,h.2.2⟩
            · intro h
              have hn : k ≠ j := by
                intro heq
                exact h.2.2 (heq ▸ he)
              exact ⟨by omega,by omega,h.2.2⟩
          exact (congrArg (ChronologicalIndexing f k (n+1)) hList).mpr hGood
      | some d =>
          have hList : chronologicalBlocks f k (n+1) =
              d :: chronologicalBlocks f (k+1) n := by
            rw [chronologicalBlocks,he]
          have hGood : ChronologicalIndexing f k (n+1)
              (d :: chronologicalBlocks f (k+1) n) := by
            unfold ChronologicalIndexing
            let g' : Fin ((chronologicalBlocks f (k+1) n).length+1) → Nat :=
              Fin.cases k g
            have hLater (a : Fin (chronologicalBlocks f (k+1) n).length) : k < g a :=
              ((hRange (g a)).mp ⟨a,rfl⟩).1
            refine ⟨g',?_,?_,?_⟩
            · intro a b hab
              revert hab
              refine Fin.cases ?_ (fun a => ?_) a
              · refine Fin.cases ?_ (fun b => ?_) b
                · intro h
                  exact False.elim ((lt_irrefl _) h)
                · intro _
                  exact hLater b
              · refine Fin.cases ?_ (fun b => ?_) b
                · intro h
                  exact False.elim (by have hh : a.val+1 < 0 := h; omega)
                · intro h
                  exact hMono (Fin.succ_lt_succ_iff.mp h)
            · intro a
              refine Fin.cases ?_ (fun a => ?_) a
              · exact he
              · exact hWord a
            · intro j
              constructor
              · rintro ⟨a,ha⟩
                revert ha
                refine Fin.cases ?_ (fun a => ?_) a
                · intro ha
                  change k = j at ha
                  subst j
                  exact ⟨le_rfl,by omega,by simp [he]⟩
                · intro ha
                  change g a = j at ha
                  have h := (hRange j).mp ⟨a,ha⟩
                  exact ⟨by omega,by omega,h.2.2⟩
              · intro h
                by_cases hj : j = k
                · exact ⟨0,hj.symm⟩
                · obtain ⟨a,ha⟩ := (hRange j).mpr ⟨by omega,by omega,h.2.2⟩
                  exact ⟨a.succ,ha⟩
          exact (congrArg (ChronologicalIndexing f k (n+1)) hList).mpr hGood

theorem chronologicalBlocks_indexing (f : Nat → Option DiaryBlock) (k n : Nat) :
    ∃ g : Fin (chronologicalBlocks f k n).length → Nat,
      StrictMono g ∧
      (∀ a, f (g a) = some ((chronologicalBlocks f k n).get a)) ∧
      ∀ j, (∃ a, g a = j) ↔ k ≤ j ∧ j < k+n ∧ f j ≠ none :=
  chronologicalBlocks_indexed f k n

end Kk.NonedgeHistory

namespace Kk
open NonedgeHistory

def NativeDescriptorMatches (s0 : ResolvedBareStage 4 (resolvedEvenTail 0))
    (target : Bool → Nat) (k : Nat) (D : DiaryBlock) : Prop :=
  (resolvedFairEventBlock s0 k).length = D.size ∧
  ((resolvedFairEvent s0 k).kind = .code ↔ ∃ b, D.code = some b) ∧
  (∀ b, D.code = some b ↔ k = resolvedFairCodingEvent s0 (target b)) ∧
  ∀ x, resolvedFairEventBoundary s0 k ≤ x →
    x < resolvedFairEventBoundary s0 (k+1) → ∀ b : Bool,
    resolvedFairEventEdge s0 x (resolvedFairEventCodePosition s0 (target b)) =
      if b then D.bits.2 else D.bits.1

/-- A strict auxiliary descriptor has no coding label, including
a code in the past or future whose ordinary column is zero. -/
theorem NativeDescriptorMatches.auxiliary
    (s0 : ResolvedBareStage 4 (resolvedEvenTail 0)) (target : Bool → Nat)
    (k m : Nat) (bits : Bool × Bool)
    (hAux : (resolvedFairEvent s0 k).kind ≠ .code)
    (hLen : (resolvedFairEventBlock s0 k).length = m)
    (hBits : ∀ x, resolvedFairEventBoundary s0 k ≤ x →
      x < resolvedFairEventBoundary s0 (k+1) →
      (resolvedFairEventEdge s0 x (resolvedFairEventCodePosition s0 (target false)),
        resolvedFairEventEdge s0 x (resolvedFairEventCodePosition s0 (target true))) = bits) :
    NativeDescriptorMatches s0 target k ⟨m,none,bits⟩ := by
  refine ⟨hLen,?_,?_,?_⟩
  · simp [hAux]
  · intro b
    constructor
    · intro h
      contradiction
    · intro h
      exact False.elim (hAux (h.symm ▸ (resolvedFairCodingEvent_spec s0 (target b)).1))
  · intro x hx hy b
    have h := hBits x hx hy
    cases b
    · exact congrArg Prod.fst h
    · exact congrArg Prod.snd h

/-- The retained prefix ending at a selected code consists of whole
event intervals, even though the cutoff was specified by a vertex. -/
theorem resolvedFairRetainedPositions_interval_iff
    (s0 : ResolvedBareStage 4 (resolvedEvenTail 0))
    (keep : Nat → Bool) (j x : Nat) :
    x ∈ resolvedFairRetainedPositions s0 keep j ↔
      ∃ k ≤ resolvedFairCodingEvent s0 j, keep k = true ∧
        resolvedFairEventBoundary s0 k ≤ x ∧ x < resolvedFairEventBoundary s0 (k+1) := by
  have hCodeEnd : resolvedFairEventBoundary s0 (resolvedFairCodingEvent s0 j+1) =
      resolvedFairEventCodePosition s0 j+1 := by
    unfold resolvedFairEventCodePosition resolvedFairEventBoundary
    rw [oneGapBatchBoundary_succ]
    have hLen : (resolvedFairEventBlock s0 (resolvedFairCodingEvent s0 j)).length = 1 := by
      change (resolvedFairEvent s0 (resolvedFairCodingEvent s0 j)).block.length = 1
      rw [(resolvedFairCodingEvent_spec s0 j).2]
      rfl
    rw [hLen]
  constructor
  · intro h
    obtain ⟨hx,hKeep⟩ := (resolvedFairRetainedPositions_mem_iff s0 keep j x).mp h
    let k := resolvedFairVertexEventIndex s0 x
    have hK : k ≤ resolvedFairCodingEvent s0 j := by
      have hm := resolvedFairVertexEventIndex_mono s0 hx
      rw [resolvedFairVertexEventIndex_codePosition] at hm
      exact hm
    exact ⟨k,hK,hKeep,resolvedFairEventBoundary_bounds s0 x⟩
  · rintro ⟨k,hk,hKeep,h0,h1⟩
    have hi := resolvedFairEvent_interval_index s0 k x h0 h1
    have hBound : resolvedFairEventBoundary s0 (k+1) ≤
        resolvedFairEventBoundary s0 (resolvedFairCodingEvent s0 j+1) :=
      (oneGapBatchBoundary_strictMono _ (resolvedFairEventBlock_positive s0)).monotone
        (Nat.succ_le_succ hk)
    have hx := h1.trans_le hBound
    rw [hCodeEnd] at hx
    exact (resolvedFairRetainedPositions_mem_iff s0 keep j x).mpr
      ⟨Nat.lt_succ_iff.mp hx,by rw [hi]; exact hKeep⟩

theorem diaryList_get_cast (A B : List DiaryBlock) (h : A = B)
    (a : Fin B.length) :
    A.get (Fin.cast (congrArg List.length h).symm a) = B.get a := by
  subst B
  rfl

/-- The complete retained-word realization follows from a local
descriptor match at every visible event. The only local hypothesis
is literal geometry, not source-code equality or graph equality. -/
theorem nativeNonedge_exists_wordRealization_of_local
    (s0 : ResolvedBareStage 4 (resolvedEvenTail 0)) (hEmpty : s0.old = ∅)
    (i j : Nat) (hij : i < j) (hn : s0.edge (2*i) (2*j) = false)
    (target : Bool → Nat)
    (hLocal : ∀ k ≤ resolvedFairCodingEvent s0 j, ∀ D,
      nativeNonedgeDecodedOccurrence s0 hEmpty i j hij k = some D →
      NativeDescriptorMatches s0 target k D) :
    let word := historyBlocks (nativeNonedgeHistory s0 hEmpty i j hij hn)
    ∃ R : RetainedWordRealization s0 (fun a : Fin word.length => word.get a),
      R.positions = resolvedFairRetainedPositions s0 (resolvedDiaryKeep s0 {i,j}) j ∧
      R.target = target := by
  classical
  dsimp only
  let f := nativeNonedgeDecodedOccurrence s0 hEmpty i j hij
  let n := resolvedFairCodingEvent s0 j+1
  let word := historyBlocks (nativeNonedgeHistory s0 hEmpty i j hij hn)
  obtain ⟨g,hMono,hWord,hRange⟩ := chronologicalBlocks_indexing f 0 n
  have hEq : chronologicalBlocks f 0 n = word :=
    nativeNonedge_decodedWord s0 hEmpty i j hij hn
  have hLen : (chronologicalBlocks f 0 n).length = word.length := congrArg List.length hEq
  let occ : Fin word.length → Nat := fun a => g (Fin.cast hLen.symm a)
  have hInc : StrictMono occ := fun a b h => hMono h
  have hDesc (a : Fin word.length) : f (occ a) = some (word.get a) := by
    have h := hWord (Fin.cast hLen.symm a)
    have hGet : (chronologicalBlocks f 0 n).get (Fin.cast hLen.symm a) = word.get a :=
      diaryList_get_cast _ _ hEq a
    exact h.trans (congrArg some hGet)
  have hOccRange (k : Nat) : (∃ a, occ a = k) ↔
      k ≤ resolvedFairCodingEvent s0 j ∧ f k ≠ none := by
    constructor
    · rintro ⟨a,ha⟩
      have h := (hRange k).mp ⟨Fin.cast hLen.symm a,ha⟩
      exact ⟨Nat.lt_succ_iff.mp (by simpa only [n,Nat.zero_add] using h.2.1),h.2.2⟩
    · intro h
      obtain ⟨a,ha⟩ := (hRange k).mpr
        ⟨Nat.zero_le _,by simpa only [n,Nat.zero_add] using Nat.lt_succ_of_le h.1,h.2⟩
      exact ⟨Fin.cast hLen a,ha⟩
  have hKeep (k : Nat) (hk : k ≤ resolvedFairCodingEvent s0 j) :
      f k ≠ none ↔ resolvedDiaryKeep s0 {i,j} k = true := by
    have h := nativeNonedge_phaseEvent_visible_iff s0 hEmpty i j hij k hk
    change nativeNonedgePhaseEvent s0 hEmpty i j hij k ≠ none ↔ _ at h
    change (nativeNonedgePhaseEvent s0 hEmpty i j hij k).map _ ≠ none ↔ _
    cases he : nativeNonedgePhaseEvent s0 hEmpty i j hij k <;> simp only [he,Option.map_none,Option.map_some] at h ⊢ <;> simpa using h
  have hMatch (a : Fin word.length) : NativeDescriptorMatches s0 target (occ a) (word.get a) :=
    hLocal (occ a) ((hOccRange (occ a)).mp ⟨a,rfl⟩).1 _ (hDesc a)
  let R : RetainedWordRealization s0 (fun a : Fin word.length => word.get a) :=
    { positions := resolvedFairRetainedPositions s0 (resolvedDiaryKeep s0 {i,j}) j
      target := target
      occurrence := occ
      increasing := hInc
      size_eq := fun a => (hMatch a).1
      code_iff := fun a => (hMatch a).2.1
      coding_label := fun a => (hMatch a).2.2.1
      column_eq := fun a => (hMatch a).2.2.2
      complete := by
        intro x
        rw [resolvedFairRetainedPositions_interval_iff]
        constructor
        · rintro ⟨k,hk,hkKeep,h0,h1⟩
          obtain ⟨a,ha⟩ := (hOccRange k).mpr ⟨hk,(hKeep k hk).mpr hkKeep⟩
          exact ⟨a,by rw [ha]; exact h0,by rw [ha]; exact h1⟩
        · rintro ⟨a,h0,h1⟩
          have hk := (hOccRange (occ a)).mp ⟨a,rfl⟩
          exact ⟨occ a,hk.1,(hKeep _ hk.1).mp hk.2,h0,h1⟩ }
  exact ⟨R,rfl,rfl⟩

end Kk
