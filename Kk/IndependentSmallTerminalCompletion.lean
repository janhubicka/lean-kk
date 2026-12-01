import Kk.IndependentSmallTerminalFront
import Kk.IndependentSmallCertificate
import Mathlib.Tactic

/-!
# Backward completion of an accepted independent history

Each live target branch is occupied by a genuine eventual coding
node. The chosen source originals are distinct from the past and
their image is exactly the terminal levels. This is the terminal-set
existence part of the history induction, not yet trace recovery.
-/

namespace Kk
open HensonOneType

namespace IndependentSmall

/-- Literal outgoing edges, retaining the label of each split or code.
This lemma uses the actual machine, not the table of counts. -/
theorem outgoing_cases (s : State) (a : Step) (h : a ∈ outgoing s) :
    0 < s.width ∧
    ((∃ q ∈ covers s.width s.age,
      a = ⟨.cover,⟨s.width,s.remaining,q⟩⟩) ∨
     (s.remaining ≠ 0 ∧ ∃ j : Fin s.width,
      a = ⟨.split j.val,⟨s.width+1,s.remaining-1,splitProfile s.width s.age j.val⟩⟩) ∨
     (∃ j : Fin s.width, codeReady s.width s.age j.val = true ∧
      a = ⟨.code j.val,⟨s.width-1,s.remaining,codeProfile s.width s.age j.val⟩⟩)) := by
  have hm : a ∈ outgoingList s := by simpa only [outgoing,List.mem_toFinset] using h
  have hd : s.width ≠ 0 := by
    intro hz
    simp [outgoingList,hz] at hm
  refine ⟨Nat.pos_of_ne_zero hd,?_⟩
  simp only [outgoingList,if_neg hd,List.mem_append] at hm
  rcases hm with (hc | hs) | hk
  · left
    obtain ⟨q,hq,he⟩ := List.mem_map.mp hc
    exact ⟨q,hq,he.symm⟩
  · right
    left
    by_cases hz : s.remaining = 0
    · simp [hz] at hs
    · rw [if_neg hz] at hs
      obtain ⟨j,hj,he⟩ := List.mem_map.mp hs
      exact ⟨hz,⟨⟨j,List.mem_range.mp hj⟩,he.symm⟩⟩
  · right
    right
    obtain ⟨j,hj,he⟩ := List.mem_map.mp hk
    obtain ⟨hjR,hjC⟩ := List.mem_filter.mp hj
    exact ⟨⟨j,List.mem_range.mp hjR⟩,hjC,he.symm⟩

theorem certificate_successor_present (s : State) (a : Step)
    (hs : s ∈ states tripleCertificate) (ha : a ∈ outgoing s) :
    a.next ∈ states tripleCertificate :=
  ((tripleCertificate_good s hs).2.2 a
    (by simpa only [outgoing,List.mem_toFinset] using ha)).1

theorem encodeAge_readAge (d : Nat) (hd : d ≤ 3) (p : Profile)
    (hp : p.length = 2^d-1) :
    encodeAge d (readAge d p) = p := by
  apply readAge_injective_of_length d hd _ _ (encodeAge_length d _) hp
  exact readAge_encodeAge d hd _

theorem readAge_codeProfile_image (d : Nat) (hd : d+1 ≤ 3)
    (p : Profile) (j : Fin (d+1)) :
    readAge d (codeProfile (d+1) p j.val) =
      fun T => readAge (d+1) p (integerGraphSupportImage (Fin.succAboveEmb j) T) := by
  rw [readAge_codeProfile d hd p j] <;> rfl

end IndependentSmall

/-- Completion of a past-aware checkpoint by actual future terminals.
Both directions of branch coverage are essential for the reader.
The cardinality is that of distinct actual source originals. -/
structure TerminalCompletion {d : Nat}
    {Esrc Etgt : Nat → Nat → Bool} {e : Nat → Nat} {past : Finset Nat}
    (C : IndependentCheckpoint Esrc Etgt e d past) (n : Nat) where
  src : Finset Nat
  tgt : Finset (HensonOneType 4 Etgt)
  disjointPast : Disjoint past src
  independent : independentPast Esrc Etgt e (past ∪ src)
  coding : ∀ x ∈ tgt, IsCodingNode x
  imageLevels : tgt.image (fun x => x.level) = src.image e
  coversFront : TerminalDescends tgt C.tgt
  count : src.card = n

namespace TerminalCompletion

variable {Esrc Etgt : Nat → Nat → Bool} {e : Nat → Nat}

def empty {past : Finset Nat}
    (C : IndependentCheckpoint Esrc Etgt e 0 past) : TerminalCompletion C 0 :=
  { src := ∅
    tgt := ∅
    disjointPast := by simp
    independent := by simpa using C.pastIndependent
    coding := by intro x hx; simp at hx
    imageLevels := by simp
    coversFront := terminalDescends_empty C.tgt
    count := rfl }

/-- Covers and splits compose actual extensions backward along
their surjective parent map. No old branch can disappear. -/
def pullback {d m n : Nat} {past : Finset Nat}
    {D : IndependentCheckpoint Esrc Etgt e m past}
    (R : TerminalCompletion D n)
    (C : IndependentCheckpoint Esrc Etgt e d past)
    (pi : Fin m → Fin d) (hPi : Function.Surjective pi)
    (hExt : ∀ i, C.tgt (pi i) ≤ D.tgt i) : TerminalCompletion C n :=
  { src := R.src, tgt := R.tgt
    disjointPast := R.disjointPast
    independent := R.independent
    coding := R.coding
    imageLevels := R.imageLevels
    coversFront := terminalDescends_map R.tgt C.tgt D.tgt pi hPi hExt R.coversFront
    count := R.count }

/-- Coding adds the true target terminal and its corresponding
source original, not an arbitrary abstract terminal label. -/
noncomputable def addCode {d n : Nat} {past : Finset Nat}
    (C : IndependentCheckpoint Esrc Etgt e (d+1) past)
    (x : HensonOneType 4 Esrc)
    {D : IndependentCheckpoint Esrc Etgt e d (insert x.level past)}
    (R : TerminalCompletion D n)
    (pre : Fin (d+1) → HensonOneType 4 Etgt) (j : Fin (d+1))
    (hFresh : x.level ∉ past)
    (hPre : ∀ i, (pre i).level = e x.level ∧ C.tgt i ≤ pre i)
    (hCode : IsCodingNode (pre j))
    (hExt : ∀ i, pre (Fin.succAboveEmb j i) ≤ D.tgt i) :
    TerminalCompletion C (n+1) := by
  classical
  have hxNot : x.level ∉ R.src :=
    fun h => (Finset.disjoint_left.mp R.disjointPast)
      (Finset.mem_insert_self _ _) h
  have hDisj : Disjoint past (insert x.level R.src) := by
    apply Finset.disjoint_left.mpr
    intro p hp hq
    rcases Finset.mem_insert.mp hq with he | hmem
    · subst p
      exact hFresh hp
    · exact (Finset.disjoint_left.mp R.disjointPast)
        (Finset.mem_insert_of_mem hp) hmem
  have hUnion : past ∪ insert x.level R.src = insert x.level past ∪ R.src := by
    ext p
    simp only [Finset.mem_union,Finset.mem_insert]
    tauto
  have hCoding : ∀ y ∈ insert (pre j) R.tgt, IsCodingNode y := by
    intro y hy
    rcases Finset.mem_insert.mp hy with he | hm
    · subst y
      exact hCode
    · exact R.coding y hm
  have hImage : (insert (pre j) R.tgt).image (fun y => y.level) =
      (insert x.level R.src).image e := by
    rw [Finset.image_insert,Finset.image_insert,R.imageLevels,(hPre j).1]
  have hDesc : TerminalDescends (insert (pre j) R.tgt) C.tgt :=
    terminalDescends_map _ C.tgt pre id (fun i => ⟨i,rfl⟩)
      (fun i => (hPre i).2) (terminalDescends_insert_code R.tgt pre D.tgt j hExt R.coversFront)
  refine { src := insert x.level R.src
           tgt := insert (pre j) R.tgt
           disjointPast := hDisj
           independent := ?_
           coding := hCoding
           imageLevels := hImage
           coversFront := hDesc
           count := ?_ }
  · rw [hUnion]
    exact R.independent
  · rw [Finset.card_insert_of_notMem hxNot,R.count]

/-- At the initial checkpoint the future terminal set already
determines exactly the current front and its complete age. -/
theorem frontAt {d n : Nat} {past : Finset Nat}
    {C : IndependentCheckpoint Esrc Etgt e d past}
    (R : TerminalCompletion C n) :
    terminalFrontAt R.tgt C.mt ⟨d,C.tgt⟩ := by
  have hFilter : R.tgt.filter (fun x => C.mt ≤ x.level) = R.tgt := by
    ext x
    simp only [Finset.mem_filter]
    constructor
    · exact And.left
    · intro hx
      exact ⟨hx,terminalDescends_level R.tgt C.tgt C.mt C.tgtLevel R.coversFront x hx⟩
  change (∀ i, (C.tgt i).level = C.mt) ∧ Function.Injective C.tgt ∧
    IsTargetLexSorted d 4 Etgt C.tgt ∧
    TerminalDescends (R.tgt.filter (fun x => C.mt ≤ x.level)) C.tgt
  rw [hFilter]
  exact ⟨C.tgtLevel,C.tgtInj,C.sorted,R.coversFront⟩

end TerminalCompletion

open IndependentSmall

/-- Every accepted suffix from a genuine compatible checkpoint has
actual terminal descendants occupying all its live branches, with
exactly width+remaining fresh independent source originals.
This induction retains the complete past and the image relation.

The next theorem to prove is the stronger assertion about recovery
of the *whole word* from the terminal set at all intermediate cuts. -/
theorem independentCheckpoint_terminal_completion
    (Esrc Etgt : Nat → Nat → Bool) (e : Nat → Nat)
    (hSrcAvoid : ∀ bad, bad ∈ hensonForbiddenFamily 4 (by decide) →
      bad.Avoids (normalizedGraphModel Esrc))
    (hDense : OnePointLeftDense Esrc 4)
    (hAvoid : ∀ bad, bad ∈ hensonForbiddenFamily 4 (by decide) →
      bad.Avoids (normalizedGraphModel Etgt))
    (he : Function.Injective e)
    (hInduced : ∀ a b, a ≠ b → Esrc a b = Etgt (e a) (e b))
    (es : List Step) :
    ∀ (d remaining : Nat) (p : Profile) (past : Finset Nat)
      (C : IndependentCheckpoint Esrc Etgt e d past),
      (⟨d,remaining,p⟩ : State) ∈ states tripleCertificate →
      Accepts ⟨d,remaining,p⟩ es →
      lowerPhysical_readAge C.src C.ms = readAge d p →
      Nonempty (TerminalCompletion C (d+remaining)) := by
  induction es with
  | nil =>
      intro d remaining p past C hPresent hAccept hProfile
      have h : d = 0 ∧ remaining = 0 := hAccept
      obtain ⟨hd,hr⟩ := h
      subst d
      subst remaining
      exact ⟨TerminalCompletion.empty C⟩
  | cons a es ih =>
      intro d remaining p past C hPresent hAccept hProfile
      let s : State := ⟨d,remaining,p⟩
      have hA : ¬ Terminal s ∧ a ∈ outgoing s ∧ Accepts a.next es := hAccept
      have hNext := certificate_successor_present s a hPresent hA.2.1
      have hLegal := (tripleCertificate_good s hPresent).1
      have hd3 : d ≤ 3 := by
        have h := hLegal.1
        change d+remaining ≤ 3 at h
        omega
      obtain ⟨hd,hCases⟩ := outgoing_cases s a hA.2.1
      change 0 < d at hd
      change
        (∃ q ∈ covers d p, a = ⟨.cover,⟨d,remaining,q⟩⟩) ∨
        (remaining ≠ 0 ∧ ∃ j : Fin d,
          a = ⟨.split j.val,⟨d+1,remaining-1,splitProfile d p j.val⟩⟩) ∨
        (∃ j : Fin d, codeReady d p j.val = true ∧
          a = ⟨.code j.val,⟨d-1,remaining,codeProfile d p j.val⟩⟩) at hCases
      rcases hCases with hCover | hSplit | hCode
      · obtain ⟨q,hq,ha⟩ := hCover
        subst a
        have hqLegal := (tripleCertificate_good _ hNext).1
        have hAge : IsIntegerGraphAge d 4 (readAge d p) := legal_readAge s hLegal
        have hCov : AgeCover (IsIntegerGraphAge d 4) (readAge d q)
            (lowerPhysical_readAge C.src C.ms) := by
          rw [hProfile]
          exact (mem_covers_iff_ageCover d hd3 p q hLegal.2.1 hqLegal.2.1 hAge).mp hq
        obtain ⟨D,c,hExt,hDage,_hcL,_hcR,_hBefore,_hAfter,_hOnly⟩ :=
          independentCheckpoint_cover C hd hSrcAvoid hDense hAvoid he hInduced
            (readAge d q) hCov
        obtain ⟨R⟩ := ih d remaining q past D hNext hA.2.2 hDage
        exact ⟨R.pullback C id (fun i => ⟨i,rfl⟩) (fun i => (hExt i).2)⟩
      · obtain ⟨hr,j,ha⟩ := hSplit
        subst a
        have hWidth : d+1 ≤ 3 := by
          have h := hLegal.1
          change d+remaining ≤ 3 at h
          omega
        obtain ⟨D,c,hExt,hDage,_hcL,_hcR,_hAgree,_hNeg,_hPos,_hBefore,_hAfter⟩ :=
          independentCheckpoint_split C hWidth hSrcAvoid hDense hAvoid he hInduced
            p hProfile j
        obtain ⟨R⟩ := ih (d+1) (remaining-1) (splitProfile d p j.val) past D
          hNext hA.2.2 hDage
        have hPi : Function.Surjective (collapseSort d j) := by
          intro i
          exact ⟨Fin.succAboveEmb (positiveDaughter d j) i,
            (orderedSplit_label_data d hWidth j).2.2.2.1 i⟩
        have hCount : d+1+(remaining-1) = d+remaining := by omega
        rw [← hCount]
        exact ⟨R.pullback C (collapseSort d j) hPi (fun i => (hExt i).2)⟩
      · obtain ⟨j,hReady,ha⟩ := hCode
        subst a
        cases d with
        | zero => omega
        | succ d =>
            have hWidth : d+1 ≤ 3 := hd3
            have hLegalCode : RealCodeReady (d+1)
                (lowerPhysical_readAge C.tgt C.mt) j := by
              rw [← C.sameAge,hProfile]
              exact (codeReady_iff_real (d+1) hWidth p j).mp hReady
            obtain ⟨x,pre,D,_hX,_hFibre,hFresh,_hcL,_hcR,hPre,hPC,_hPI,hExt,
              hDage,_hBefore,_hAfter⟩ :=
              independentCheckpoint_code C hAvoid he hInduced j hLegalCode
            have hNewAge : lowerPhysical_readAge D.src D.ms =
                readAge d (codeProfile (d+1) p j.val) := by
              rw [hDage,hProfile,readAge_codeProfile_image d hWidth p j]
            obtain ⟨R⟩ := ih d remaining (codeProfile (d+1) p j.val)
              (insert x.level past) D hNext hA.2.2 hNewAge
            have hCount : d+remaining+1 = d+1+remaining := by omega
            rw [← hCount]
            exact ⟨TerminalCompletion.addCode C x R pre j hFresh hPre hPC
              (fun i => (hExt i).2)⟩

end Kk
