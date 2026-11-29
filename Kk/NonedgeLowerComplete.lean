import Kk.NonedgeLowerPair
import Mathlib.Tactic

/-!
# Full ordinary nonedge history realization and exact degree

No resolved upper event enumeration is used in the lower construction.
The actual target coding vertices determine the record.
-/

namespace Kk
open HensonOneType NonedgeHistory NonedgeProfileBridge

namespace LowerPhysicalFinishedPair

variable {Esrc Etgt : Nat → Nat → Bool} {e : Nat → Nat}

def SplitAt (R : LowerPhysicalFinishedPair Esrc Etgt e) (s : Nat) : Prop :=
  s < (R.tgt 0).level ∧ s < (R.tgt 1).level ∧
  (∀ k, k < s → (k ∈ (R.tgt 0).neighbours ↔ k ∈ (R.tgt 1).neighbours)) ∧
  s ∉ (R.tgt 0).neighbours ∧ s ∈ (R.tgt 1).neighbours

noncomputable def traceFrom (R : LowerPhysicalFinishedPair Esrc Etgt e)
    (l s : Nat) : List Event :=
  visibleEvents (lowerPhysical_unaryEvent (R.tgt R.first)) l (s-l) ++
    [.split] ++ R.wordFrom (s+1)

/-- The real immediate split prefix certifies the least disagreement
of both eventual coding types, irrespective of which codes first. -/
theorem splitAt_of_post (R : LowerPhysicalFinishedPair Esrc Etgt e)
    (s : Nat) (pre : HensonOneType 4 Etgt)
    (post : Fin 2 → HensonOneType 4 Etgt)
    (hPre : pre.level = s) (hPost : ∀ i, (post i).level = s+1)
    (hExt : ∀ i, pre ≤ post i) (hFinal : ∀ i, post i ≤ R.tgt i)
    (hNeg : s ∉ (post 0).neighbours) (hPos : s ∈ (post 1).neighbours) :
    R.SplitAt s := by
  have hLater (i : Fin 2) : s < (R.tgt i).level := by
    have h := (hFinal i).1
    rw [hPost i] at h
    omega
  refine ⟨hLater 0,hLater 1,?_,?_,?_⟩
  · intro k hk
    have hk' : k < pre.level := by rwa [hPre]
    exact (((hExt 0).trans (hFinal 0)).2 k hk').symm.trans
      (((hExt 1).trans (hFinal 1)).2 k hk')
  · intro h
    exact hNeg (((hFinal 0).2 s (by rw [hPost 0]; omega)).mpr h)
  · exact ((hFinal 1).2 s (by rw [hPost 1]; omega)).mp hPos

theorem splitAt_first_lt (R : LowerPhysicalFinishedPair Esrc Etgt e)
    (s : Nat) (h : R.SplitAt s) : s < (R.tgt R.first).level := by
  have hf : R.first = 0 ∨ R.first = 1 := by
    have hall : ∀ j : Fin 2, j = 0 ∨ j = 1 := by decide
    exact hall R.first
  rcases hf with hf | hf
  · rw [hf]; exact h.1
  · rw [hf]; exact h.2.1

/-- The oriented chronological trace is literally the deterministic
reader on the increasing target coding vertices. -/
theorem traceFrom_zero_eq_reader
    (R : LowerPhysicalFinishedPair Esrc Etgt e) (s : Nat) (h : R.SplitAt s) :
    lowerPhysical_traceWord (R.tgt R.first) (R.tgt (lowerPhysical_other R.first)) =
      R.traceFrom 0 s := by
  have hVec : (![R.tgt 0,R.tgt 1] : Fin 2 → HensonOneType 4 Etgt) = R.tgt := by
    funext i
    fin_cases i <;> rfl
  have hf : R.first = 0 ∨ R.first = 1 := by
    have hall : ∀ j : Fin 2, j = 0 ∨ j = 1 := by decide
    exact hall R.first
  rcases hf with hf | hf
  · rw [hf,lowerPhysical_other_zero,
      lowerPhysical_traceWord_left (R.tgt 0) (R.tgt 1) s
        h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2,hVec]
    simp [traceFrom,wordFrom,hf,lowerPhysical_other_zero,lowerPhysical_codeEvent,
      List.append_assoc]
  · rw [hf,lowerPhysical_other_one,
      lowerPhysical_traceWord_right (R.tgt 1) (R.tgt 0) s
        h.2.1 h.1 (fun k hk => (h.2.2.1 k hk).symm) h.2.2.2.2 h.2.2.2.1,hVec]
    simp [traceFrom,wordFrom,hf,lowerPhysical_other_one,lowerPhysical_codeEvent,
      List.append_assoc]

end LowerPhysicalFinishedPair

/-- A legal split and accepted pair continuation give a finished
pair with the exact real split coordinate and chronological suffix.
The genuine target split can occur strictly before the common
synchronized checkpoint; both intervening intervals are neutral. -/
theorem lowerPhysical_realize_split
    (Esrc Etgt : Nat → Nat → Bool)
    (hSrcAvoid : ∀ bad, bad ∈ hensonForbiddenFamily 4 (by decide) →
      bad.Avoids (normalizedGraphModel Esrc))
    (hDense : OnePointLeftDense Esrc 4)
    (hAvoid : ∀ bad, bad ∈ hensonForbiddenFamily 4 (by decide) →
      bad.Avoids (normalizedGraphModel Etgt))
    (e : Nat → Nat) (he : Function.Injective e)
    (hInduced : ∀ a b, a ≠ b → Esrc a b = Etgt (e a) (e b))
    (es : List Event) (r : Rank)
    (u : HensonOneType 4 Esrc) (v : HensonOneType 4 Etgt)
    (hAccept : Accepts (.pair (splitProfile r)) es)
    (hR : rank u = r.val) (hRank : rank v = rank u)
    (hLarge : RankLargeness.Large rank
      (sourceCodingFibre (E := Esrc) Etgt e v) (rank u) u) :
    ∃ (R : LowerPhysicalFinishedPair Esrc Etgt e) (s : Nat),
      (∀ i, u ≤ R.src i) ∧ (∀ i, v ≤ R.tgt i) ∧
      v.level ≤ s ∧ R.SplitAt s ∧ R.traceFrom v.level s = .split :: es := by
  obtain ⟨H,M,U,V,hCut,hU,hV,hUI,hVI,h0,h1,hUS,hVS,hLex⟩ :=
    lowerPhysical_compatible_ordered_split v.level Esrc Etgt hSrcAvoid hDense
      hAvoid e he hInduced u v r hR hRank hLarge
  obtain ⟨s,hvs,hsH,pre,post,hPreLevel,hPreExt,hPreRank,hPost,hNeg,hPos,hPostAge⟩ :=
    lowerPhysical_target_split_geometry H v V (fun i => (hV i).1)
      (fun i => (hV i).2.1) r (hRank.trans hR) h0 h1 hLex
  obtain ⟨R,hUR,hVR,hWord⟩ :=
    lowerPhysical_realize_pair Esrc Etgt hSrcAvoid hDense hAvoid e he hInduced
      es (splitProfile r) M H U V hAccept
      (fun i => (hU i).1) (fun i => (hV i).1) hUI hVI
      (fun i => (hV i).2.2.1) (fun i => (hV i).2.2.2) hUS hVS
  have hPostR (i : Fin 2) : post i ≤ R.tgt i :=
    (hPost i).2.2.trans (hVR i)
  have hPreR (i : Fin 2) : pre ≤ R.tgt i :=
    (hPost i).2.1.trans (hPostR i)
  have hSplit := R.splitAt_of_post s pre post hPreLevel (fun i => (hPost i).1)
    (fun i => (hPost i).2.1) hPostR hNeg hPos
  have hUnaryEmpty := lowerPhysical_unaryEvents_constant v pre hPreExt
    ((hRank.trans hR).trans hPreRank.symm)
  rw [hPreLevel] at hUnaryEmpty
  have hUnary : visibleEvents (lowerPhysical_unaryEvent (R.tgt R.first))
      v.level (s-v.level) = [] := by
    rw [lowerPhysical_unaryEvents_extension pre (R.tgt R.first) (hPreR R.first)
      v.level (s-v.level) (by rw [hPreLevel]; omega)]
    exact hUnaryEmpty
  have hAgeL : lowerPhysical_readAge V (s+1) = toAge (splitProfile r) :=
    (lowerPhysical_readAge_extension post V (fun i => (hPost i).2.2)
      (s+1) (fun i => by rw [(hPost i).1])).trans hPostAge
  have hAgeR : lowerPhysical_readAge V H = toAge (splitProfile r) := hVS
  have hPairEmpty := lowerPhysical_pairEvents_constant (s+1) H (by omega) V
    (hAgeL.trans hAgeR.symm)
  have hPair : R.wordFrom (s+1) = es := by
    rw [R.wordFrom_join V hVR (s+1) H (by omega) (fun i => (hV i).1),
      hPairEmpty,List.nil_append,hWord]
  refine ⟨R,s,fun i => (hU i).2.trans (hUR i),
    fun i => (hV i).2.1.trans (hVR i),hvs,hSplit,?_⟩
  unfold LowerPhysicalFinishedPair.traceFrom
  rw [hUnary,hPair,List.nil_append] <;> rfl

/-- Realize every accepted before-split continuation. The result
retains both actual coding nodes and the real target split, with
no abstract assumption that the required history is unavoidable. -/
theorem lowerPhysical_realize_beforeSplit
    (Esrc Etgt : Nat → Nat → Bool)
    (hSrcAvoid : ∀ bad, bad ∈ hensonForbiddenFamily 4 (by decide) →
      bad.Avoids (normalizedGraphModel Esrc))
    (hDense : OnePointLeftDense Esrc 4)
    (hAvoid : ∀ bad, bad ∈ hensonForbiddenFamily 4 (by decide) →
      bad.Avoids (normalizedGraphModel Etgt))
    (e : Nat → Nat) (he : Function.Injective e)
    (hInduced : ∀ a b, a ≠ b → Esrc a b = Etgt (e a) (e b))
    (es : List Event) (r : Rank)
    (u : HensonOneType 4 Esrc) (v : HensonOneType 4 Etgt)
    (hAccept : Accepts (.beforeSplit r) es)
    (hR : rank u = r.val) (hRank : rank v = rank u)
    (hLarge : RankLargeness.Large rank
      (sourceCodingFibre (E := Esrc) Etgt e v) (rank u) u) :
    ∃ (R : LowerPhysicalFinishedPair Esrc Etgt e) (s : Nat),
      (∀ i, u ≤ R.src i) ∧ (∀ i, v ≤ R.tgt i) ∧
      v.level ≤ s ∧ R.SplitAt s ∧ R.traceFrom v.level s = es := by
  induction es generalizing r u v with
  | nil => simp [Accepts] at hAccept
  | cons ev es ih =>
      cases ev with
      | lowerOne q =>
          by_cases hs : capacity q+1 = capacity r
          · have hTail : Accepts (.beforeSplit q) es := by
              simpa [Accepts,next,hs] using hAccept
            have hDrop : q.val+1 = r.val := by unfold capacity at hs; omega
            obtain ⟨U,V,hU,hV,_hCut,hUR,hVR,hL,hInterval⟩ :=
              lowerPhysical_compatible_unary_drop v.level Esrc Etgt hAvoid e he hInduced
                u v r q hR hDrop hRank hLarge
            obtain ⟨R,s,hUR',hVR',hVs,hSplit,hWord⟩ :=
              ih q U V hTail hUR hVR hL
            have hLV := hV.1
            have hLen : s-v.level = (V.level-v.level)+(s-V.level) := by omega
            have hIdx : v.level+(V.level-v.level) = V.level := by omega
            have hEarlier : visibleEvents (lowerPhysical_unaryEvent (R.tgt R.first))
                v.level (V.level-v.level) = [.lowerOne q] := by
              rw [lowerPhysical_unaryEvents_extension V (R.tgt R.first) (hVR' R.first)
                v.level (V.level-v.level) (by omega)]
              exact hInterval
            refine ⟨R,s,fun i => hU.trans (hUR' i),fun i => hV.trans (hVR' i),
              hLV.trans hVs,hSplit,?_⟩
            unfold LowerPhysicalFinishedPair.traceFrom at hWord ⊢
            rw [hLen,lowerPhysical_visibleEvents_append,hIdx,hEarlier]
            exact congrArg (List.cons (.lowerOne q)) hWord
          · simp [Accepts,next,hs] at hAccept
      | split =>
          have hTail : Accepts (.pair (splitProfile r)) es := by
            simpa [Accepts,next] using hAccept
          exact lowerPhysical_realize_split Esrc Etgt hSrcAvoid hDense hAvoid
            e he hInduced es r u v hTail hR hRank hLarge
      | lowerPair q => simp [Accepts,next] at hAccept
      | codeLeft => simp [Accepts,next] at hAccept
      | codeRight => simp [Accepts,next] at hAccept
      | codeLast => simp [Accepts,next] at hAccept

/-- Start at genuine rank-two roots. Every accepted history is
read literally from two genuine image coding originals in every
induced embedding into the ordinary enumerated target. -/
theorem lowerPhysical_realize_history
    (Esrc Etgt : Nat → Nat → Bool)
    (hSrcAvoid : ∀ bad, bad ∈ hensonForbiddenFamily 4 (by decide) →
      bad.Avoids (normalizedGraphModel Esrc))
    (hDense : OnePointLeftDense Esrc 4)
    (hAvoid : ∀ bad, bad ∈ hensonForbiddenFamily 4 (by decide) →
      bad.Avoids (normalizedGraphModel Etgt))
    (e : Nat → Nat) (he : Function.Injective e)
    (hInduced : ∀ a b, a ≠ b → Esrc a b = Etgt (e a) (e b))
    (history : History) :
    ∃ R : LowerPhysicalFinishedPair Esrc Etgt e,
      lowerPhysical_traceWord (R.tgt R.first)
        (R.tgt (lowerPhysical_other R.first)) = history.val := by
  let u := root 4 Esrc (by decide)
  let v := root 4 Etgt (by decide)
  have hU : rank u = (2 : Rank).val := root_rank 4 Esrc (by decide)
  have hV : rank v = rank u := (root_rank 4 Etgt (by decide)).trans
    (root_rank 4 Esrc (by decide)).symm
  have hLarge : RankLargeness.Large rank
      (sourceCodingFibre (E := Esrc) Etgt e v) (rank u) u :=
    sourceCodingFibre_root_rank_large 4 (by decide) Esrc Etgt hSrcAvoid hDense e u
  obtain ⟨R,s,_hU,_hV,_hVs,hSplit,hWord⟩ :=
    lowerPhysical_realize_beforeSplit Esrc Etgt hSrcAvoid hDense hAvoid e he hInduced
      history.val 2 u v history.property hU hV hLarge
  have hW : R.traceFrom 0 s = history.val := hWord
  exact ⟨R,(R.traceFrom_zero_eq_reader s hSplit).trans hW⟩

end Kk

namespace Kk.NonedgeBRD
open HensonOneType NonedgeHistory

/-- All 24 histories occur under the SAME deterministic colouring
in every induced self-copy of the explicit left-dense Henson graph. -/
theorem lowerPhysical_historiesOccur_constructed :
    HistoriesOccurInEveryCopy constructedHenson4
      (lowerPhysical_nonedgeRecord constructedHenson4 constructedHenson4_cliqueFree) := by
  classical
  intro f history
  let G := constructedHenson4
  let E := boolAdj G
  have hAvoid : ∀ bad, bad ∈ hensonForbiddenFamily 4 (by decide) →
      bad.Avoids (normalizedGraphModel E) :=
    (normalized_avoidance_iff_cliqueFree G 4 (by decide)).mpr constructedHenson4_cliqueFree
  have hInduced : ∀ a b, a ≠ b → E a b = E (f a) (f b) := by
    intro a b _
    change boolAdj constructedHenson4 a b = boolAdj constructedHenson4 (f a) (f b)
    simp only [boolAdj,f.map_adj_iff]
  obtain ⟨R,hWord⟩ := lowerPhysical_realize_history E E hAvoid
    constructedHenson4_leftDense hAvoid f f.injective hInduced history
  let a := (R.src R.first).level
  let b := (R.src (lowerPhysical_other R.first)).level
  have hab : a < b := R.sourceLt
  have hNonadj : ¬ G.Adj a b := by
    intro h
    have hh : E a b = true := (boolAdj_eq_true G a b).mpr h
    have hz : E a b = false := R.sourceNonedge
    rw [hz] at hh
    contradiction
  let A : NonedgeCopy G := NonedgeCopy.pair a b (ne_of_lt hab) hNonadj
  refine ⟨A,?_⟩
  have hPair : (NonedgeCopy.map f A).val =
      {(R.tgt R.first).level,(R.tgt (lowerPhysical_other R.first)).level} := by
    change ({a,b} : Finset Nat).map f.toEmbedding = _
    rw [R.imageLevel R.first,R.imageLevel (lowerPhysical_other R.first)]
    simp [a,b]
  change lowerPhysical_nonedgeRecord G constructedHenson4_cliqueFree (NonedgeCopy.map f A) = history
  rw [lowerPhysical_nonedgeRecord_of_codes G constructedHenson4_cliqueFree
    (NonedgeCopy.map f A) (R.tgt R.first) (R.tgt (lowerPhysical_other R.first))
    R.targetLt (R.tgtCoding R.first) (R.tgtCoding (lowerPhysical_other R.first)) hPair]
  exact lowerPhysical_historyOfCodes_eq _ _ history hWord

/-- The direct lower bound in ordinary semantics, independent of
the upper theorem and the source-orbit construction. -/
theorem lowerPhysical_unavoidable24_constructed :
    Unavoidable constructedHenson4 24
      (fun A => numberHistory
        (lowerPhysical_nonedgeRecord constructedHenson4 constructedHenson4_cliqueFree A)) :=
  unavoidable24_of_histories_occur constructedHenson4 _
    lowerPhysical_historiesOccur_constructed

/-- EXACT ordinary nonedge big Ramsey degree of the explicit Henson
model, by independently proved upper and lower directions. -/
theorem degreeEq24_constructed_of_successor_diaries : DegreeEq constructedHenson4 24 :=
  degreeEq_of_upper_and_unavoidable constructedHenson4 24
    (degreeLE24_of_successor_diaries constructedHenson4 constructedHenson4_isHenson4)
    _ lowerPhysical_unavoidable24_constructed

theorem degreeEq24_of_successor_diaries (G : SimpleGraph Nat) (hG : IsHenson4 G) :
    DegreeEq G 24 :=
  (nonedgeDegree24Goal_iff_constructed.mpr degreeEq24_constructed_of_successor_diaries) G hG

end Kk.NonedgeBRD
