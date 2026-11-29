import Kk.NonedgeLowerSuffix
import Mathlib.Tactic

/-!
# Complete ordinary pair-phase realization

The final source and target coding vertices retain their split labels;
a separate index records which branch codes first.
-/

namespace Kk
open HensonOneType NonedgeHistory NonedgeProfileBridge

def lowerPhysical_other (j : Fin 2) : Fin 2 := Fin.succAboveEmb j (0 : Fin 1)

theorem lowerPhysical_other_ne : ∀ j, lowerPhysical_other j ≠ j := by decide
theorem lowerPhysical_other_zero : lowerPhysical_other 0 = 1 := by decide
theorem lowerPhysical_other_one : lowerPhysical_other 1 = 0 := by decide

theorem lowerPhysical_two_cases : ∀ i j : Fin 2, i = j ∨ i = lowerPhysical_other j := by
  decide

def lowerPhysical_codeEvent (j : Fin 2) : Event :=
  if j = 0 then .codeLeft else .codeRight

structure LowerPhysicalFinishedPair
    (Esrc Etgt : Nat → Nat → Bool) (e : Nat → Nat) where
  src : Fin 2 → HensonOneType 4 Esrc
  tgt : Fin 2 → HensonOneType 4 Etgt
  first : Fin 2
  srcCoding : ∀ i, IsCodingNode (src i)
  tgtCoding : ∀ i, IsCodingNode (tgt i)
  imageLevel : ∀ i, (tgt i).level = e (src i).level
  sourceLt : (src first).level < (src (lowerPhysical_other first)).level
  targetLt : (tgt first).level < (tgt (lowerPhysical_other first)).level
  sourceNonedge : Esrc (src first).level (src (lowerPhysical_other first)).level = false
  targetNonedge : Etgt (tgt first).level (tgt (lowerPhysical_other first)).level = false

namespace LowerPhysicalFinishedPair
variable {Esrc Etgt : Nat → Nat → Bool} {e : Nat → Nat}

noncomputable def wordFrom (R : LowerPhysicalFinishedPair Esrc Etgt e)
    (l : Nat) : List Event :=
  let c := (R.tgt R.first).level
  let y := R.tgt (lowerPhysical_other R.first)
  visibleEvents (lowerPhysical_pairEvent R.tgt) l (c-l) ++
    [lowerPhysical_codeEvent R.first] ++
    visibleEvents (lowerPhysical_unaryEvent y) (c+1) (y.level-(c+1)) ++ [.codeLast]

theorem wordFrom_join (R : LowerPhysicalFinishedPair Esrc Etgt e)
    (v : Fin 2 → HensonOneType 4 Etgt) (hExt : ∀ i, v i ≤ R.tgt i)
    (l H : Nat) (hl : l ≤ H) (hLevel : ∀ i, (v i).level = H) :
    R.wordFrom l =
      visibleEvents (lowerPhysical_pairEvent v) l (H-l) ++ R.wordFrom H := by
  have hc : H ≤ (R.tgt R.first).level := by
    have h := (hExt R.first).1
    rwa [hLevel R.first] at h
  unfold wordFrom
  dsimp only
  rw [lowerPhysical_pairEvents_join v R.tgt hExt l H _ hl hc hLevel]
  simp only [List.append_assoc]

end LowerPhysicalFinishedPair

/-- A legal first code followed by its entire accepted unary suffix
realizes the actual pair word. The coded and surviving labels are
never exchanged independently of the source/target data. -/
theorem lowerPhysical_realize_pairCode
    (ms mt : Nat) (Esrc Etgt : Nat → Nat → Bool)
    (hAvoid : ∀ bad, bad ∈ hensonForbiddenFamily 4 (by decide) →
      bad.Avoids (normalizedGraphModel Etgt))
    (e : Nat → Nat) (he : Function.Injective e)
    (hInduced : ∀ a b, a ≠ b → Esrc a b = Etgt (e a) (e b))
    (u : Fin 2 → HensonOneType 4 Esrc) (v : Fin 2 → HensonOneType 4 Etgt)
    (hu : ∀ i, (u i).level = ms) (hv : ∀ i, (v i).level = mt)
    (hui : Function.Injective u) (hvi : Function.Injective v)
    (hRank : ∀ i, rank (v i) = rank (u i))
    (hLarge : ∀ i, RankLargeness.Large rank
      (sourceCodingFibre (E := Esrc) Etgt e (v i)) (rank (u i)) (u i))
    (p : Bounds) (hUS : trackFPhysicalFrontCanonicalAge 2 4 ms Esrc u = toAge p)
    (hVS : trackFPhysicalFrontCanonicalAge 2 4 mt Etgt v = toAge p)
    (j : Fin 2) (hCode : lowerPhysical_pairCodeReady p j)
    (es : List Event) (hTail : Accepts (.afterCode (lowerPhysical_survivorRank p j)) es) :
    ∃ R : LowerPhysicalFinishedPair Esrc Etgt e,
      (∀ i, u i ≤ R.src i) ∧ (∀ i, v i ≤ R.tgt i) ∧
      R.wordFrom mt = lowerPhysical_codeEvent j :: es := by
  classical
  obtain ⟨x,w,t,pre,hX,hF,hXR,hCut,hUW,hVT,hPastLt,hPast,hCL,hTZ,hWR,hTR,hL,
    hP,hPI,hPC,hPL,hPA⟩ :=
    lowerPhysical_compatible_pair_code ms mt mt Esrc Etgt hAvoid e he hInduced
      u v hu hv hui hvi hRank hLarge p hUS hVS j hCode
  obtain ⟨z,y,hWZ,hTY,hZC,hYC,hY,hXZ,hCY,hNEsrc,hNEtgt,hYR,hSuffix⟩ :=
    lowerPhysical_realize_afterCode Esrc Etgt hAvoid e he hInduced x.level es
      (lowerPhysical_survivorRank p j) w t hTail hWR hTR hL hPastLt hPast
  let a := pre j
  let X : Fin 2 → HensonOneType 4 Esrc := fun i => if i = j then x else z
  let Y : Fin 2 → HensonOneType 4 Etgt := fun i => if i = j then a else y
  have hXj : X j = x := by simp [X]
  have hXo : X (lowerPhysical_other j) = z := by simp [X,lowerPhysical_other_ne]
  have hYj : Y j = a := by simp [Y]
  have hYo : Y (lowerPhysical_other j) = y := by simp [Y,lowerPhysical_other_ne]
  have ha : a.level = e x.level := (hP j).1
  have hUX (i : Fin 2) : u i ≤ X i := by
    rcases lowerPhysical_two_cases i j with rfl | rfl
    · rw [hXj]; exact hX
    · rw [hXo]; exact hUW.trans hWZ
  have hPY (i : Fin 2) : pre i ≤ Y i := by
    rcases lowerPhysical_two_cases i j with rfl | rfl
    · rw [hYj]; exact le_refl _
    · rw [hYo]; exact hPL.trans hTY
  have hVY (i : Fin 2) : v i ≤ Y i := (hP i).2.trans (hPY i)
  let R : LowerPhysicalFinishedPair Esrc Etgt e :=
    { src := X, tgt := Y, first := j
      srcCoding := by
        intro i
        rcases lowerPhysical_two_cases i j with rfl | rfl
        · rw [hXj]; exact hF.1
        · rw [hXo]; exact hZC
      tgtCoding := by
        intro i
        rcases lowerPhysical_two_cases i j with rfl | rfl
        · rw [hYj]; exact hPC
        · rw [hYo]; exact hYC
      imageLevel := by
        intro i
        rcases lowerPhysical_two_cases i j with rfl | rfl
        · rw [hXj,hYj]; exact ha
        · rw [hXo,hYo]; exact hY
      sourceLt := by rw [hXj,hXo]; exact hXZ
      targetLt := by rw [hYj,hYo,ha]; exact hCY
      sourceNonedge := by rw [hXj,hXo]; exact hNEsrc
      targetNonedge := by rw [hYj,hYo,ha]; exact hNEtgt }
  have hC : mt ≤ e x.level := hCut.le
  have hAgeL : lowerPhysical_readAge pre mt = toAge p :=
    (lowerPhysical_readAge_extension v pre (fun i => (hP i).2) mt
      (fun i => by rw [hv i])).trans hVS
  have hAgeR : lowerPhysical_readAge pre (e x.level) = toAge p := hPA
  have hEmpty := lowerPhysical_pairEvents_constant mt (e x.level) hC pre
    (hAgeL.trans hAgeR.symm)
  have hPair : visibleEvents (lowerPhysical_pairEvent Y) mt (e x.level-mt) = [] := by
    rw [lowerPhysical_pairEvents_extension pre Y hPY mt (e x.level-mt)
      (fun i => by rw [(hP i).1]; omega)]
    exact hEmpty
  have hSurv := lowerPhysical_singleton_rank 2 (e x.level) Etgt pre
    (fun i => (hP i).1) (lowerPhysical_other j)
  have hCap : toAge p (trackFSingletonSupport 2 4 (lowerPhysical_other j) (by decide)) =
      capacity (lowerPhysical_survivorRank p j) :=
    lowerPhysical_pairCode_survivor p j
  rw [hPA,hCap] at hSurv
  have hSame : rank (pre (lowerPhysical_other j)) = rank t := by
    unfold capacity at hSurv
    omega
  have hPreLevel : (pre (lowerPhysical_other j)).level = e x.level := (hP _).1
  have hL : e x.level+1 ≤ t.level := by omega
  have hZeroWord : visibleEvents (lowerPhysical_unaryEvent t)
      (e x.level+1) (t.level-(e x.level+1)) = [] :=
    lowerPhysical_unaryEvents_constant_interval (pre (lowerPhysical_other j)) t
      hPL hSame _ _ (by omega) (by omega)
  have hWord : visibleEvents (lowerPhysical_unaryEvent y)
      (e x.level+1) (y.level-(e x.level+1)) ++ [.codeLast] = es := by
    rw [lowerPhysical_unaryEvents_join t y hTY _ hL,hZeroWord,List.nil_append]
    exact hSuffix
  refine ⟨R,hUX,hVY,?_⟩
  have hA : R.tgt R.first = a := hYj
  have hB : R.tgt (lowerPhysical_other R.first) = y := hYo
  unfold LowerPhysicalFinishedPair.wordFrom
  dsimp only
  rw [hA,hB,ha]
  change visibleEvents (lowerPhysical_pairEvent Y) mt (e x.level-mt) ++
    [lowerPhysical_codeEvent j] ++
    visibleEvents (lowerPhysical_unaryEvent y) (e x.level+1) (y.level-(e x.level+1)) ++
    [.codeLast] = _
  rw [hPair,List.nil_append,List.append_assoc,hWord]
  rfl

/-- Complete pair-phase induction for every accepted continuation,
using only actual compatible fronts, not a supplied realization. -/
theorem lowerPhysical_realize_pair
    (Esrc Etgt : Nat → Nat → Bool)
    (hSrcAvoid : ∀ bad, bad ∈ hensonForbiddenFamily 4 (by decide) →
      bad.Avoids (normalizedGraphModel Esrc))
    (hDense : OnePointLeftDense Esrc 4)
    (hAvoid : ∀ bad, bad ∈ hensonForbiddenFamily 4 (by decide) →
      bad.Avoids (normalizedGraphModel Etgt))
    (e : Nat → Nat) (he : Function.Injective e)
    (hInduced : ∀ a b, a ≠ b → Esrc a b = Etgt (e a) (e b))
    (es : List Event) (p : Bounds) (ms mt : Nat)
    (u : Fin 2 → HensonOneType 4 Esrc) (v : Fin 2 → HensonOneType 4 Etgt)
    (hAccept : Accepts (.pair p) es)
    (hu : ∀ i, (u i).level = ms) (hv : ∀ i, (v i).level = mt)
    (hui : Function.Injective u) (hvi : Function.Injective v)
    (hRank : ∀ i, rank (v i) = rank (u i))
    (hLarge : ∀ i, RankLargeness.Large rank
      (sourceCodingFibre (E := Esrc) Etgt e (v i)) (rank (u i)) (u i))
    (hUS : trackFPhysicalFrontCanonicalAge 2 4 ms Esrc u = toAge p)
    (hVS : trackFPhysicalFrontCanonicalAge 2 4 mt Etgt v = toAge p) :
    ∃ R : LowerPhysicalFinishedPair Esrc Etgt e,
      (∀ i, u i ≤ R.src i) ∧ (∀ i, v i ≤ R.tgt i) ∧ R.wordFrom mt = es := by
  induction es generalizing p ms mt u v with
  | nil => simp [Accepts] at hAccept
  | cons ev es ih =>
      cases ev with
      | lowerPair q =>
          by_cases hc : Covers q p
          · have hTail : Accepts (.pair q) es := by
              simpa [Accepts,next,hc] using hAccept
            obtain ⟨T,hChanged⟩ := lowerPhysical_pair_cover_changed_support p q hc
            obtain ⟨H,M,U,V,hCut,hU,hV,hUI,hVI,hUS',hVS'⟩ :=
              lowerPhysical_compatible_cover 2 ms mt (by decide) Esrc Etgt
                hSrcAvoid hDense hAvoid e he hInduced u v hu hui hRank hLarge
                T (toAge q) (toAge p) ((covers_iff_ageCover q p).mp hc) hUS hChanged
            obtain ⟨R,hUR,hVR,hWord⟩ := ih q M H U V hTail
              (fun i => (hU i).1) (fun i => (hV i).1) hUI hVI
              (fun i => (hV i).2.2.1) (fun i => (hV i).2.2.2) hUS' hVS'
            have hInterval := lowerPhysical_pairEvents_cover mt H hCut v V hv
              (fun i => (hV i).2.1) p q hc hVS hVS'
            refine ⟨R,fun i => (hU i).2.trans (hUR i),
              fun i => (hV i).2.1.trans (hVR i),?_⟩
            rw [R.wordFrom_join V hVR mt H hCut (fun i => (hV i).1),hInterval,hWord]
            rfl
          · simp [Accepts,next,hc] at hAccept
      | codeLeft =>
          by_cases hCode : IsProfile p ∧ leftCapacity p = 1 ∧
              jointCapacity p = rightCapacity p
          · have hReady : lowerPhysical_pairCodeReady p 0 := by
              simpa [lowerPhysical_pairCodeReady] using hCode
            have hTail : Accepts (.afterCode (lowerPhysical_survivorRank p 0)) es := by
              simpa [Accepts,next,hCode,lowerPhysical_survivorRank] using hAccept
            simpa [lowerPhysical_codeEvent] using
              (lowerPhysical_realize_pairCode ms mt Esrc Etgt hAvoid e he hInduced
                u v hu hv hui hvi hRank hLarge p hUS hVS 0 hReady es hTail)
          · simp [Accepts,next,hCode] at hAccept
      | codeRight =>
          by_cases hCode : IsProfile p ∧ rightCapacity p = 1 ∧
              jointCapacity p = leftCapacity p
          · have hReady : lowerPhysical_pairCodeReady p 1 := by
              simpa [lowerPhysical_pairCodeReady] using hCode
            have hTail : Accepts (.afterCode (lowerPhysical_survivorRank p 1)) es := by
              simpa [Accepts,next,hCode,lowerPhysical_survivorRank] using hAccept
            simpa [lowerPhysical_codeEvent] using
              (lowerPhysical_realize_pairCode ms mt Esrc Etgt hAvoid e he hInduced
                u v hu hv hui hvi hRank hLarge p hUS hVS 1 hReady es hTail)
          · simp [Accepts,next,hCode] at hAccept
      | lowerOne q => simp [Accepts,next] at hAccept
      | split => simp [Accepts,next] at hAccept
      | codeLast => simp [Accepts,next] at hAccept

end Kk
