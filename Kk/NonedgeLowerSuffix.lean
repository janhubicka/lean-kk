import Kk.NonedgeLowerRecord
import Mathlib.Tactic

/-!
# Compose chronological intervals and realize the entire final unary phase

The suffix induction retains the actual selected first source original
as a zero bit at every subsequent source checkpoint. It returns genuine
source and target coding nodes, not merely hypothetical future types.
-/

namespace Kk
open HensonOneType NonedgeHistory NonedgeProfileBridge

theorem lowerPhysical_unaryEvents_join {E : Nat → Nat → Bool}
    (v w : HensonOneType 4 E) (hExt : v ≤ w)
    (l : Nat) (hl : l ≤ v.level) :
    visibleEvents (lowerPhysical_unaryEvent w) l (w.level-l) =
      visibleEvents (lowerPhysical_unaryEvent v) l (v.level-l) ++
      visibleEvents (lowerPhysical_unaryEvent w) v.level (w.level-v.level) := by
  have hVW := hExt.1
  have hLen : w.level-l = (v.level-l)+(w.level-v.level) := by omega
  have hIdx : l+(v.level-l) = v.level := by omega
  calc
    _ = visibleEvents (lowerPhysical_unaryEvent w) l (v.level-l) ++
        visibleEvents (lowerPhysical_unaryEvent w) v.level (w.level-v.level) := by
      rw [hLen,lowerPhysical_visibleEvents_append,hIdx]
    _ = _ := by
      rw [lowerPhysical_unaryEvents_extension v w hExt l (v.level-l) (by omega)]

/-- Join a genuine common-level pair checkpoint to later endpoints
of possibly DIFFERENT coding levels. Both old label indices persist. -/
theorem lowerPhysical_pairEvents_join {E : Nat → Nat → Bool}
    (v w : Fin 2 → HensonOneType 4 E) (hExt : ∀ i, v i ≤ w i)
    (l H c : Nat) (hl : l ≤ H) (hc : H ≤ c)
    (hLevel : ∀ i, (v i).level = H) :
    visibleEvents (lowerPhysical_pairEvent w) l (c-l) =
      visibleEvents (lowerPhysical_pairEvent v) l (H-l) ++
      visibleEvents (lowerPhysical_pairEvent w) H (c-H) := by
  have hLen : c-l = (H-l)+(c-H) := by omega
  have hIdx : l+(H-l) = H := by omega
  calc
    _ = visibleEvents (lowerPhysical_pairEvent w) l (H-l) ++
        visibleEvents (lowerPhysical_pairEvent w) H (c-H) := by
      rw [hLen,lowerPhysical_visibleEvents_append,hIdx]
    _ = _ := by
      rw [lowerPhysical_pairEvents_extension v w hExt l (H-l)
        (fun i => by rw [hLevel i]; omega)]

theorem lowerPhysical_unaryEvents_constant_interval {E : Nat → Nat → Bool}
    (v w : HensonOneType 4 E) (hExt : v ≤ w) (hSame : rank v = rank w)
    (l n : Nat) (hl : v.level ≤ l) (hn : l+n ≤ w.level) :
    visibleEvents (lowerPhysical_unaryEvent w) l n = [] := by
  have hL := prefixRank_eq_of_extension v w hExt
  have hR := prefixRank_eq_of_extension w w (le_refl w)
  have hEach (k : Nat) (hk : v.level ≤ k) (hk' : k ≤ w.level) :
      prefixRank w k = rank w := by
    have hA : prefixRank w k ≤ prefixRank w v.level := prefixRank_antitone w hk
    have hB : prefixRank w w.level ≤ prefixRank w k := prefixRank_antitone w hk'
    rw [hL,hSame] at hA
    rw [hR] at hB
    exact le_antisymm hA hB
  apply lowerPhysical_visibleEvents_none
  intro k hk hlt
  have hEq : lowerPhysical_readRank w k = lowerPhysical_readRank w (k+1) := by
    apply Fin.ext
    exact (hEach k (by omega) (by omega)).trans
      (hEach (k+1) (by omega) (by omega)).symm
  simp [lowerPhysical_unaryEvent,hEq]

/-- The done state accepts no nonempty continuation. -/
theorem lowerPhysical_accepts_done_nil (es : List Event)
    (h : Accepts .done es) : es = [] := by
  cases es with
  | nil => rfl
  | cons ev tail =>
      cases ev <;> simp [Accepts,next] at h

/-- Full after-code phase realization under actual compatible unary
checkpoint hypotheses. The past source vertex is already below the
checkpoint, has zero old bit, and remains a nonedge to the last code.
The entire literal chronological suffix is the specified accepted word. -/
theorem lowerPhysical_realize_afterCode
    (Esrc Etgt : Nat → Nat → Bool)
    (hAvoid : ∀ bad, bad ∈ hensonForbiddenFamily 4 (by decide) →
      bad.Avoids (normalizedGraphModel Etgt))
    (e : Nat → Nat) (he : Function.Injective e)
    (hInduced : ∀ a b, a ≠ b → Esrc a b = Etgt (e a) (e b))
    (past : Nat) (es : List Event) (r : Rank)
    (u : HensonOneType 4 Esrc) (v : HensonOneType 4 Etgt)
    (hAccept : Accepts (.afterCode r) es)
    (hR : rank u = r.val) (hRank : rank v = rank u)
    (hLarge : RankLargeness.Large rank
      (sourceCodingFibre (E := Esrc) Etgt e v) (rank u) u)
    (hPastLt : past < u.level) (hPast : past ∉ u.neighbours) :
    ∃ x : HensonOneType 4 Esrc, ∃ y : HensonOneType 4 Etgt,
      u ≤ x ∧ v ≤ y ∧ IsCodingNode x ∧ IsCodingNode y ∧
      y.level = e x.level ∧ past < x.level ∧ e past < y.level ∧
      Esrc past x.level = false ∧ Etgt (e past) y.level = false ∧ rank y = 0 ∧
      visibleEvents (lowerPhysical_unaryEvent y) v.level (y.level-v.level) ++
        [.codeLast] = es := by
  induction es generalizing r u v with
  | nil => simp [Accepts] at hAccept
  | cons ev es ih =>
      cases ev with
      | lowerOne q =>
          by_cases hs : capacity q+1 = capacity r
          · have hTail : Accepts (.afterCode q) es := by
              simpa [Accepts,next,hs] using hAccept
            have hDrop : q.val+1 = r.val := by unfold capacity at hs; omega
            obtain ⟨U,V,hU,hV,_hCut,hUR,hVR,hL,hWord⟩ :=
              lowerPhysical_compatible_unary_drop v.level Esrc Etgt hAvoid
                e he hInduced u v r q hR hDrop hRank hLarge
            have hPastU : past ∉ U.neighbours :=
              fun hh => hPast (((hU.2 past hPastLt).mpr hh))
            obtain ⟨x,y,hUX,hVY,hXC,hYC,hY,hPastX,hAfter,hEsrc,hEtgt,hYR,hSuffix⟩ :=
              ih q U V hTail hUR hVR hL (hPastLt.trans_le hU.1) hPastU
            refine ⟨x,y,hU.trans hUX,hV.trans hVY,hXC,hYC,hY,hPastX,hAfter,
              hEsrc,hEtgt,hYR,?_⟩
            rw [lowerPhysical_unaryEvents_join V y hVY v.level hV.1,
              hWord,List.append_assoc,hSuffix]
            rfl
          · simp [Accepts,next,hs] at hAccept
      | codeLast =>
          by_cases hs : capacity r = 1
          · have hDone : Accepts .done es := by
              simpa [Accepts,next,hs] using hAccept
            have hNil := lowerPhysical_accepts_done_nil es hDone
            have hZero : rank u = 0 := by unfold capacity at hs; omega
            obtain ⟨x,y,hUX,hVY,hXC,hYC,hY,hAfter,hPastX,hEsrc,hEtgt,hYR,hEmpty⟩ :=
              lowerPhysical_compatible_last_code (e past) Esrc Etgt hAvoid e he hInduced
                u v hZero hRank hLarge past (fun _ => hPast)
            refine ⟨x,y,hUX,hVY,hXC,hYC,hY,hPastX,hAfter,hEsrc,hEtgt,hYR,?_⟩
            rw [hEmpty,hNil]
            rfl
          · simp [Accepts,next,hs] at hAccept
      | lowerPair q => simp [Accepts,next] at hAccept
      | split => simp [Accepts,next] at hAccept
      | codeLeft => simp [Accepts,next] at hAccept
      | codeRight => simp [Accepts,next] at hAccept

/-- The generic genuine strict cover has a changed coordinate, so
the compatible cover construction can be invoked from a legal
pair transition without extra support-choice assumptions. -/
theorem lowerPhysical_pair_cover_changed_support (p q : Bounds)
    (h : Covers q p) : ∃ T : Support, toAge q T < toAge p T := by
  have hc := (covers_iff_ageCover q p).mp h
  by_contra hn
  apply hc.strict
  funext T
  exact le_antisymm (hc.le T) (Nat.le_of_not_gt (fun ht => hn ⟨T,ht⟩))

end Kk
