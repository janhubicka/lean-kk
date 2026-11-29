import Kk.NonedgeLowerSplit
import Kk.TrackFPhysicalSurvivorDeletion
import Kk.TrackFFullActualZeroCodeAgeStep
import Mathlib.Tactic

/-!
# Actual target orientation and chronological checkpoint intervals

Both source and target are reindexed together. All chronological
ages are computed from restrictions of real endpoint types.
-/

namespace Kk
open HensonOneType NonedgeHistory NonedgeProfileBridge

def lowerPhysical_swap : Fin 2 ↪ Fin 2 :=
  (Equiv.swap (0 : Fin 2) 1).toEmbedding

theorem lowerPhysical_swap_zero : lowerPhysical_swap 0 = 1 := by decide
theorem lowerPhysical_swap_one : lowerPhysical_swap 1 = 0 := by decide

theorem lowerPhysical_split_swap_invariant :
    ∀ (r : Rank), r.val ≤ 1 → ∀ T : Support,
      toAge (splitProfile r) (trackFMapSupport lowerPhysical_swap T) =
        toAge (splitProfile r) T := by
  decide

theorem lowerPhysical_swap_split_age
    (m : Nat) (E : Nat → Nat → Bool) (u : Fin 2 → HensonOneType 4 E)
    (r : Rank) (hr : r.val ≤ 1)
    (hAge : trackFPhysicalFrontCanonicalAge 2 4 m E u = toAge (splitProfile r)) :
    trackFPhysicalFrontCanonicalAge 2 4 m E (fun i => u (lowerPhysical_swap i)) =
      toAge (splitProfile r) := by
  funext T
  have h := trackFActualFront_canonical_reindex lowerPhysical_swap (by decide : 0 < 4)
    m E u T
  change trackFPhysicalFrontCanonicalAge 2 4 m E (fun i => u (lowerPhysical_swap i)) T =
    trackFPhysicalFrontCanonicalAge 2 4 m E u (trackFMapSupport lowerPhysical_swap T) at h
  rw [h,hAge]
  exact lowerPhysical_split_swap_invariant r hr T

/-- The actual target order, not the arbitrary source labels,
determines which branch is called left. Reindex both fronts. -/
theorem lowerPhysical_compatible_ordered_split
    (cutoff : Nat) (Esrc Etgt : Nat → Nat → Bool)
    (hSrcAvoid : ∀ bad, bad ∈ hensonForbiddenFamily 4 (by decide) →
      bad.Avoids (normalizedGraphModel Esrc))
    (hDense : OnePointLeftDense Esrc 4)
    (hAvoid : ∀ bad, bad ∈ hensonForbiddenFamily 4 (by decide) →
      bad.Avoids (normalizedGraphModel Etgt))
    (e : Nat → Nat) (he : Function.Injective e)
    (hInduced : ∀ a b, a ≠ b → Esrc a b = Etgt (e a) (e b))
    (u : HensonOneType 4 Esrc) (v : HensonOneType 4 Etgt) (r : Rank)
    (hR : rank u = r.val) (hRank : rank v = rank u)
    (hLarge : RankLargeness.Large rank
      (sourceCodingFibre (E := Esrc) Etgt e v) (rank u) u) :
    ∃ H M : Nat, ∃ U : Fin 2 → HensonOneType 4 Esrc,
      ∃ V : Fin 2 → HensonOneType 4 Etgt,
      cutoff ≤ H ∧
      (∀ i, (U i).level = M ∧ u ≤ U i) ∧
      (∀ i, (V i).level = H ∧ v ≤ V i ∧ rank (V i) = rank (U i) ∧
        RankLargeness.Large rank (sourceCodingFibre (E := Esrc) Etgt e (V i))
          (rank (U i)) (U i)) ∧
      Function.Injective U ∧ Function.Injective V ∧
      rank (V 0) = r.val ∧ rank (V 1) = min r.val 1 ∧
      trackFPhysicalFrontCanonicalAge 2 4 M Esrc U = toAge (splitProfile r) ∧
      trackFPhysicalFrontCanonicalAge 2 4 H Etgt V = toAge (splitProfile r) ∧
      lexBefore (V 0) (V 1) := by
  obtain ⟨H,M,U,V,hCut,hU,hV,hUI,hVI,h0,h1,hUS,hVS⟩ :=
    lowerPhysical_compatible_split cutoff Esrc Etgt hSrcAvoid hDense hAvoid e he
      hInduced u v r hR hRank hLarge
  have hNe : V 0 ≠ V 1 := fun h => (by decide : (0 : Fin 2) ≠ 1) (hVI h)
  rcases lowerPhysical_lex_or_reverse (V 0) (V 1)
    ((hV 0).1.trans (hV 1).1.symm) hNe with hLex | hRev
  · exact ⟨H,M,U,V,hCut,hU,hV,hUI,hVI,h0,h1,hUS,hVS,hLex⟩
  · have hLow : r.val ≤ 1 := by
      by_contra hn
      have hTwo : rank (V 0) = 2 := by have hh := r.isLt; omega
      exact lowerPhysical_rank_two_not_lex_later (V 1) (V 0) hTwo hRev
    let U' : Fin 2 → HensonOneType 4 Esrc := fun i => U (lowerPhysical_swap i)
    let V' : Fin 2 → HensonOneType 4 Etgt := fun i => V (lowerPhysical_swap i)
    refine ⟨H,M,U',V',hCut,fun i => hU _,fun i => hV _,
      hUI.comp lowerPhysical_swap.injective,hVI.comp lowerPhysical_swap.injective,
      ?_,?_,lowerPhysical_swap_split_age M Esrc U r hLow hUS,
      lowerPhysical_swap_split_age H Etgt V r hLow hVS,?_⟩
    · change rank (V (lowerPhysical_swap 0)) = r.val
      rw [lowerPhysical_swap_zero,h1,Nat.min_eq_left hLow]
    · change rank (V (lowerPhysical_swap 1)) = min r.val 1
      rw [lowerPhysical_swap_one,h0,Nat.min_eq_left hLow]
    · change lexBefore (V (lowerPhysical_swap 0)) (V (lowerPhysical_swap 1))
      rw [lowerPhysical_swap_zero,lowerPhysical_swap_one]
      exact hRev

/-- A true chronological prefix front, clipped only outside
the actual domain of the common-level endpoint. -/
def lowerPhysical_prefixFront {d : Nat} {E : Nat → Nat → Bool}
    (H : Nat) (w : Fin d → HensonOneType 4 E)
    (hLevel : ∀ i, (w i).level = H) (k : Nat) : Fin d → HensonOneType 4 E :=
  fun i => restrictPrefix (w i) (min k H) (by rw [hLevel i]; exact min_le_right _ _)

noncomputable def lowerPhysical_prefixAge {d : Nat} {E : Nat → Nat → Bool}
    (H : Nat) (w : Fin d → HensonOneType 4 E)
    (hLevel : ∀ i, (w i).level = H) (k : Nat) : IntegerGraphSupport d 4 → Nat :=
  trackFPhysicalFrontCanonicalAge d 4 (min k H) E (lowerPhysical_prefixFront H w hLevel k)

theorem lowerPhysical_prefixAge_is_age {d : Nat} {E : Nat → Nat → Bool}
    (H : Nat) (w : Fin d → HensonOneType 4 E)
    (hLevel : ∀ i, (w i).level = H) (k : Nat) :
    IsIntegerGraphAge d 4 (lowerPhysical_prefixAge H w hLevel k) :=
  trackFActualFront_canonical_is_integer_graph_age d 4 (min k H) (by decide)
    E (lowerPhysical_prefixFront H w hLevel k) (fun _ => rfl)

theorem lowerPhysical_prefixAge_antitone {d : Nat} {E : Nat → Nat → Bool}
    (H : Nat) (w : Fin d → HensonOneType 4 E)
    (hLevel : ∀ i, (w i).level = H) (j k : Nat) (hjk : j ≤ k) :
    AgeLe (lowerPhysical_prefixAge H w hLevel k)
      (lowerPhysical_prefixAge H w hLevel j) := by
  have hmin : min j H ≤ min k H := min_le_min_right H hjk
  have hExt (i : Fin d) :
      lowerPhysical_prefixFront H w hLevel j i ≤ lowerPhysical_prefixFront H w hLevel k i := by
    exact le_restrictPrefix_of_le _ (w i)
      (restrictPrefix_le _ _ _) (min k H) hmin
      (by rw [hLevel i]; exact min_le_right _ _)
  exact trackFActualFront_canonical_antitone_of_extension d 4 _ _ E hmin
    _ _ (fun _ => rfl) (fun _ => rfl) hExt

/-- An actual extending checkpoint is precisely the restriction at
its old level, including negative bits; no raw-table equality premise. -/
theorem lowerPhysical_prefixFront_eq_of_extension {d : Nat} {E : Nat → Nat → Bool}
    (l H : Nat) (hl : l ≤ H) (u w : Fin d → HensonOneType 4 E)
    (hu : ∀ i, (u i).level = l) (hw : ∀ i, (w i).level = H)
    (hExt : ∀ i, u i ≤ w i) :
    lowerPhysical_prefixFront H w hw l = u := by
  funext i
  apply eq_of_level_neighbours
  · change min l H = (u i).level
    rw [min_eq_left hl,hu i]
  · ext x
    change (x ∈ (w i).neighbours.filter (fun y => y < min l H)) ↔ x ∈ (u i).neighbours
    rw [Finset.mem_filter,min_eq_left hl]
    constructor
    · rintro ⟨hx,hxl⟩
      exact ((hExt i).2 x (by rwa [hu i])).mpr hx
    · intro hx
      exact ⟨((hExt i).2 x ((u i).below x hx)).mp hx,
        by simpa only [hu i] using (u i).below x hx⟩

theorem lowerPhysical_prefixAge_eq_of_extension {d : Nat} {E : Nat → Nat → Bool}
    (l H : Nat) (hl : l ≤ H) (u w : Fin d → HensonOneType 4 E)
    (hu : ∀ i, (u i).level = l) (hw : ∀ i, (w i).level = H)
    (hExt : ∀ i, u i ≤ w i) :
    lowerPhysical_prefixAge H w hw l = trackFPhysicalFrontCanonicalAge d 4 l E u := by
  unfold lowerPhysical_prefixAge
  rw [lowerPhysical_prefixFront_eq_of_extension l H hl u w hu hw hExt,min_eq_left hl]

/-- Equal full endpoint ages imply constancy along the actual
chronology, with no hidden change in the mixed supports. -/
theorem lowerPhysical_prefixAge_constant {d : Nat} {E : Nat → Nat → Bool}
    (l H : Nat) (hl : l ≤ H) (u w : Fin d → HensonOneType 4 E)
    (hu : ∀ i, (u i).level = l) (hw : ∀ i, (w i).level = H)
    (hExt : ∀ i, u i ≤ w i)
    (hSame : trackFPhysicalFrontCanonicalAge d 4 l E u =
      trackFPhysicalFrontCanonicalAge d 4 H E w)
    (k : Nat) (hkl : l ≤ k) (hkH : k ≤ H) :
    lowerPhysical_prefixAge H w hw k = trackFPhysicalFrontCanonicalAge d 4 l E u := by
  have hL := lowerPhysical_prefixAge_eq_of_extension l H hl u w hu hw hExt
  have hR := lowerPhysical_prefixAge_eq_of_extension H H le_rfl w w hw hw (fun _ => le_rfl)
  have hA := lowerPhysical_prefixAge_antitone H w hw l k hkl
  have hB := lowerPhysical_prefixAge_antitone H w hw k H hkH
  rw [hL] at hA
  rw [hR,← hSame] at hB
  funext T
  exact le_antisymm (hA T) (hB T)

/-- The abstract cover threshold is now a theorem about the
genuine old-to-new target prefixes and their complete actual ages. -/
theorem lowerPhysical_prefixAge_cover {d : Nat} {E : Nat → Nat → Bool}
    (l H : Nat) (hl : l ≤ H) (u w : Fin d → HensonOneType 4 E)
    (hu : ∀ i, (u i).level = l) (hw : ∀ i, (w i).level = H)
    (hExt : ∀ i, u i ≤ w i)
    (lower upper : IntegerGraphSupport d 4 → Nat)
    (hCover : AgeCover (IsIntegerGraphAge d 4) lower upper)
    (hLeft : trackFPhysicalFrontCanonicalAge d 4 l E u = upper)
    (hRight : trackFPhysicalFrontCanonicalAge d 4 H E w = lower) :
    ∃ c : Nat, l ≤ c ∧ c < H ∧
      lowerPhysical_prefixAge H w hw c = upper ∧
      lowerPhysical_prefixAge H w hw (c+1) = lower ∧
      ∀ k, l ≤ k → k < H →
        (lowerPhysical_prefixAge H w hw (k+1) ≠ lowerPhysical_prefixAge H w hw k ↔ k = c) := by
  apply ageCover_antitone_one_strict_change lower upper hCover hCover.strict
    (lowerPhysical_prefixAge H w hw) l H hl
  · intro k _ _
    exact lowerPhysical_prefixAge_is_age H w hw k
  · intro j k _ hjk _
    exact lowerPhysical_prefixAge_antitone H w hw j k hjk
  · exact (lowerPhysical_prefixAge_eq_of_extension l H hl u w hu hw hExt).trans hLeft
  · exact (lowerPhysical_prefixAge_eq_of_extension H H le_rfl w w hw hw
      (fun _ => le_rfl)).trans hRight

/-- The finite code predicate is exactly the legal pair-code
test of the history machine. -/
def lowerPhysical_pairCodeReady (p : Bounds) (j : Fin 2) : Prop :=
  IsProfile p ∧
    if j = 0 then leftCapacity p = 1 ∧ jointCapacity p = rightCapacity p
    else rightCapacity p = 1 ∧ jointCapacity p = leftCapacity p

instance (p : Bounds) (j : Fin 2) : Decidable (lowerPhysical_pairCodeReady p j) := by
  unfold lowerPhysical_pairCodeReady
  infer_instance

theorem lowerPhysical_pairCodeReady_left (p : Bounds) (r : Rank)
    (h : next (.pair p) .codeLeft = some (.afterCode r)) :
    lowerPhysical_pairCodeReady p 0 ∧ r = p.2.1 := by
  unfold next at h
  split at h
  · rename_i hp
    have he := Option.some.inj h
    cases he
    exact ⟨by simpa [lowerPhysical_pairCodeReady] using hp,rfl⟩
  · contradiction

theorem lowerPhysical_pairCodeReady_right (p : Bounds) (r : Rank)
    (h : next (.pair p) .codeRight = some (.afterCode r)) :
    lowerPhysical_pairCodeReady p 1 ∧ r = p.1 := by
  unfold next at h
  split at h
  · rename_i hp
    have he := Option.some.inj h
    cases he
    exact ⟨by simpa [lowerPhysical_pairCodeReady] using hp,rfl⟩
  · contradiction

/-- The entire legal erasure equation follows from the finite
code predicate, not an extra premise about the mixed support. -/
theorem lowerPhysical_pairCode_erasure :
    ∀ (p : Bounds) (j : Fin 2), lowerPhysical_pairCodeReady p j →
      ∀ T : Support, j ∈ T.1 → ∀ S : Support, S.1 = T.1.erase j →
        toAge p T = toAge p S := by
  decide

theorem lowerPhysical_pairCode_singleton :
    ∀ (p : Bounds) (j : Fin 2), lowerPhysical_pairCodeReady p j →
      toAge p (trackFSingletonSupport 2 4 j (by decide)) = 1 := by
  decide

def lowerPhysical_survivorRank (p : Bounds) (j : Fin 2) : Rank :=
  if j = 0 then p.2.1 else p.1

theorem lowerPhysical_pairCode_survivor :
    ∀ (p : Bounds) (j : Fin 2),
      toAge p (trackFSingletonSupport 2 4 (Fin.succAboveEmb j (0 : Fin 1)) (by decide)) =
        capacity (lowerPhysical_survivorRank p j) := by
  decide

/-- Apply the actual independent code theorem to a legal machine
event. The new survivor has the right rank, real zero bits at the
selected code, and all actual rank-large fibre data. -/
theorem lowerPhysical_compatible_pair_code
    (ms mt cutoff : Nat) (Esrc Etgt : Nat → Nat → Bool)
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
    (j : Fin 2) (hCode : lowerPhysical_pairCodeReady p j) :
    ∃ x : HensonOneType 4 Esrc,
      ∃ w : HensonOneType 4 Esrc, ∃ t : HensonOneType 4 Etgt,
      ∃ pre : Fin 2 → HensonOneType 4 Etgt,
      u j ≤ x ∧ x ∈ sourceCodingFibre (E := Esrc) Etgt e (v j) ∧
      rank x = 0 ∧ cutoff < e x.level ∧
      u (Fin.succAboveEmb j (0 : Fin 1)) ≤ w ∧
      v (Fin.succAboveEmb j (0 : Fin 1)) ≤ t ∧
      x.level < w.level ∧ x.level ∉ w.neighbours ∧
      e x.level < t.level ∧ e x.level ∉ t.neighbours ∧
      rank w = (lowerPhysical_survivorRank p j).val ∧ rank t = rank w ∧
      RankLargeness.Large rank (sourceCodingFibre (E := Esrc) Etgt e t) (rank w) w ∧
      (∀ i, (pre i).level = e x.level ∧ v i ≤ pre i) ∧
      Function.Injective pre ∧ IsCodingNode (pre j) ∧
      pre (Fin.succAboveEmb j (0 : Fin 1)) ≤ t ∧
      trackFPhysicalFrontCanonicalAge 2 4 (e x.level) Etgt pre = toAge p := by
  have hS := lowerPhysical_singleton_rank 2 ms Esrc u hu j
  rw [hUS,lowerPhysical_pairCode_singleton p j hCode] at hS
  have hZero : rank (u j) = 0 := by omega
  have hLegal (T : Support) (hj : j ∈ T.1) (S : Support)
      (hs : S.1 = T.1.erase j) :
      trackFPhysicalFrontCanonicalAge 2 4 mt Etgt v T =
        trackFPhysicalFrontCanonicalAge 2 4 mt Etgt v S := by
    rw [hVS]
    exact lowerPhysical_pairCode_erasure p j hCode T hj S hs
  obtain ⟨x,H,M,w,t,pre,post,hX,hCut,hC,hW,hT,hTI,hP,hPI,hPR,hPC,hPL,hPA,
    hPost,hPP,hPostAge⟩ :=
    k4_full_actual_zero_code_ordinary_age_step 1 ms mt cutoff Esrc Etgt hAvoid
      e he hInduced u v hu hv hui hvi hRank hLarge (hUS.trans hVS.symm)
      j hZero ∅ (by simp) hLegal
  have hSurv := lowerPhysical_singleton_rank 2 ms Esrc u hu (Fin.succAboveEmb j (0 : Fin 1))
  rw [hUS,lowerPhysical_pairCode_survivor p j] at hSurv
  have hWR : rank (w 0) = (lowerPhysical_survivorRank p j).val := by
    have h : rank (w 0) = rank (u (Fin.succAboveEmb j (0 : Fin 1))) := (hW 0).2.2.1
    unfold capacity at hSurv
    omega
  have hTR : rank (t 0) = rank (w 0) :=
    (hT 0).2.2.1.trans (hW 0).2.2.1.symm
  have hCL : e x.level < (t 0).level := by rw [(hT 0).2.1]; exact hC
  exact ⟨x,w 0,t 0,pre,hX.1,hX.2.1,hX.2.2.1,hX.2.2.2.1,
    (hW 0).2.1,(hT 0).1,(hW 0).2.2.2.1,(hW 0).2.2.2.2,
    hCL,(hT 0).2.2.2.2,hWR,hTR,(hT 0).2.2.2.1,hP,hPI,hPC,hPL 0,
    hPA.trans hVS⟩

end Kk
