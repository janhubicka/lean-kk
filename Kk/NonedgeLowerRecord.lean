import Kk.NonedgeLowerChronology
import Kk.NonedgeTraceAssembly
import Kk.NonedgeSharpUpper
import Mathlib.Tactic

/-!
# Read the ordinary chronological record from actual terminal types

The lower colouring does not use the upper resolved schedule.
The finite word is determined by true prefix ranks and canonical
mixed ages, and is stable under extension on earlier intervals.
-/

namespace Kk
open HensonOneType NonedgeHistory NonedgeProfileBridge

theorem lowerPhysical_prefixRank_extension {E : Nat → Nat → Bool}
    (v w : HensonOneType 4 E) (h : v ≤ w) (k : Nat) (hk : k ≤ v.level) :
    prefixRank w k = prefixRank v k := by
  let z := restrictPrefix v k hk
  have hz : z ≤ v := restrictPrefix_le v k hk
  have hW := prefixRank_eq_of_extension z w (hz.trans h)
  have hV := prefixRank_eq_of_extension z v hz
  change prefixRank w k = rank z at hW
  change prefixRank v k = rank z at hV
  exact hW.trans hV.symm

def lowerPhysical_readRank {E : Nat → Nat → Bool} (w : HensonOneType 4 E)
    (k : Nat) : Rank :=
  ⟨prefixRank w k, Nat.lt_succ_of_le
    (k4_singleton_rank_le_two E (restrictPrefix w (min k w.level) (min_le_right _ _)))⟩

theorem lowerPhysical_readRank_extension {E : Nat → Nat → Bool}
    (v w : HensonOneType 4 E) (h : v ≤ w) (k : Nat) (hk : k ≤ v.level) :
    lowerPhysical_readRank w k = lowerPhysical_readRank v k := by
  apply Fin.ext
  exact lowerPhysical_prefixRank_extension v w h k hk

/-- Common pools are clipped by the numerical prefix even if the
endpoints have different levels. The full mixed age is genuine. -/
noncomputable def lowerPhysical_readAge {d : Nat} {E : Nat → Nat → Bool}
    (w : Fin d → HensonOneType 4 E) (k : Nat) : IntegerGraphSupport d 4 → Nat :=
  trackFPhysicalFrontCanonicalAge d 4 k E w

theorem lowerPhysical_readAge_is_age {d : Nat} {E : Nat → Nat → Bool}
    (w : Fin d → HensonOneType 4 E) (k : Nat) :
    IsIntegerGraphAge d 4 (lowerPhysical_readAge w k) := by
  classical
  unfold lowerPhysical_readAge trackFPhysicalFrontCanonicalAge
  apply integerGraphAgeCanonical_is_age d 4 _ (fun _ => 1)
    (integerGraphAge_const_one_is_age d 4 (by decide))
  intro T
  obtain ⟨i,hi⟩ := T.2.1
  have hSub : trackFCommonNeighbourPool d k (fun j => (w j).neighbours) T.1 ⊆
      (w i).neighbours := by
    intro x hx
    exact (Finset.mem_filter.mp hx).2 i hi
  have hCap := finiteDirectedCliqueCapacity_mono E _ _ hSub
  have hSafe := (finitePoolCliqueCheck_false_iff_capacity_lt E 3 (w i).neighbours).mp
    (w i).safe
  change 1 ≤ 3 - finiteDirectedCliqueCapacity E
    (trackFCommonNeighbourPool d k (fun j => (w j).neighbours) T.1)
  omega

theorem lowerPhysical_readAge_antitone {d : Nat} {E : Nat → Nat → Bool}
    (w : Fin d → HensonOneType 4 E) (j k : Nat) (hjk : j ≤ k) :
    AgeLe (lowerPhysical_readAge w k) (lowerPhysical_readAge w j) := by
  unfold lowerPhysical_readAge trackFPhysicalFrontCanonicalAge
  apply integerGraphAgeCanonical_mono_raw
  intro T
  have hSub : trackFCommonNeighbourPool d j (fun i => (w i).neighbours) T.1 ⊆
      trackFCommonNeighbourPool d k (fun i => (w i).neighbours) T.1 := by
    intro x hx
    obtain ⟨hxj,hAll⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
      ((Finset.mem_range.mp hxj).trans_le hjk),hAll⟩
  have hCap := finiteDirectedCliqueCapacity_mono E _ _ hSub
  change 3 - finiteDirectedCliqueCapacity E
    (trackFCommonNeighbourPool d k (fun i => (w i).neighbours) T.1) ≤
      3 - finiteDirectedCliqueCapacity E
        (trackFCommonNeighbourPool d j (fun i => (w i).neighbours) T.1)
  omega

/-- Complete prefix readouts do not depend on future refinements
beyond the chosen numerical cut, for every admissible support. -/
theorem lowerPhysical_readAge_extension {d : Nat} {E : Nat → Nat → Bool}
    (u w : Fin d → HensonOneType 4 E) (hExt : ∀ i, u i ≤ w i)
    (k : Nat) (hk : ∀ i, k ≤ (u i).level) :
    lowerPhysical_readAge w k = lowerPhysical_readAge u k := by
  classical
  unfold lowerPhysical_readAge trackFPhysicalFrontCanonicalAge
  apply congrArg (integerGraphAgeCanonical d 4)
  funext T
  have hPool : trackFCommonNeighbourPool d k (fun i => (w i).neighbours) T.1 =
      trackFCommonNeighbourPool d k (fun i => (u i).neighbours) T.1 := by
    ext x
    simp only [trackFCommonNeighbourPool,Finset.mem_filter,Finset.mem_range]
    constructor
    · rintro ⟨hx,hAll⟩
      exact ⟨hx,fun i hi => ((hExt i).2 x (hx.trans_le (hk i))).mpr (hAll i hi)⟩
    · rintro ⟨hx,hAll⟩
      exact ⟨hx,fun i hi => ((hExt i).2 x (hx.trans_le (hk i))).mp (hAll i hi)⟩
  unfold trackFCommonRawAge
  rw [hPool]

noncomputable def lowerPhysical_readBounds {E : Nat → Nat → Bool}
    (w : Fin 2 → HensonOneType 4 E) (k : Nat) : Bounds :=
  boundsOfAge (lowerPhysical_readAge w k) (lowerPhysical_readAge_is_age w k)

theorem lowerPhysical_readBounds_toAge {E : Nat → Nat → Bool}
    (w : Fin 2 → HensonOneType 4 E) (k : Nat) :
    toAge (lowerPhysical_readBounds w k) = lowerPhysical_readAge w k :=
  toAge_boundsOfAge _ _

theorem lowerPhysical_readBounds_extension {E : Nat → Nat → Bool}
    (u w : Fin 2 → HensonOneType 4 E) (hExt : ∀ i, u i ≤ w i)
    (k : Nat) (hk : ∀ i, k ≤ (u i).level) :
    lowerPhysical_readBounds w k = lowerPhysical_readBounds u k := by
  apply toAge_injective
  rw [lowerPhysical_readBounds_toAge,lowerPhysical_readBounds_toAge,
    lowerPhysical_readAge_extension u w hExt k hk]

def lowerPhysical_unaryEvent {E : Nat → Nat → Bool} (w : HensonOneType 4 E)
    (k : Nat) : Option Event :=
  if lowerPhysical_readRank w k = lowerPhysical_readRank w (k+1) then none
  else some (.lowerOne (lowerPhysical_readRank w (k+1)))

noncomputable def lowerPhysical_pairEvent {E : Nat → Nat → Bool}
    (w : Fin 2 → HensonOneType 4 E) (k : Nat) : Option Event :=
  if lowerPhysical_readBounds w k = lowerPhysical_readBounds w (k+1) then none
  else some (.lowerPair (lowerPhysical_readBounds w (k+1)))

theorem lowerPhysical_visibleEvents_append (f : Nat → Option Event) (l n m : Nat) :
    visibleEvents f l (n+m) =
      visibleEvents f l n ++ visibleEvents f (l+n) m := by
  induction n generalizing l with
  | zero => simp [visibleEvents]
  | succ n ih =>
      have hIdx : l+(n+1) = l+1+n := by omega
      rw [Nat.succ_add]
      cases h : f l <;> simp [visibleEvents,h,ih (l+1),hIdx]

theorem lowerPhysical_visibleEvents_congr (f g : Nat → Option Event) (l n : Nat)
    (h : ∀ k, l ≤ k → k < l+n → f k = g k) :
    visibleEvents f l n = visibleEvents g l n := by
  induction n generalizing l with
  | zero => rfl
  | succ n ih =>
      have hHead := h l le_rfl (by omega)
      have hTail := ih (l+1) (fun k hk hlt => h k (by omega) (by omega))
      cases hg : g l <;> simp [visibleEvents,hHead,hg,hTail]

theorem lowerPhysical_visibleEvents_none (f : Nat → Option Event) (l n : Nat)
    (h : ∀ k, l ≤ k → k < l+n → f k = none) :
    visibleEvents f l n = [] := by
  induction n generalizing l with
  | zero => rfl
  | succ n ih =>
      have hHead := h l le_rfl (by omega)
      have hTail := ih (l+1) (fun k hk hlt => h k (by omega) (by omega))
      simp [visibleEvents,hHead,hTail]

theorem lowerPhysical_visibleEvents_one (f : Nat → Option Event) (l n c : Nat)
    (a : Event) (hl : l ≤ c) (hc : c < l+n)
    (hAt : f c = some a)
    (hNone : ∀ k, l ≤ k → k < l+n → k ≠ c → f k = none) :
    visibleEvents f l n = [a] := by
  induction n generalizing l with
  | zero => omega
  | succ n ih =>
      by_cases he : l = c
      · have hHead : f l = some a := he ▸ hAt
        have hTail := lowerPhysical_visibleEvents_none f (l+1) n
          (fun k hk hlt => hNone k (by omega) (by omega) (by omega))
        simp [visibleEvents,hHead,hTail]
      · have hHead := hNone l le_rfl (by omega) he
        have hTail := ih (l+1) (by omega) (by omega)
          (fun k hk hlt hne => hNone k (by omega) (by omega) hne)
        simp [visibleEvents,hHead,hTail]

theorem lowerPhysical_unaryEvents_extension {E : Nat → Nat → Bool}
    (v w : HensonOneType 4 E) (h : v ≤ w) (l n : Nat) (hk : l+n ≤ v.level) :
    visibleEvents (lowerPhysical_unaryEvent w) l n =
      visibleEvents (lowerPhysical_unaryEvent v) l n := by
  apply lowerPhysical_visibleEvents_congr
  intro k _ hlt
  unfold lowerPhysical_unaryEvent
  rw [lowerPhysical_readRank_extension v w h k (by omega),
    lowerPhysical_readRank_extension v w h (k+1) (by omega)]

theorem lowerPhysical_pairEvents_extension {E : Nat → Nat → Bool}
    (u w : Fin 2 → HensonOneType 4 E) (hExt : ∀ i, u i ≤ w i)
    (l n : Nat) (hk : ∀ i, l+n ≤ (u i).level) :
    visibleEvents (lowerPhysical_pairEvent w) l n =
      visibleEvents (lowerPhysical_pairEvent u) l n := by
  apply lowerPhysical_visibleEvents_congr
  intro k _ hlt
  unfold lowerPhysical_pairEvent
  rw [lowerPhysical_readBounds_extension u w hExt k (fun i => by have hh := hk i; omega),
    lowerPhysical_readBounds_extension u w hExt (k+1) (fun i => by have hh := hk i; omega)]

/-- A compatible unit rank drop contributes precisely the one
expected event, not just a changed rank at some coordinate. -/
theorem lowerPhysical_unaryEvents_drop {E : Nat → Nat → Bool}
    (v w : HensonOneType 4 E) (h : v ≤ w) (hDrop : rank w+1 = rank v)
    (r : Rank) (hr : rank w = r.val) :
    visibleEvents (lowerPhysical_unaryEvent w) v.level (w.level-v.level) =
      [.lowerOne r] := by
  obtain ⟨c,hcl,hcr,hU,hD,hChange⟩ := prefixRank_unit_drop_threshold v w h hDrop
  have hLen : v.level+(w.level-v.level) = w.level := Nat.add_sub_of_le h.1
  apply lowerPhysical_visibleEvents_one _ _ _ c (.lowerOne r) hcl (by omega)
  · have hRead : lowerPhysical_readRank w (c+1) = r := by
      apply Fin.ext
      exact hD.trans hr
    have hNe : lowerPhysical_readRank w c ≠ lowerPhysical_readRank w (c+1) := by
      intro he
      have hh : prefixRank w c = prefixRank w (c+1) :=
        congrArg (fun z : Rank => z.val) he
      omega
    unfold lowerPhysical_unaryEvent
    rw [if_neg hNe,hRead]
  · intro k hk hlt hne
    have hEq : prefixRank w (k+1) = prefixRank w k := by
      by_contra hn
      exact hne ((hChange k hk (by omega)).mp hn)
    have hRead : lowerPhysical_readRank w k = lowerPhysical_readRank w (k+1) := Fin.ext hEq.symm
    simp [lowerPhysical_unaryEvent,hRead]

theorem lowerPhysical_unaryEvents_constant {E : Nat → Nat → Bool}
    (v w : HensonOneType 4 E) (h : v ≤ w) (hSame : rank v = rank w) :
    visibleEvents (lowerPhysical_unaryEvent w) v.level (w.level-v.level) = [] := by
  have hLen : v.level+(w.level-v.level) = w.level := Nat.add_sub_of_le h.1
  have hL := prefixRank_eq_of_extension v w h
  have hR := prefixRank_eq_of_extension w w (le_refl w)
  have hEach (k : Nat) (hk : v.level ≤ k) (hk' : k ≤ w.level) :
      prefixRank w k = rank w := by
    have ha := prefixRank_antitone w hk
    have hb := prefixRank_antitone w hk'
    change prefixRank w k ≤ prefixRank w v.level at ha
    change prefixRank w w.level ≤ prefixRank w k at hb
    rw [hL,hSame] at ha
    rw [hR] at hb
    exact le_antisymm ha hb
  apply lowerPhysical_visibleEvents_none
  intro k hk hlt
  have hEq : lowerPhysical_readRank w k = lowerPhysical_readRank w (k+1) := by
    apply Fin.ext
    exact (hEach k hk (by omega)).trans (hEach (k+1) (by omega) (by omega)).symm
  simp [lowerPhysical_unaryEvent,hEq]

/-- A genuine full pair cover contributes exactly its prescribed
event in the ordinary target interval. -/
theorem lowerPhysical_pairEvents_cover {E : Nat → Nat → Bool}
    (l H : Nat) (hl : l ≤ H) (u w : Fin 2 → HensonOneType 4 E)
    (hu : ∀ i, (u i).level = l) (hExt : ∀ i, u i ≤ w i)
    (p q : Bounds) (hc : Covers q p)
    (hOld : trackFPhysicalFrontCanonicalAge 2 4 l E u = toAge p)
    (hNew : trackFPhysicalFrontCanonicalAge 2 4 H E w = toAge q) :
    visibleEvents (lowerPhysical_pairEvent w) l (H-l) = [.lowerPair q] := by
  have hCover := (covers_iff_ageCover q p).mp hc
  have hL : lowerPhysical_readAge w l = toAge p :=
    (lowerPhysical_readAge_extension u w hExt l (fun i => by rw [hu i])).trans hOld
  have hR : lowerPhysical_readAge w H = toAge q := hNew
  obtain ⟨c,hcl,hcr,hBefore,hAfter,hChange⟩ :=
    ageCover_antitone_one_strict_change (toAge q) (toAge p) hCover hCover.strict
      (lowerPhysical_readAge w) l H hl
      (fun k _ _ => lowerPhysical_readAge_is_age w k)
      (fun j k _ hjk _ => lowerPhysical_readAge_antitone w j k hjk) hL hR
  have hLen : l+(H-l) = H := Nat.add_sub_of_le hl
  apply lowerPhysical_visibleEvents_one _ _ _ c (.lowerPair q) hcl (by omega)
  · have hRead : lowerPhysical_readBounds w (c+1) = q := by
      apply toAge_injective
      rw [lowerPhysical_readBounds_toAge,hAfter]
    have hNe : lowerPhysical_readBounds w c ≠ lowerPhysical_readBounds w (c+1) := by
      intro he
      have h := congrArg toAge he
      rw [lowerPhysical_readBounds_toAge,lowerPhysical_readBounds_toAge,
        hBefore,hAfter] at h
      exact hCover.strict h.symm
    unfold lowerPhysical_pairEvent
    rw [if_neg hNe,hRead]
  · intro k hk hlt hne
    have hEq : lowerPhysical_readAge w (k+1) = lowerPhysical_readAge w k := by
      by_contra hn
      exact hne ((hChange k hk (by omega)).mp hn)
    have hRead : lowerPhysical_readBounds w k = lowerPhysical_readBounds w (k+1) := by
      apply toAge_injective
      rw [lowerPhysical_readBounds_toAge,lowerPhysical_readBounds_toAge,hEq]
    simp [lowerPhysical_pairEvent,hRead]

theorem lowerPhysical_pairEvents_constant {E : Nat → Nat → Bool}
    (l H : Nat) (hl : l ≤ H) (w : Fin 2 → HensonOneType 4 E)
    (hSame : lowerPhysical_readAge w l = lowerPhysical_readAge w H) :
    visibleEvents (lowerPhysical_pairEvent w) l (H-l) = [] := by
  have hLen : l+(H-l) = H := Nat.add_sub_of_le hl
  have hEach (k : Nat) (hk : l ≤ k) (hk' : k ≤ H) :
      lowerPhysical_readAge w k = lowerPhysical_readAge w l := by
    have ha := lowerPhysical_readAge_antitone w l k hk
    have hb := lowerPhysical_readAge_antitone w k H hk'
    rw [← hSame] at hb
    funext T
    exact le_antisymm (ha T) (hb T)
  apply lowerPhysical_visibleEvents_none
  intro k hk hlt
  have hRead : lowerPhysical_readBounds w k = lowerPhysical_readBounds w (k+1) := by
    apply toAge_injective
    rw [lowerPhysical_readBounds_toAge,lowerPhysical_readBounds_toAge,
      hEach k hk (by omega),hEach (k+1) (by omega) (by omega)]
  simp [lowerPhysical_pairEvent,hRead]

/-- Actual compatible unary rank drop, with its literal event word. -/
theorem lowerPhysical_compatible_unary_drop
    (cutoff : Nat) (Esrc Etgt : Nat → Nat → Bool)
    (hAvoid : ∀ bad, bad ∈ hensonForbiddenFamily 4 (by decide) →
      bad.Avoids (normalizedGraphModel Etgt))
    (e : Nat → Nat) (he : Function.Injective e)
    (hInduced : ∀ a b, a ≠ b → Esrc a b = Etgt (e a) (e b))
    (u : HensonOneType 4 Esrc) (v : HensonOneType 4 Etgt)
    (r q : Rank) (hR : rank u = r.val) (hDrop : q.val+1 = r.val)
    (hRank : rank v = rank u)
    (hLarge : RankLargeness.Large rank
      (sourceCodingFibre (E := Esrc) Etgt e v) (rank u) u) :
    ∃ U : HensonOneType 4 Esrc, ∃ V : HensonOneType 4 Etgt,
      u ≤ U ∧ v ≤ V ∧ cutoff ≤ V.level ∧
      rank U = q.val ∧ rank V = rank U ∧
      RankLargeness.Large rank (sourceCodingFibre (E := Esrc) Etgt e V) (rank U) U ∧
      visibleEvents (lowerPhysical_unaryEvent V) v.level (V.level-v.level) =
        [.lowerOne q] := by
  obtain ⟨V,U,hV,hCut,hU,hUR,hVR,hL⟩ :=
    k4_sourceCodingFibre_continue_drop_rank Esrc Etgt hAvoid e he hInduced
      v cutoff u (by omega) hLarge
  have hQ : rank U = q.val := by omega
  have hVD : rank V+1 = rank v := by omega
  exact ⟨U,V,hU,hV,hCut,hQ,hVR,hL,
    lowerPhysical_unaryEvents_drop v V hV hVD q (hVR.trans hQ)⟩

/-- A true final code, independent from the previously selected source
original, with no additional hidden unary age changes. -/
theorem lowerPhysical_compatible_last_code
    (cutoff : Nat) (Esrc Etgt : Nat → Nat → Bool)
    (hAvoid : ∀ bad, bad ∈ hensonForbiddenFamily 4 (by decide) →
      bad.Avoids (normalizedGraphModel Etgt))
    (e : Nat → Nat) (he : Function.Injective e)
    (hInduced : ∀ a b, a ≠ b → Esrc a b = Etgt (e a) (e b))
    (u : HensonOneType 4 Esrc) (v : HensonOneType 4 Etgt)
    (hR : rank u = 0) (hRank : rank v = rank u)
    (hLarge : RankLargeness.Large rank
      (sourceCodingFibre (E := Esrc) Etgt e v) (rank u) u)
    (past : Nat) (hPast : past < u.level → past ∉ u.neighbours) :
    ∃ x : HensonOneType 4 Esrc, ∃ y : HensonOneType 4 Etgt,
      u ≤ x ∧ v ≤ y ∧ IsCodingNode x ∧ IsCodingNode y ∧
      y.level = e x.level ∧ cutoff < y.level ∧ past < x.level ∧
      Esrc past x.level = false ∧ Etgt (e past) y.level = false ∧
      rank y = 0 ∧
      visibleEvents (lowerPhysical_unaryEvent y) v.level (y.level-v.level) = [] := by
  have hL : RankLargeness.Large rank
      (sourceCodingFibre (E := Esrc) Etgt e v) 0 u := by simpa only [hR] using hLarge
  have hPast' : ∀ p ∈ ({past} : Finset Nat), p < u.level → p ∉ u.neighbours := by
    intro p hp
    rw [Finset.mem_singleton.mp hp]
    exact hPast
  obtain ⟨x,hUX,hF,hXR,hCut,hPastX⟩ :=
    sourceCodingFibre_rank_zero_independent_code 4 cutoff Esrc Etgt e he hInduced
      v u hR hL {past} hPast'
  obtain ⟨y,hY,hVY,hYR,hYC⟩ :=
    k4_actual_target_code_prefix_of_actual_fibre Esrc Etgt hAvoid e v x hF
      (hRank.trans hR)
  have hp := hPastX past (Finset.mem_singleton_self past)
  have hE : Etgt (e past) y.level = false := by rw [hY]; exact hp.2.2.2.1
  exact ⟨x,y,hUX,hVY,hF.1,hYC,hY,by rw [hY]; exact hCut,hp.1,hp.2.1,hE,hYR,
    lowerPhysical_unaryEvents_constant v y hVY ((hRank.trans hR).trans hYR.symm)⟩

/-- Deterministic least differing old coordinate, with a default for
pairs that do not split strictly before both coding levels. -/
noncomputable def lowerPhysical_firstDifference {E : Nat → Nat → Bool}
    (a b : HensonOneType 4 E) : Nat := by
  classical
  exact if h : ∃ p, p < a.level ∧ p < b.level ∧
    ¬ (p ∈ a.neighbours ↔ p ∈ b.neighbours) then Nat.find h else 0

theorem lowerPhysical_firstDifference_eq {E : Nat → Nat → Bool}
    (a b : HensonOneType 4 E) (p : Nat) (ha : p < a.level) (hb : p < b.level)
    (hAgree : ∀ k, k < p → (k ∈ a.neighbours ↔ k ∈ b.neighbours))
    (hDiff : ¬ (p ∈ a.neighbours ↔ p ∈ b.neighbours)) :
    lowerPhysical_firstDifference a b = p := by
  classical
  have h : ∃ k, k < a.level ∧ k < b.level ∧
      ¬ (k ∈ a.neighbours ↔ k ∈ b.neighbours) := ⟨p,ha,hb,hDiff⟩
  unfold lowerPhysical_firstDifference
  rw [dif_pos h]
  apply le_antisymm (Nat.find_min' h ⟨ha,hb,hDiff⟩)
  by_contra hn
  have hlt : Nat.find h < p := by omega
  exact (Nat.find_spec h).2.2 (hAgree _ hlt)

/-- The reader uses chronological coding order and the actual
negative/positive split labels, never the source orientation. -/
noncomputable def lowerPhysical_traceWord {E : Nat → Nat → Bool}
    (a b : HensonOneType 4 E) : List Event :=
  let s := lowerPhysical_firstDifference a b
  let w : Fin 2 → HensonOneType 4 E :=
    if s ∈ a.neighbours then ![b,a] else ![a,b]
  visibleEvents (lowerPhysical_unaryEvent a) 0 s ++ [.split] ++
    visibleEvents (lowerPhysical_pairEvent w) (s+1) (a.level-(s+1)) ++
    [if s ∈ a.neighbours then .codeRight else .codeLeft] ++
    visibleEvents (lowerPhysical_unaryEvent b) (a.level+1) (b.level-(a.level+1)) ++
    [.codeLast]

theorem lowerPhysical_traceWord_left {E : Nat → Nat → Bool}
    (a b : HensonOneType 4 E) (s : Nat) (ha : s < a.level) (hb : s < b.level)
    (hAgree : ∀ k, k < s → (k ∈ a.neighbours ↔ k ∈ b.neighbours))
    (h0 : s ∉ a.neighbours) (h1 : s ∈ b.neighbours) :
    lowerPhysical_traceWord a b =
      visibleEvents (lowerPhysical_unaryEvent a) 0 s ++ [.split] ++
      visibleEvents (lowerPhysical_pairEvent ![a,b]) (s+1) (a.level-(s+1)) ++
      [.codeLeft] ++
      visibleEvents (lowerPhysical_unaryEvent b) (a.level+1) (b.level-(a.level+1)) ++
      [.codeLast] := by
  have hs := lowerPhysical_firstDifference_eq a b s ha hb hAgree
    (fun h => h0 (h.mpr h1))
  simp [lowerPhysical_traceWord,hs,h0]

theorem lowerPhysical_traceWord_right {E : Nat → Nat → Bool}
    (a b : HensonOneType 4 E) (s : Nat) (ha : s < a.level) (hb : s < b.level)
    (hAgree : ∀ k, k < s → (k ∈ a.neighbours ↔ k ∈ b.neighbours))
    (h1 : s ∈ a.neighbours) (h0 : s ∉ b.neighbours) :
    lowerPhysical_traceWord a b =
      visibleEvents (lowerPhysical_unaryEvent a) 0 s ++ [.split] ++
      visibleEvents (lowerPhysical_pairEvent ![b,a]) (s+1) (a.level-(s+1)) ++
      [.codeRight] ++
      visibleEvents (lowerPhysical_unaryEvent b) (a.level+1) (b.level-(a.level+1)) ++
      [.codeLast] := by
  have hs := lowerPhysical_firstDifference_eq a b s ha hb hAgree
    (fun h => h0 (h.mp h1))
  simp [lowerPhysical_traceWord,hs,h1]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def lowerPhysical_defaultHistory : History :=
  ⟨[.lowerOne 1,.lowerOne 0,.split,.codeLeft,.codeLast],
    (mem_nonedgeHistories_iff _).mp (by decide)⟩

noncomputable def lowerPhysical_historyOfCodes {E : Nat → Nat → Bool}
    (a b : HensonOneType 4 E) : History := by
  classical
  exact if h : Accepts initialState (lowerPhysical_traceWord a b) then
    ⟨lowerPhysical_traceWord a b,h⟩ else lowerPhysical_defaultHistory

theorem lowerPhysical_historyOfCodes_eq {E : Nat → Nat → Bool}
    (a b : HensonOneType 4 E) (history : History)
    (h : lowerPhysical_traceWord a b = history.val) :
    lowerPhysical_historyOfCodes a b = history := by
  classical
  have hAccept : Accepts initialState (lowerPhysical_traceWord a b) := by rw [h]; exact history.property
  unfold lowerPhysical_historyOfCodes
  rw [dif_pos hAccept]
  exact Subtype.ext h

end Kk

namespace Kk.NonedgeBRD
open HensonOneType NonedgeHistory

noncomputable def lowerPhysical_originalCode (G : SimpleGraph Nat) (hFree : G.CliqueFree 4)
    (x : Nat) : HensonOneType 4 (boolAdj G) :=
  targetTypeOfOriginal 4 (by decide) (boolAdj G)
    ((normalized_avoidance_iff_cliqueFree G 4 (by decide)).mpr hFree) x x le_rfl

theorem lowerPhysical_originalCode_eq (G : SimpleGraph Nat) (hFree : G.CliqueFree 4)
    (w : HensonOneType 4 (boolAdj G)) (hW : IsCodingNode w) :
    lowerPhysical_originalCode G hFree w.level = w := by
  apply eq_of_level_neighbours
  · rfl
  · ext x
    by_cases hx : x < w.level
    · have hh := targetTypeOfOriginal_columns 4 (by decide) (boolAdj G)
        ((normalized_avoidance_iff_cliqueFree G 4 (by decide)).mpr hFree)
        w.level w.level le_rfl x hx
      have he : decide (x ∈ (lowerPhysical_originalCode G hFree w.level).neighbours) =
          decide (x ∈ w.neighbours) := hh.1.symm.trans (hW x hx).1
      constructor
      · intro h
        have ht : decide (x ∈ w.neighbours) = true := he.symm.trans (by simp [h])
        simpa only [decide_eq_true_eq] using ht
      · intro h
        have ht : decide (x ∈ (lowerPhysical_originalCode G hFree w.level).neighbours) = true :=
          he.trans (by simp [h])
        simpa only [decide_eq_true_eq] using ht
    · have h1 : x ∉ (lowerPhysical_originalCode G hFree w.level).neighbours :=
        fun h => hx ((lowerPhysical_originalCode G hFree w.level).below x h)
      have h2 : x ∉ w.neighbours := fun h => hx (w.below x h)
      simp [h1,h2]

theorem lowerPhysical_increasing_pair_unique (i j a b : Nat)
    (hij : i < j) (hab : a < b)
    (h : ({i,j} : Finset Nat) = {a,b}) : i = a ∧ j = b := by
  have hi : i = a ∨ i = b := by
    have hh : i ∈ ({a,b} : Finset Nat) := by rw [← h]; simp
    simpa using hh
  have ha : a = i ∨ a = j := by
    have hh : a ∈ ({i,j} : Finset Nat) := by rw [h]; simp
    simpa using hh
  have hj : j = a ∨ j = b := by
    have hh : j ∈ ({a,b} : Finset Nat) := by rw [← h]; simp
    simpa using hh
  rcases hi with hi | hi <;> rcases ha with ha | ha <;> rcases hj with hj | hj <;> omega

/-- An actual, total history colouring of ordinary unordered nonedges.
Invalid chronological words are sent to the fixed accepted history. -/
noncomputable def lowerPhysical_nonedgeRecord (G : SimpleGraph Nat)
    (hFree : G.CliqueFree 4) (A : NonedgeCopy G) : History :=
  let a := Classical.choose A.exists_increasing_pair
  let b := Classical.choose (Classical.choose_spec A.exists_increasing_pair)
  lowerPhysical_historyOfCodes (lowerPhysical_originalCode G hFree a)
    (lowerPhysical_originalCode G hFree b)

theorem lowerPhysical_nonedgeRecord_of_codes (G : SimpleGraph Nat)
    (hFree : G.CliqueFree 4) (A : NonedgeCopy G)
    (a b : HensonOneType 4 (boolAdj G)) (hab : a.level < b.level)
    (ha : IsCodingNode a) (hb : IsCodingNode b)
    (hPair : A.val = {a.level,b.level}) :
    lowerPhysical_nonedgeRecord G hFree A = lowerPhysical_historyOfCodes a b := by
  let i := Classical.choose A.exists_increasing_pair
  let j := Classical.choose (Classical.choose_spec A.exists_increasing_pair)
  have hIJ : i < j ∧ A.val = {i,j} :=
    Classical.choose_spec (Classical.choose_spec A.exists_increasing_pair)
  have h := lowerPhysical_increasing_pair_unique i j a.level b.level hIJ.1 hab
    (hIJ.2.symm.trans hPair)
  change lowerPhysical_historyOfCodes (lowerPhysical_originalCode G hFree i)
    (lowerPhysical_originalCode G hFree j) = lowerPhysical_historyOfCodes a b
  rw [h.1,h.2,lowerPhysical_originalCode_eq G hFree a ha,
    lowerPhysical_originalCode_eq G hFree b hb]

end Kk.NonedgeBRD
