import Kk.IndependentSmallCompatibleSplit
import Kk.NonedgeLowerRecord
import Mathlib.Tactic

/-!
# The exact target chronology of an oriented split

Use a section selecting the negative daughter and all other old
parents. All arguments refer to actual physical prefixes, including
joint supports, rather than to a proposed history record.
-/

namespace Kk
open HensonOneType

/-- Canonical chronological readout commutes with arbitrary sort maps,
including noninjective maps duplicating a parent. -/
theorem lowerPhysical_readAge_map {d n : Nat} {E : Nat → Nat → Bool}
    (w : Fin d → HensonOneType 4 E) (k : Nat) (pi : Fin n → Fin d) :
    lowerPhysical_readAge (fun i => w (pi i)) k =
      fun T => lowerPhysical_readAge w k (integerGraphSupportImage pi T) := by
  classical
  let B : IntegerGraphSupport d 4 → Nat := fun T =>
    trackFCommonRawAge d 4 k E (fun i => (w i).neighbours) T.1
  have hRaw : (fun T : IntegerGraphSupport n 4 =>
      trackFCommonRawAge n 4 k E (fun i => (w (pi i)).neighbours) T.1) =
      fun T => B (integerGraphSupportImage pi T) := by
    funext T
    have hPool : trackFCommonNeighbourPool n k
        (fun i => (w (pi i)).neighbours) T.1 =
        trackFCommonNeighbourPool d k (fun i => (w i).neighbours)
          (integerGraphSupportImage pi T).1 := by
      ext x
      simp only [trackFCommonNeighbourPool,Finset.mem_filter,Finset.mem_range]
      change (x < k ∧ ∀ i ∈ T.1, x ∈ (w (pi i)).neighbours) ↔
        (x < k ∧ ∀ j ∈ T.1.image pi, x ∈ (w j).neighbours)
      constructor
      · rintro ⟨hx,hAll⟩
        refine ⟨hx,?_⟩
        intro j hj
        obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
        exact hAll i hi
      · rintro ⟨hx,hAll⟩
        exact ⟨hx,fun i hi => hAll (pi i) (Finset.mem_image.mpr ⟨i,hi,rfl⟩)⟩
    unfold trackFCommonRawAge
    change 3 - finiteDirectedCliqueCapacity E _ = 3 - finiteDirectedCliqueCapacity E _
    rw [hPool]
  have hMono : TrackFRawSupportMonotone d 4 B := by
    intro S T hST
    exact trackFCommonRawAge_mono_support d 4 k E
      (fun i => (w i).neighbours) S.1 T.1 hST
  unfold lowerPhysical_readAge trackFPhysicalFrontCanonicalAge
  rw [hRaw]
  funext T
  exact integerGraphAgeCanonical_pullback_mono pi (by decide) B hMono T

/-- Two fronts with the same actual columns below a cut have the
same complete age readout, regardless of their future levels. -/
theorem lowerPhysical_readAge_agree_below {d : Nat} {E : Nat → Nat → Bool}
    (u w : Fin d → HensonOneType 4 E) (k : Nat)
    (hAgree : ∀ i x, x < k → (x ∈ (u i).neighbours ↔ x ∈ (w i).neighbours)) :
    lowerPhysical_readAge u k = lowerPhysical_readAge w k := by
  classical
  unfold lowerPhysical_readAge trackFPhysicalFrontCanonicalAge
  apply congrArg (integerGraphAgeCanonical d 4)
  funext T
  have hPool : trackFCommonNeighbourPool d k (fun i => (u i).neighbours) T.1 =
      trackFCommonNeighbourPool d k (fun i => (w i).neighbours) T.1 := by
    ext x
    simp only [trackFCommonNeighbourPool,Finset.mem_filter,Finset.mem_range]
    constructor
    · rintro ⟨hx,hAll⟩
      exact ⟨hx,fun i hi => (hAgree i x hx).mp (hAll i hi)⟩
    · rintro ⟨hx,hAll⟩
      exact ⟨hx,fun i hi => (hAgree i x hx).mpr (hAll i hi)⟩
  unfold trackFCommonRawAge
  rw [hPool]

/-- A positive bit already read at the distinguished sort forces
its canonical singleton capacity to be at most two. -/
theorem lowerPhysical_readAge_positive_singleton_le_two
    {d : Nat} {E : Nat → Nat → Bool}
    (w : Fin d → HensonOneType 4 E) (k x : Nat) (b : Fin d)
    (hx : x < k) (hPos : x ∈ (w b).neighbours) :
    lowerPhysical_readAge w k (trackFSingletonSupport d 4 b (by decide)) ≤ 2 := by
  classical
  let P := trackFCommonNeighbourPool d k (fun i => (w i).neighbours) {b}
  have hxP : x ∈ P := by
    change x ∈ (Finset.range k).filter
      (fun p => ∀ i ∈ ({b} : Finset (Fin d)), p ∈ (w i).neighbours)
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hx,?_⟩
    intro i hi
    have hib : i = b := Finset.mem_singleton.mp hi
    simpa only [hib] using hPos
  have hc : IsDirectedCliqueOn E ({x} : Finset Nat) := by
    intro a ha c hc hne
    exact False.elim (hne ((Finset.mem_singleton.mp ha).trans
      (Finset.mem_singleton.mp hc).symm))
  have hCap : 1 ≤ finiteDirectedCliqueCapacity E P := by
    have hh := directedClique_card_le_capacity E P {x}
      (Finset.singleton_subset_iff.mpr hxP) hc
    simpa using hh
  let B : IntegerGraphSupport d 4 → Nat := fun T =>
    trackFCommonRawAge d 4 k E (fun i => (w i).neighbours) T.1
  have hBound := integerGraphAgeCanonical_le_raw d 4 B
    (trackFSingletonSupport d 4 b (by decide))
  change lowerPhysical_readAge w k
    (trackFSingletonSupport d 4 b (by decide)) ≤
      3 - finiteDirectedCliqueCapacity E P at hBound
  omega

/-- Taking a support through a section and then its parent map
returns precisely the original support. -/
theorem lowerPhysical_supportImage_section {d n : Nat}
    (pi : Fin n → Fin d) (sigma : Fin d → Fin n)
    (hs : ∀ i, pi (sigma i) = i) (T : IntegerGraphSupport d 4) :
    integerGraphSupportImage pi (integerGraphSupportImage sigma T) = T := by
  classical
  apply Subtype.ext
  change (T.1.image sigma).image pi = T.1
  ext i
  constructor
  · intro hi
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hj
    simpa only [hs k] using hk
  · intro hi
    exact Finset.mem_image.mpr
      ⟨sigma i,Finset.mem_image.mpr ⟨i,hi,rfl⟩,hs i⟩

theorem lowerPhysical_supportImage_avoids {d n : Nat}
    (sigma : Fin d → Fin n) (b : Fin n)
    (hb : ∀ i, sigma i ≠ b) (T : IntegerGraphSupport d 4) :
    integerGraphSupportImage sigma T ≠ trackFSingletonSupport n 4 b (by decide) := by
  classical
  intro he
  have hSet := congrArg Subtype.val he
  change T.1.image sigma = {b} at hSet
  have hm : b ∈ T.1.image sigma := by rw [hSet]; simp
  obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hm
  exact hb i hi

/-- The actual oriented target split has two age-neutral intervals.
The old age is read on one representative per parent until the
first differing bit of the daughters; afterwards the full new
age is the exact clipped pullback. No restriction is imposed on
the other live branches' bits at the splitting coordinate. -/
theorem lowerPhysical_target_front_split_intervals
    {d n : Nat} {E : Nat → Nat → Bool}
    (m H : Nat) (v : Fin d → HensonOneType 4 E)
    (W : Fin n → HensonOneType 4 E)
    (pi : Fin n → Fin d) (sigma : Fin d → Fin n)
    (a b : Fin n) (hab : a ≠ b) (hParent : pi a = pi b)
    (hSection : ∀ i, pi (sigma i) = i)
    (hAvoidB : ∀ i, sigma i ≠ b)
    (hPi : ∀ i j, i ≠ b → j ≠ b → pi i = pi j → i = j)
    (hv : ∀ i, (v i).level = m) (hW : ∀ i, (W i).level = H)
    (hExt : ∀ i, v (pi i) ≤ W i)
    (hLex : lexBefore (W a) (W b))
    (hEnd : lowerPhysical_readAge W H =
      integerAgeLowerAt n 4
        (fun T => lowerPhysical_readAge v m (integerGraphSupportImage pi T))
        (trackFSingletonSupport n 4 b (by decide)) 2) :
    ∃ s : Nat, m ≤ s ∧ s < H ∧
      (∀ x, x < s → (x ∈ (W a).neighbours ↔ x ∈ (W b).neighbours)) ∧
      s ∉ (W a).neighbours ∧ s ∈ (W b).neighbours ∧
      (∀ k, m ≤ k → k ≤ s →
        lowerPhysical_readAge (fun i => W (sigma i)) k = lowerPhysical_readAge v m) ∧
      (∀ k, s+1 ≤ k → k ≤ H →
        lowerPhysical_readAge W k =
          integerAgeLowerAt n 4
            (fun T => lowerPhysical_readAge v m (integerGraphSupportImage pi T))
            (trackFSingletonSupport n 4 b (by decide)) 2) := by
  classical
  obtain ⟨s,hsa,hsb,hAgree,hNeg,hPos⟩ := hLex
  have hsH : s < H := by simpa only [hW a] using hsa
  have hms : m ≤ s := by
    by_contra hn
    have hlt : s < m := by omega
    have hB : s ∈ (v (pi b)).neighbours :=
      ((hExt b).2 s (by rw [hv]; exact hlt)).mpr hPos
    rw [← hParent] at hB
    exact hNeg (((hExt a).2 s (by rw [hv]; exact hlt)).mp hB)
  let F := lowerPhysical_readAge v m
  let J := trackFSingletonSupport n 4 b (by decide)
  let C : IntegerGraphSupport n 4 → Nat := fun T => F (integerGraphSupportImage pi T)
  let D := integerAgeLowerAt n 4 C J 2
  let R : Fin d → HensonOneType 4 E := fun i => W (sigma i)
  have hRext (i : Fin d) : v i ≤ R i := by
    simpa only [R,hSection] using hExt (sigma i)
  have hStart : lowerPhysical_readAge R m = F :=
    lowerPhysical_readAge_extension v R hRext m (fun i => by rw [hv])
  have hFinish : lowerPhysical_readAge R H = F := by
    unfold R
    rw [lowerPhysical_readAge_map W H sigma,hEnd]
    funext T
    change integerAgeLowerAt n 4 C J 2 (integerGraphSupportImage sigma T) = F T
    have hNot := lowerPhysical_supportImage_avoids sigma b hAvoidB T
    simp only [integerAgeLowerAt,show integerGraphSupportImage sigma T ≠ J from hNot,if_neg]
    change F (integerGraphSupportImage pi (integerGraphSupportImage sigma T)) = F T
    rw [lowerPhysical_supportImage_section pi sigma hSection T]
  have hConstant (k : Nat) (hmk : m ≤ k) (hkH : k ≤ H) :
      lowerPhysical_readAge R k = F := by
    have ha := lowerPhysical_readAge_antitone R m k hmk
    have hb := lowerPhysical_readAge_antitone R k H hkH
    rw [hStart] at ha
    rw [hFinish] at hb
    funext T
    exact le_antisymm (ha T) (hb T)
  have hRepr (i : Fin n) (hi : i ≠ b) : sigma (pi i) = i :=
    hPi _ _ (hAvoidB _) hi (hSection _)
  have hReprB : sigma (pi b) = a := by
    rw [← hParent]
    exact hRepr a hab
  have hSame (i : Fin n) (x : Nat) (hx : x < s) :
      x ∈ (W i).neighbours ↔ x ∈ (R (pi i)).neighbours := by
    by_cases hi : i = b
    · subst i
      change x ∈ (W b).neighbours ↔ x ∈ (W (sigma (pi b))).neighbours
      rw [hReprB]
      exact (hAgree x hx).symm
    · change x ∈ (W i).neighbours ↔ x ∈ (W (sigma (pi i))).neighbours
      rw [hRepr i hi]
  have hAt : lowerPhysical_readAge W s = C := by
    rw [lowerPhysical_readAge_agree_below W (fun i => R (pi i)) s hSame,
      lowerPhysical_readAge_map R s pi,hConstant s hms hsH.le]
  have hAfterLe : AgeLe (lowerPhysical_readAge W (s+1)) D := by
    have ha := lowerPhysical_readAge_antitone W s (s+1) (by omega)
    rw [hAt] at ha
    intro T
    by_cases he : T = J
    · subst T
      change lowerPhysical_readAge W (s+1) J ≤ integerAgeLowerAt n 4 C J 2 J
      simp only [integerAgeLowerAt,if_pos rfl]
      exact le_min (ha J)
        (lowerPhysical_readAge_positive_singleton_le_two W (s+1) s b (by omega) hPos)
    · simpa only [D,integerAgeLowerAt,if_neg he] using ha T
  refine ⟨s,hms,hsH,hAgree,hNeg,hPos,?_,?_⟩
  · intro k hmk hks
    exact hConstant k hmk (hks.trans hsH.le)
  · intro k hsk hkH
    have ha := lowerPhysical_readAge_antitone W (s+1) k hsk
    have hb := lowerPhysical_readAge_antitone W k H hkH
    change lowerPhysical_readAge W H = D at hEnd
    rw [hEnd] at hb
    change lowerPhysical_readAge W k = D
    funext T
    exact le_antisymm ((ha T).trans (hAfterLe T)) (hb T)

end Kk
