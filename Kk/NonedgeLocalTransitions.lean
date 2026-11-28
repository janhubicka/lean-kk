import Kk.ResolvedEventDescriptor
import Kk.NonedgeDiaryBlock
import Kk.IntegerAgeUniversalProperties
import Mathlib.Tactic

/-!
# The two-sort local transition formulas

The finite machine's profile transitions are recovered from genuine
canonical ages and actual isolated event blocks. Saturated independent
coding includes the MIXED support, not just its singleton capacity.
-/

namespace Kk.NonedgeHistory
open NonedgeProfileBridge

set_option maxHeartbeats 2000000

theorem markerPairClip_canonical (p : Bounds) (hp : IsProfile p)
    (right : Bool) :
    integerGraphAgeCanonical 2 4
      (rawCliqueBlockBound 4 1 (toAge p)
        (if right then rightSupport else leftSupport)) =
      toAge (markerPairClip p right) := by
  have hProfile := markerPairClip_profile p right hp
  rw [← integerGraphAgeCanonical_fixed_of_age 2 4 _
    ((toAge_is_age_iff (markerPairClip p right)).mpr hProfile)]
  apply integerGraphAgeCanonical_eq_of_respects_iff
  intro w
  rw [integerWitnessRespects_rawCliqueBlock_iff,
    weights_feasible_iff,weights_feasible_iff,markerPairClip_feasible]
  cases right <;> simp

theorem splitProfile_canonical (r : Rank) :
    integerGraphAgeCanonical 2 4
      (rawCliqueBlockBound 4 1 (toAge (r,r,r)) rightSupport) =
      toAge (splitProfile r) := by
  have hp : IsProfile (r,r,r) := by
    unfold IsProfile leftCapacity rightCapacity jointCapacity
    simp
  exact markerPairClip_canonical (r,r,r) hp true

/-- Equal pre-old columns give the literal duplicated unary profile.
The actual joint support counts multiplicity, not two independent
copies of the capacity. -/
theorem equalColumns_pairAge (E : Nat → Nat → Bool)
    (P : Finset Nat) (v w : Nat)
    (hCol : ∀ p ∈ P, E p v = E p w)
    (F : Support → Nat)
    (hF : F = resolvedTargetAge E 4 P (![v,w] : Fin 2 → Nat))
    (hAge : IsIntegerGraphAge 2 4 F) :
    ∃ r : Rank, F = toAge (r,r,r) := by
  classical
  let target : Fin 2 → Nat := ![v,w]
  let B : IntegerGraphSupport 2 4 → Nat :=
    finiteOldColumnRawBound E 4 2 P (fun p i => E p (target i))
  have hBits (p : Nat) (hp : p ∈ P) (i : Fin 2) :
      E p (target i) = E p v := by
    fin_cases i
    · rfl
    · exact (hCol p hp).symm
  have hPool (T : Support) : oldSupportCommonNeighbourPool P
      (fun p i => E p (target i)) T.1 = P.filter (fun p => E p v = true) := by
    ext p
    simp only [oldSupportCommonNeighbourPool,Finset.mem_filter]
    constructor
    · rintro ⟨hp,hAll⟩
      obtain ⟨i,hi⟩ := T.2.1
      exact ⟨hp,(hBits p hp i).symm.trans (hAll i hi)⟩
    · rintro ⟨hp,hpBit⟩
      exact ⟨hp,fun i _ => (hBits p hp i).trans hpBit⟩
  have hRaw : ∀ T U : Support, B T = B U := by
    intro T U
    change 4-1-finiteDirectedCliqueCapacity E
        (oldSupportCommonNeighbourPool P (fun p i => E p (target i)) T.1) =
      4-1-finiteDirectedCliqueCapacity E
        (oldSupportCommonNeighbourPool P (fun p i => E p (target i)) U.1)
    rw [hPool T,hPool U]
  have hCanonical : F = integerGraphAgeCanonical 2 4 B := hF
  let r := rankOfCapacity (F leftSupport) (hAge.1 leftSupport)
  have hLeft : capacity r = F leftSupport := capacity_rankOfCapacity _ _
  have hBound : F leftSupport ≤ B leftSupport := by
    rw [hCanonical]
    exact integerGraphAgeCanonical_le_raw 2 4 B leftSupport
  have hProf : IsProfile (r,r,r) := by
    unfold IsProfile leftCapacity rightCapacity jointCapacity
    simp
  have hLe : AgeLe (toAge (r,r,r)) B := by
    intro T
    rw [hRaw T leftSupport]
    rcases support_cases T with rfl | rfl | rfl <;>
      simpa [leftCapacity,rightCapacity,jointCapacity,hLeft] using hBound
  have hGe := integerGraphAgeCanonical_greatest 2 4 B (toAge (r,r,r))
    ((toAge_is_age_iff _).mpr hProf) hLe
  -- A constant raw bound need not equal the canonical value of a
  -- singleton in general. Here a mass entirely on the left attains
  -- any raw value up to three, and the raw bound is already <= three.
  have hBcap : B leftSupport ≤ 3 := by
    change 4-1-finiteDirectedCliqueCapacity E _ ≤ 3
    omega
  have hUpper : B leftSupport ≤ F leftSupport := by
    let a := B leftSupport
    let z := weightsOfPair a 0 (by simpa [a] using hBcap)
    have hz : WitnessRespects integerCliqueOnSupport B z := by
      intro T
      rw [hRaw T leftSupport]
      rcases support_cases T with rfl | rfl | rfl
      · simp [z,support_weight_left,a]
      · simp [z,support_weight_right]
      · simp [z,support_weight_joint,a]
    have h : integerCliqueOnSupport z leftSupport ≤
        integerGraphAgeCanonical 2 4 B leftSupport :=
      witnessValue_le_canonical integerCliqueOnSupport B z hz leftSupport
    rw [← hCanonical] at h
    simpa [z,support_weight_left,a] using h
  refine ⟨r,?_⟩
  funext T
  apply Nat.le_antisymm
  · have hu : F T ≤ B T := by
      rw [hCanonical]
      exact integerGraphAgeCanonical_le_raw 2 4 B T
    rw [hRaw T leftSupport] at hu
    rcases support_cases T with rfl | rfl | rfl <;>
      simpa [leftCapacity,rightCapacity,jointCapacity,hLeft] using hu.trans hUpper
  · rw [hCanonical]
    exact hGe T

end Kk.NonedgeHistory

namespace Kk
open NonedgeProfileBridge

set_option maxHeartbeats 2000000

/-- Every actual genuine split of two equal old columns, oriented
negative then positive, has exactly the machine's split profile. -/
theorem ResolvedEventCertificate.nonedge_first_split {W : Set Nat} {r : Nat}
    {e : ResolvedEvent} (h : ResolvedEventCertificate W r e)
    (hKind : e.kind = .marker) (v w : Nat) (hv : v ∈ W) (hw : w ∈ W)
    (hOld : ∀ p ∈ e.preOld, e.edge p v = e.edge p w)
    (hNeg : ∀ q ∈ e.block, e.edge q v = false)
    (hPos : ∀ q ∈ e.block, e.edge q w = true) :
    ∃ a : NonedgeHistory.Rank,
      resolvedTargetAge e.edge 4 e.preOld (![v,w] : Fin 2 → Nat) =
        toAge (a,a,a) ∧
      resolvedTargetAge e.edge 4 e.postOld (![v,w] : Fin 2 → Nat) =
        toAge (NonedgeHistory.splitProfile a) := by
  let target : Fin 2 → Nat := ![v,w]
  have ht : ∀ i, target i ∈ W := by
    intro i
    fin_cases i
    · exact hv
    · exact hw
  let F := resolvedTargetAge e.edge 4 e.preOld target
  obtain ⟨a,ha⟩ := NonedgeHistory.equalColumns_pairAge
    e.edge e.preOld v w hOld F rfl (h.preTargetAge_is_age target ht)
  obtain ⟨q,hq⟩ := h.marker_block_singleton hKind
  have hLen : e.block.length = 1 := by simp [hq]
  have hLink : ∀ p ∈ e.block, ∀ i, e.edge p (target i) = decide (i ∈ rightSupport.1) := by
    intro p hp i
    fin_cases i
    · simpa [target,rightSupport] using hNeg p hp
    · simpa [target,rightSupport] using hPos p hp
  have hClip := h.aux_targetAge_clip (by rw [hKind]; decide) target rightSupport hLink
  change resolvedTargetAge e.edge 4 e.postOld target =
    integerGraphAgeCanonical 2 4 (rawCliqueBlockBound 4 e.block.length F rightSupport) at hClip
  rw [hLen,ha,NonedgeHistory.splitProfile_canonical] at hClip
  exact ⟨a,ha,hClip⟩

/-- A private marker after the first split can be positive on at most
one of the two distinct old classes. The literal marker effect is
one singleton clipping, a legal pair cover or equality. -/
theorem ResolvedEventCertificate.nonedge_marker_after_split {W : Set Nat} {r : Nat}
    {e : ResolvedEvent} (h : ResolvedEventCertificate W r e)
    (hKind : e.kind = .marker) (v w : Nat) (hv : v ∈ W) (hw : w ∈ W)
    (hDistinct : ∃ p ∈ e.preOld, e.edge p v ≠ e.edge p w) :
    let target : Fin 2 → Nat := ![v,w]
    let upper := resolvedTargetAge e.edge 4 e.preOld target
    let lower := resolvedTargetAge e.edge 4 e.postOld target
    lower = upper ∨
      ∃ p : NonedgeHistory.Bounds, ∃ right : Bool,
        NonedgeHistory.IsProfile p ∧
        upper = toAge p ∧ lower = toAge (NonedgeHistory.markerPairClip p right) ∧
        NonedgeHistory.Covers (NonedgeHistory.markerPairClip p right) p ∧
        ∀ q ∈ e.block, ∀ i,
          e.edge q (target i) = decide (i ∈ (if right then rightSupport else leftSupport).1) := by
  classical
  dsimp only
  let target : Fin 2 → Nat := ![v,w]
  let upper := resolvedTargetAge e.edge 4 e.preOld target
  let lower := resolvedTargetAge e.edge 4 e.postOld target
  have ht : ∀ i, target i ∈ W := by
    intro i
    fin_cases i
    · exact hv
    · exact hw
  obtain ⟨q,hq⟩ := h.marker_block_singleton hKind
  have hqMem : q ∈ e.block := by simp [hq]
  have hNotBoth : ¬ (e.edge q v = true ∧ e.edge q w = true) := by
    rintro ⟨hV,hW⟩
    obtain ⟨p,hp,hNe⟩ := hDistinct
    exact hNe (h.marker_positive_same_old hKind q hqMem v w hv hw hV hW p hp)
  obtain ⟨p,⟨hp,hUpper⟩,_⟩ := exists_unique_profile upper (h.preTargetAge_is_age target ht)
  by_cases hSame : lower = upper
  · exact Or.inl hSame
  · right
    have hOne : ∃ right : Bool, ∀ a ∈ e.block, ∀ i : Fin 2,
        e.edge a (target i) = decide (i ∈ (if right then rightSupport else leftSupport).1) := by
      cases hV : e.edge q v <;> cases hW : e.edge q w
      · exfalso
        apply hSame
        apply h.aux_targetAge_zero_neutral target
        intro a ha i
        have he : a = q := by simpa [hq] using ha
        subst a
        fin_cases i
        · exact hV
        · exact hW
      · refine ⟨true,?_⟩
        intro a ha i
        have he : a = q := by simpa [hq] using ha
        subst a
        fin_cases i <;> simp [target,rightSupport,hV,hW]
      · refine ⟨false,?_⟩
        intro a ha i
        have he : a = q := by simpa [hq] using ha
        subst a
        fin_cases i <;> simp [target,leftSupport,hV,hW]
      · exact False.elim (hNotBoth ⟨hV,hW⟩)
    obtain ⟨right,hBits⟩ := hOne
    have hClip := h.aux_targetAge_clip (by rw [hKind]; decide) target
      (if right then rightSupport else leftSupport) hBits
    change lower = integerGraphAgeCanonical 2 4
      (rawCliqueBlockBound 4 e.block.length upper
        (if right then rightSupport else leftSupport)) at hClip
    have hLen : e.block.length = 1 := by simp [hq]
    rw [hLen,← hUpper,NonedgeHistory.markerPairClip_canonical p hp right] at hClip
    refine ⟨p,right,hp,hUpper.symm,hClip,?_,hBits⟩
    rcases NonedgeHistory.markerPairClip_cover_or_eq p right hp with he | hc
    · exact False.elim (hSame (hClip.trans ((congrArg toAge he).trans hUpper)))
    · exact hc

/-- Saturation plus a singleton coded class and its nonadjacency to a
surviving class force the joint capacity to equal the survivor capacity.
This is the mixed-support premise of an independent coding transition. -/
theorem ResolvedLiveStage.saturatedCode_independent_joint {d : Nat}
    {W : Set Nat} {sort : Nat → Fin d} (s : ResolvedLiveStage d 4 W sort)
    (r v : Nat) (hr : r ∈ W) (hv : v ∈ W) (hne : v ≠ r)
    (hSat : s.oldAge = s.futureAge)
    (hSingleton : ∀ x ∈ W, sort x = sort r → x = r)
    (hConst : ∀ x ∈ W, ∀ y ∈ W, sort x = sort y → s.edge r x = s.edge r y)
    (hNonedge : s.edge r v = false)
    (T U : IntegerGraphSupport d 4)
    (hT : T.1 = {sort r,sort v}) (hU : U.1 = {sort v}) :
    s.oldAge T = s.oldAge U := by
  classical
  rw [hSat]
  change resolvedActualAge s.edge 4 W sort T = resolvedActualAge s.edge 4 W sort U
  have hVU : sort v ≠ sort r := fun he => hne (hSingleton v hv he)
  have hOne : 1 ≤ resolvedActualAge s.edge 4 W sort U := by
    have hClique : IsDirectedCliqueOn s.edge ({v} : Finset Nat) := by
      intro x hx y hy hxy
      exact False.elim (hxy ((Finset.mem_singleton.mp hx).trans (Finset.mem_singleton.mp hy).symm))
    have hh := resolvedActualAge_count_le s.edge W sort ({v} : Finset Nat)
      (by simp) (by intro x hx; exact (Finset.mem_singleton.mp hx).symm ▸ hv) hClique U
    have hf : ({v} : Finset Nat).filter (fun x => sort x ∈ U.1) = {v} := by
      ext x
      simp only [Finset.mem_filter,Finset.mem_singleton]
      constructor
      · exact And.left
      · intro hx
        subst x
        exact ⟨rfl,by rw [hU]; simp⟩
    rw [hf,Finset.card_singleton] at hh
    exact hh
  apply Nat.le_antisymm
  · obtain ⟨C,hSmall,hMem,hClique,hCard⟩ :=
      resolvedActualAge_attained_supported s.edge W sort (by decide) T
    rw [← hCard]
    by_cases hrC : r ∈ C
    · have hSub : C ⊆ ({r} : Finset Nat) := by
        intro x hx
        apply Finset.mem_singleton.mpr
        by_contra he
        have hX := (hMem x hx).2
        rw [hT] at hX
        rcases Finset.mem_insert.mp hX with hX | hX
        · exact he (hSingleton x (hMem x hx).1 hX)
        · have hXV := Finset.mem_singleton.mp hX
          have hEdge := hClique r hrC x hx (Ne.symm he)
          rw [hConst x (hMem x hx).1 v hv hXV,hNonedge] at hEdge
          cases hEdge
      have hSmallC : C.card ≤ 1 := by simpa using Finset.card_le_card hSub
      exact hSmallC.trans hOne
    · have hUall : ∀ x ∈ C, sort x ∈ U.1 := by
        intro x hx
        have hX := (hMem x hx).2
        rw [hT] at hX
        rcases Finset.mem_insert.mp hX with hX | hX
        · exact False.elim (hrC (hSingleton x (hMem x hx).1 hX ▸ hx))
        · rwa [hU]
      have hh := resolvedActualAge_count_le s.edge W sort C hSmall
        (fun x hx => (hMem x hx).1) hClique U
      have hf : C.filter (fun x => sort x ∈ U.1) = C := by
        ext x
        simp only [Finset.mem_filter]
        exact ⟨And.left,fun hx => ⟨hx,hUall x hx⟩⟩
      rwa [hf] at hh
  · obtain ⟨C,hSmall,hMem,hClique,hCard⟩ :=
      resolvedActualAge_attained_supported s.edge W sort (by decide) U
    rw [← hCard]
    have hTall : ∀ x ∈ C, sort x ∈ T.1 := by
      intro x hx
      have hX := (hMem x hx).2
      rw [hU] at hX
      rw [hT]
      exact Finset.mem_insert_of_mem hX
    have hh := resolvedActualAge_count_le s.edge W sort C hSmall
      (fun x hx => (hMem x hx).1) hClique T
    have hf : C.filter (fun x => sort x ∈ T.1) = C := by
      ext x
      simp only [Finset.mem_filter]
      exact ⟨And.left,fun hx => ⟨hx,hTall x hx⟩⟩
    rwa [hf] at hh

/-- Exact legality data at a native selected coding event with two
independent live terminals (coded terminal first). -/
theorem ResolvedEventCertificate.nonedge_code_left_profile {W : Set Nat} {r : Nat}
    {e : ResolvedEvent} (h : ResolvedEventCertificate W r e)
    (hKind : e.kind = .code) (v : Nat) (hv : v ∈ W) (hne : v ≠ r)
    (hNonedge : e.edge r v = false) :
    ∃ p : NonedgeHistory.Bounds,
      NonedgeHistory.IsProfile p ∧
      resolvedTargetAge e.edge 4 e.preOld (![r,v] : Fin 2 → Nat) = toAge p ∧
      NonedgeHistory.leftCapacity p = 1 ∧
      NonedgeHistory.jointCapacity p = NonedgeHistory.rightCapacity p := by
  classical
  cases h with
  | marker => simp at hKind
  | cover => simp at hKind
  | code s hr hSat hExact hSingleton hConst =>
      rename_i d sort
      let target : Fin 2 → Nat := ![r,v]
      have ht : ∀ i, target i ∈ W := by
        intro i
        fin_cases i
        · exact hr
        · exact hv
      let F := resolvedTargetAge s.edge 4 s.old target
      have hAge := resolvedTargetAge_is_age_of_live s.edge s.old W target ht
        s.separated s.sym s.free
      obtain ⟨p,⟨hp,hF⟩,_⟩ := exists_unique_profile F hAge
      let pi : Fin 2 → Fin d := fun i => sort (target i)
      have hL : (integerGraphSupportImage pi leftSupport : IntegerGraphSupport d 4).1 =
          {sort r} := by simp [integerGraphSupportImage,leftSupport,pi,target]
      have hR : (integerGraphSupportImage pi rightSupport : IntegerGraphSupport d 4).1 =
          {sort v} := by simp [integerGraphSupportImage,rightSupport,pi,target]
      have hJ : (integerGraphSupportImage pi jointSupport : IntegerGraphSupport d 4).1 =
          {sort r,sort v} := by simp [integerGraphSupportImage,jointSupport,pi,target]
      have hLeft := s.saturatedCode_singleton_capacity r hr hSat hSingleton
        (integerGraphSupportImage pi leftSupport) hL
      have hJoint := s.saturatedCode_independent_joint r v hr hv hne hSat
        hSingleton hConst hNonedge (integerGraphSupportImage pi jointSupport)
        (integerGraphSupportImage pi rightSupport) hJ hR
      have hPull (T : Support) : F T = s.oldAge (integerGraphSupportImage pi T) :=
        s.targetAge_pullback target ht (by decide) T
      refine ⟨p,hp,hF.symm,?_,?_⟩
      · have hVal := congrFun hF leftSupport
        rw [hPull leftSupport,hLeft] at hVal
        simpa using hVal
      · have hValJ := congrFun hF jointSupport
        have hValR := congrFun hF rightSupport
        rw [hPull jointSupport] at hValJ
        rw [hPull rightSupport] at hValR
        simpa using hValJ.trans (hJoint.trans hValR.symm)

end Kk
