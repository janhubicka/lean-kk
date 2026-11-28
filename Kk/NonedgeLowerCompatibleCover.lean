import Kk.NonedgeLowerCoverThreshold
import Kk.TrackFPhysicalNumericAgeFromClasses
import Kk.TrackFRawCoverColumn
import Mathlib.Tactic

/-!
# Direct lower-bound cover realization: singleton essential support

The rank-large actual coding fibre yields a genuine source refinement
with exactly one singleton rank drop. We keep all other source
neighbour sets literally unchanged by zero padding. The canonical
cover theorem then gives exactly the intended lower age, including
its mixed coordinates. Actual tuple synchronization transports that
age to a genuine compatible target checkpoint. No upper-envelope
construction or assumption that an embedding preserves event indices
is used.
-/

namespace Kk
open HensonOneType

/-- Read the literal singleton raw bound of a common-level front. -/
theorem lowerPhysical_rawSingleton_rank
    (d m : Nat) (E : Nat → Nat → Bool) (u : Fin d → HensonOneType 4 E)
    (hLevel : ∀ i, (u i).level = m) (j : Fin d) :
    trackFCommonRawAge d 4 m E (fun i => (u i).neighbours) {j} =
      rank (u j) + 1 := by
  have hBelow (i : Fin d) (x : Nat) (hx : x ∈ (u i).neighbours) : x < m := by
    simpa only [hLevel i] using (u i).below x hx
  have hSafe := (finitePoolCliqueCheck_false_iff_capacity_lt E 3 (u j).neighbours).mp
    (u j).safe
  unfold trackFCommonRawAge
  rw [trackFCommonNeighbourPool_singleton d m _ hBelow j]
  change 3 - finiteDirectedCliqueCapacity E (u j).neighbours =
    (3 - finiteDirectedCliqueCapacity E (u j).neighbours - 1) + 1
  omega

theorem lowerPhysical_singleton_rank
    (d m : Nat) (E : Nat → Nat → Bool) (u : Fin d → HensonOneType 4 E)
    (hLevel : ∀ i, (u i).level = m) (j : Fin d) :
    trackFPhysicalFrontCanonicalAge d 4 m E u
      (trackFSingletonSupport d 4 j (by decide)) = rank (u j)+1 := by
  let B : IntegerGraphSupport d 4 → Nat := fun T =>
    trackFCommonRawAge d 4 m E (fun i => (u i).neighbours) T.1
  have hMono : TrackFRawSupportMonotone d 4 B := by
    intro U V hUV
    exact trackFCommonRawAge_mono_support d 4 m E (fun i => (u i).neighbours)
      U.1 V.1 hUV
  have hCap : B (trackFSingletonSupport d 4 j (by decide)) ≤ 3 := by
    change 3 - finiteDirectedCliqueCapacity E _ ≤ 3
    omega
  exact (trackFCanonical_singleton_eq_raw d 4 (by decide) B hMono j hCap).trans
    (lowerPhysical_rawSingleton_rank d m E u hLevel j)

/-- Extension of distinct old types at one common level cannot merge them. -/
theorem lowerPhysical_front_injective_of_extension
    {d : Nat} {E : Nat → Nat → Bool} (m : Nat)
    (u w : Fin d → HensonOneType 4 E)
    (hLevel : ∀ i, (u i).level = m)
    (hInj : Function.Injective u) (hExt : ∀ i, u i ≤ w i) :
    Function.Injective w := by
  intro i j h
  apply hInj
  have hL : (u i).level = (u j).level := (hLevel i).trans (hLevel j).symm
  have hN : (u i).neighbours = (u j).neighbours := by
    ext x
    constructor
    · intro hx
      have hxi := (u i).below x hx
      have hxj : x < (u j).level := by rwa [← hL]
      exact ((hExt j).2 x hxj).mpr (h ▸ ((hExt i).2 x hxi).mp hx)
    · intro hx
      have hxj := (u j).below x hx
      have hxi : x < (u i).level := by rwa [hL]
      exact ((hExt i).2 x hxi).mpr (h.symm ▸ ((hExt j).2 x hxj).mp hx)
  have hEq (a b : HensonOneType 4 E) (hl : a.level = b.level)
      (hn : a.neighbours = b.neighbours) : a = b := by
    cases a
    cases b
    simp_all
  exact hEq (u i) (u j) hL hN

/-- If exactly one old sort is refined and all other neighbour sets
are unchanged, every common raw pool involving another sort is
literally unchanged. This permits arbitrary private new markers
in the refined sort, not only a single specially placed vertex. -/
theorem lowerPhysical_other_raw_unchanged
    (d m M : Nat) (E : Nat → Nat → Bool)
    (u w : Fin d → HensonOneType 4 E)
    (hLevel : ∀ i, (u i).level = m) (hNew : ∀ i, (w i).level = M)
    (hExt : ∀ i, u i ≤ w i) (j : Fin d)
    (hPrivate : ∀ i, i ≠ j → (w i).neighbours = (u i).neighbours)
    (T : IntegerGraphSupport d 4)
    (hOther : ¬ T.1 ⊆ ({j} : Finset (Fin d))) :
    trackFCommonRawAge d 4 M E (fun i => (w i).neighbours) T.1 =
      trackFCommonRawAge d 4 m E (fun i => (u i).neighbours) T.1 := by
  classical
  have hWitness : ∃ i ∈ T.1, i ≠ j := by
    by_contra hn
    push_neg at hn
    apply hOther
    intro i hi
    exact Finset.mem_singleton.mpr (hn i hi)
  obtain ⟨i,hi,hij⟩ := hWitness
  have hmM : m ≤ M := by
    have hh := (hExt i).1
    rwa [hLevel i,hNew i] at hh
  have hPool :
      trackFCommonNeighbourPool d M (fun i => (w i).neighbours) T.1 =
      trackFCommonNeighbourPool d m (fun i => (u i).neighbours) T.1 := by
    ext x
    simp only [trackFCommonNeighbourPool,Finset.mem_filter,Finset.mem_range]
    constructor
    · rintro ⟨_,hall⟩
      have hxU := hall i hi
      rw [hPrivate i hij] at hxU
      have hxm : x < m := by simpa only [hLevel i] using (u i).below x hxU
      refine ⟨hxm,?_⟩
      intro k hk
      exact ((hExt k).2 x (by simpa only [hLevel k] using hxm)).mpr (hall k hk)
    · rintro ⟨hxm,hall⟩
      refine ⟨hxm.trans_le hmM,?_⟩
      intro k hk
      exact ((hExt k).2 x (by simpa only [hLevel k] using hxm)).mp (hall k hk)
  unfold trackFCommonRawAge
  rw [hPool]

/-- An actual single-branch unit rank reduction realizes the complete
canonical singleton-essential cover, even when other canonical
support coordinates also decrease. -/
theorem lowerPhysical_singleton_cover_of_private_refinement
    (d m M : Nat) (E : Nat → Nat → Bool)
    (u w : Fin d → HensonOneType 4 E)
    (hLevel : ∀ i, (u i).level = m) (hNew : ∀ i, (w i).level = M)
    (hExt : ∀ i, u i ≤ w i) (j : Fin d)
    (hPrivate : ∀ i, i ≠ j → (w i).neighbours = (u i).neighbours)
    (hDrop : rank (w j)+1 = rank (u j))
    (lower upper : IntegerGraphSupport d 4 → Nat)
    (hCover : AgeCover (IsIntegerGraphAge d 4) lower upper)
    (hPrior : trackFPhysicalFrontCanonicalAge d 4 m E u = upper)
    (hAt : upper (trackFSingletonSupport d 4 j (by decide)) =
      lower (trackFSingletonSupport d 4 j (by decide))+1) :
    trackFPhysicalFrontCanonicalAge d 4 M E w = lower := by
  classical
  let T := trackFSingletonSupport d 4 j (by decide)
  let B : IntegerGraphSupport d 4 → Nat := fun U =>
    trackFCommonRawAge d 4 m E (fun i => (u i).neighbours) U.1
  let C : IntegerGraphSupport d 4 → Nat := fun U =>
    trackFCommonRawAge d 4 M E (fun i => (w i).neighbours) U.1
  have hOld : upper T = rank (u j)+1 :=
    (congrFun hPrior T).symm.trans (lowerPhysical_singleton_rank d m E u hLevel j)
  have hBR : B T = rank (u j)+1 := lowerPhysical_rawSingleton_rank d m E u hLevel j
  have hCR : C T = rank (w j)+1 := lowerPhysical_rawSingleton_rank d M E w hNew j
  have hAt' : upper T = lower T+1 := hAt
  have hRaw : C = trackFCodingRaw d 4 B T.1 (lower T) := by
    funext U
    by_cases hSub : U.1 ⊆ T.1
    · have hEq : U = T := by
        apply Subtype.ext
        apply Finset.Subset.antisymm hSub
        obtain ⟨i,hi⟩ := U.2.1
        have hij : i = j := Finset.mem_singleton.mp (hSub hi)
        intro x hx
        have hxj : x = j := Finset.mem_singleton.mp hx
        rw [hxj,← hij]
        exact hi
      subst U
      have hC : C T = lower T := by omega
      have hB : lower T ≤ B T := by omega
      simp only [trackFCodingRaw,Finset.Subset.refl,if_true]
      exact hC.trans (Nat.min_eq_right hB).symm
    · rw [trackFCodingRaw,if_neg hSub]
      exact lowerPhysical_other_raw_unchanged d m M E u w hLevel hNew hExt j
        hPrivate U hSub
  change integerGraphAgeCanonical d 4 C = lower
  rw [hRaw]
  exact trackFRawCoverColumn_exact d 4 B lower upper T hPrior hCover (by omega)

/-- A full compatible-front synchronization retains both source and
target extension data and their new numerical canonical ages. -/
theorem lowerPhysical_sync_checkpoint
    (d m cutoff : Nat) (Esrc Etgt : Nat → Nat → Bool)
    (hAvoid : ∀ bad, bad ∈ hensonForbiddenFamily 4 (by decide) →
      bad.Avoids (normalizedGraphModel Etgt))
    (e : Nat → Nat) (he : Function.Injective e)
    (hInduced : ∀ a b, a ≠ b → Esrc a b = Etgt (e a) (e b))
    (u : Fin d → HensonOneType 4 Esrc) (v : Fin d → HensonOneType 4 Etgt)
    (hLevel : ∀ i, (u i).level = m) (hInj : Function.Injective u)
    (hRank : ∀ i, rank (v i) = rank (u i))
    (hLarge : ∀ i, RankLargeness.Large rank
      (sourceCodingFibre (E := Esrc) Etgt e (v i)) (rank (u i)) (u i)) :
    ∃ H M : Nat, ∃ U : Fin d → HensonOneType 4 Esrc,
      ∃ V : Fin d → HensonOneType 4 Etgt,
      cutoff ≤ H ∧
      (∀ i, (U i).level = M ∧ u i ≤ U i ∧ rank (U i) = rank (u i)) ∧
      (∀ i, (V i).level = H ∧ v i ≤ V i ∧ rank (V i) = rank (U i) ∧
        RankLargeness.Large rank (sourceCodingFibre (E := Esrc) Etgt e (V i))
          (rank (U i)) (U i)) ∧
      Function.Injective U ∧ Function.Injective V ∧
      trackFPhysicalFrontCanonicalAge d 4 M Esrc U =
        trackFPhysicalFrontCanonicalAge d 4 m Esrc u ∧
      trackFPhysicalFrontCanonicalAge d 4 H Etgt V =
        trackFPhysicalFrontCanonicalAge d 4 m Esrc u := by
  obtain ⟨H,M,U,V,hCut,hU,hV,hVinj,_hPrivate,hRaw,hTests⟩ :=
    k4_sync_complete_tuple_canonical_class d m cutoff Esrc Etgt hAvoid
      e he hInduced u v hLevel hInj hRank hLarge
  have hSourceAge : trackFPhysicalFrontCanonicalAge d 4 M Esrc U =
      trackFPhysicalFrontCanonicalAge d 4 m Esrc u := by
    unfold trackFPhysicalFrontCanonicalAge
    apply congrArg (integerGraphAgeCanonical d 4)
    funext T
    exact (hRaw T.1 T.2.1).symm
  have hTargetAge :=
    trackFPhysical_numeric_age_eq_of_full_K4_tests d m H Esrc Etgt u V hLevel
      (fun i => (hV i).2.1) hTests
  refine ⟨H,M,U,V,hCut,hU,?_,?_,hVinj,hSourceAge,hTargetAge.symm⟩
  · intro i
    exact ⟨(hV i).2.1,(hV i).1,(hV i).2.2.1.trans (hU i).2.2.symm,
      (hV i).2.2.2⟩
  · exact lowerPhysical_front_injective_of_extension m u U hLevel hInj
      (fun i => (hU i).2.1)

/-- ACTUAL compatible realization of a singleton-essential cover.
The target may be any enumerated K4-free graph; all largeness is
on the genuine source coding fibres of the arbitrary induced map.
There is no independent lower-age endpoint assumption. -/
theorem lowerPhysical_compatible_singleton_cover
    (d m cutoff : Nat) (Esrc Etgt : Nat → Nat → Bool)
    (hAvoid : ∀ bad, bad ∈ hensonForbiddenFamily 4 (by decide) →
      bad.Avoids (normalizedGraphModel Etgt))
    (e : Nat → Nat) (he : Function.Injective e)
    (hInduced : ∀ a b, a ≠ b → Esrc a b = Etgt (e a) (e b))
    (u : Fin d → HensonOneType 4 Esrc) (v : Fin d → HensonOneType 4 Etgt)
    (hLevel : ∀ i, (u i).level = m) (hInj : Function.Injective u)
    (hRank : ∀ i, rank (v i) = rank (u i))
    (hLarge : ∀ i, RankLargeness.Large rank
      (sourceCodingFibre (E := Esrc) Etgt e (v i)) (rank (u i)) (u i))
    (j : Fin d) (lower upper : IntegerGraphSupport d 4 → Nat)
    (hCover : AgeCover (IsIntegerGraphAge d 4) lower upper)
    (hPrior : trackFPhysicalFrontCanonicalAge d 4 m Esrc u = upper)
    (hAt : upper (trackFSingletonSupport d 4 j (by decide)) =
      lower (trackFSingletonSupport d 4 j (by decide))+1) :
    ∃ H M : Nat, ∃ U : Fin d → HensonOneType 4 Esrc,
      ∃ V : Fin d → HensonOneType 4 Etgt,
      cutoff ≤ H ∧
      (∀ i, (U i).level = M ∧ u i ≤ U i) ∧
      (∀ i, (V i).level = H ∧ v i ≤ V i ∧ rank (V i) = rank (U i) ∧
        RankLargeness.Large rank (sourceCodingFibre (E := Esrc) Etgt e (V i))
          (rank (U i)) (U i)) ∧
      Function.Injective U ∧ Function.Injective V ∧
      trackFPhysicalFrontCanonicalAge d 4 M Esrc U = lower ∧
      trackFPhysicalFrontCanonicalAge d 4 H Etgt V = lower := by
  classical
  let T := trackFSingletonSupport d 4 j (by decide)
  have hOld : upper T = rank (u j)+1 :=
    (congrFun hPrior T).symm.trans (lowerPhysical_singleton_rank d m Esrc u hLevel j)
  have hAt' : upper T = lower T+1 := hAt
  have hPos : 0 < rank (u j) := by
    have hp := (hCover.lower_age.1 T).1
    omega
  obtain ⟨t,z,ht,hCut,hz,hDrop,hRanks,hZLarge⟩ :=
    k4_sourceCodingFibre_continue_drop_rank Esrc Etgt hAvoid e he hInduced
      (v j) cutoff (u j) hPos (hLarge j)
  have hmZ : m ≤ z.level := by simpa only [hLevel j] using hz.1
  let w (i : Fin d) : HensonOneType 4 Esrc :=
    if i = j then z else zeroPad (u i) z.level (by rw [hLevel i]; exact hmZ)
  let t' (i : Fin d) : HensonOneType 4 Etgt := if i = j then t else v i
  have hwj : w j = z := if_pos rfl
  have htj : t' j = t := if_pos rfl
  have hwOther (i : Fin d) (hi : i ≠ j) :
      w i = zeroPad (u i) z.level (by rw [hLevel i]; exact hmZ) := if_neg hi
  have htOther (i : Fin d) (hi : i ≠ j) : t' i = v i := if_neg hi
  have hwLevel (i : Fin d) : (w i).level = z.level := by
    by_cases hi : i = j
    · subst i; rw [hwj]
    · rw [hwOther i hi]; rfl
  have hwExt (i : Fin d) : u i ≤ w i := by
    by_cases hi : i = j
    · subst i; rw [hwj]; exact hz
    · rw [hwOther i hi]; exact le_zeroPad _ _ _
  have htExt (i : Fin d) : v i ≤ t' i := by
    by_cases hi : i = j
    · subst i; rw [htj]; exact ht
    · rw [htOther i hi]
  have hwRank (i : Fin d) : rank (t' i) = rank (w i) := by
    by_cases hi : i = j
    · subst i; rw [hwj,htj]; exact hRanks
    · rw [hwOther i hi,htOther i hi,rank_zeroPad]; exact hRank i
  have hwLarge (i : Fin d) : RankLargeness.Large rank
      (sourceCodingFibre (E := Esrc) Etgt e (t' i)) (rank (w i)) (w i) := by
    by_cases hi : i = j
    · subst i; rw [hwj,htj]; exact hZLarge
    · rw [htOther i hi,hwOther i hi,rank_zeroPad]
      exact RankLargeness.large_mono_cone rank
        (sourceCodingFibre (E := Esrc) Etgt e (v i)) (rank (u i)) (u i)
        (zeroPad (u i) z.level _) (le_zeroPad _ _ _) (hLarge i)
  have hAge := lowerPhysical_singleton_cover_of_private_refinement
    d m z.level Esrc u w hLevel hwLevel hwExt j
    (fun i hi => by rw [hwOther i hi]; rfl)
    (by rw [hwj]; exact hDrop) lower upper hCover hPrior hAt
  obtain ⟨H,M,U,V,hH,hU,hV,hUI,hVI,hUS,hVS⟩ :=
    lowerPhysical_sync_checkpoint d z.level cutoff Esrc Etgt hAvoid e he hInduced
      w t' hwLevel (lowerPhysical_front_injective_of_extension m u w hLevel hInj hwExt)
      hwRank hwLarge
  refine ⟨H,M,U,V,hH,?_,?_,hUI,hVI,hUS.trans hAge,hVS.trans hAge⟩
  · intro i
    exact ⟨(hU i).1,(hwExt i).trans (hU i).2.1⟩
  · intro i
    exact ⟨(hV i).1,(htExt i).trans (hV i).2.1,(hV i).2.2.1,(hV i).2.2.2⟩

end Kk
