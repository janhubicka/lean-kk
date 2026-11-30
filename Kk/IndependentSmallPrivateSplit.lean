import Kk.NonedgeLowerSplit
import Kk.CanonicalAgeSortPullback
import Kk.CanonicalAgeExtraBound
import Kk.IntegerAgeCoverUnitDrop
import Mathlib.Tactic

/-!
# Full canonical age of private splits on arbitrary finite K4 fronts

The algebra is independent of the finite counting machine. All
mixed supports survive unchanged except for the singleton of
the distinguished daughter, which is capped at two.
-/

namespace Kk
open HensonOneType

/-- Capping a singleton at two does not lower any other canonical
capacity in a genuine K4 age. This includes supports of size three. -/
theorem k4_canonical_singleton_cap_two (d : Nat)
    (F : IntegerGraphSupport d 4 → Nat) (hF : IsIntegerGraphAge d 4 F)
    (j : Fin d) :
    integerGraphAgeCanonical d 4
      (integerAgeLowerAt d 4 F (trackFSingletonSupport d 4 j (by decide)) 2) =
    integerAgeLowerAt d 4 F (trackFSingletonSupport d 4 j (by decide)) 2 := by
  classical
  let J := trackFSingletonSupport d 4 j (by decide)
  let B := integerAgeLowerAt d 4 F J 2
  change integerGraphAgeCanonical d 4 B = B
  by_cases hLow : F J ≤ 2
  · have hB : B = F := by
      funext T
      by_cases hTJ : T = J
      · subst T
        simp [B,integerAgeLowerAt,Nat.min_eq_left hLow]
      · simp [B,integerAgeLowerAt,hTJ]
    rw [hB]
    exact integerGraphAgeCanonical_fixed_of_age d 4 F hF
  · have hMax : F J = 3 := by
      have hh := (hF.1 J).2
      omega
    have hAt (T : IntegerGraphSupport d 4) (hj : j ∈ T.1) : F T = 3 := by
      have hSub : J.1 ⊆ T.1 := by
        change ({j} : Finset (Fin d)) ⊆ T.1
        exact Finset.singleton_subset_iff.mpr hj
      have hMon := integerGraphAge_monotone d 4 F hF J T hSub
      have hCap := (hF.1 T).2
      omega
    funext T
    apply le_antisymm (integerGraphAgeCanonical_le_raw d 4 B T)
    by_cases hTJ : T = J
    · subst T
      have hPred : F J-1 = 2 := by omega
      have hClip := integerGraphAgeCanonical_clip_pred_at d 4 F hF J
      rw [hPred] at hClip
      change integerGraphAgeCanonical d 4 B J = 2 at hClip
      rw [hClip]
      change min (F J) 2 ≤ (2 : Nat)
      exact min_le_right _ _
    · have hBT : B T = F T := by simp [B,integerAgeLowerAt,hTJ]
      rw [hBT]
      by_cases hj : j ∈ T.1
      · have hOther : ∃ k ∈ T.1, k ≠ j := by
          by_contra hn
          apply hTJ
          apply Subtype.ext
          change T.1 = {j}
          apply Finset.eq_singleton_iff_unique_mem.mpr
          refine ⟨hj,?_⟩
          intro k hk
          by_contra hne
          exact hn ⟨k,hk,hne⟩
        obtain ⟨k,hk,hkj⟩ := hOther
        let a : Fin d → Fin 4 := fun i =>
          ⟨(if i = j then 2 else 0)+(if i = k then 1 else 0),by
            split_ifs <;> decide⟩
        have hSum : (Finset.univ.sum (fun i : Fin d => (a i).val)) = 3 := by
          change Finset.univ.sum (fun i : Fin d =>
            (if i = j then (2 : Nat) else 0)+(if i = k then 1 else 0)) = 3
          simp [Finset.sum_add_distrib,Finset.sum_ite_eq']
        let w : IntegerCliqueWeights d 4 := ⟨a,by rw [hSum]⟩
        have hMass (U : IntegerGraphSupport d 4) :
            integerCliqueOnSupport w U =
              (if j ∈ U.1 then 2 else 0)+(if k ∈ U.1 then 1 else 0) := by
          change U.1.sum (fun i =>
            (if i = j then (2 : Nat) else 0)+(if i = k then 1 else 0)) = _
          simp [Finset.sum_add_distrib,Finset.sum_ite_eq']
        have hFeasible : WitnessRespects integerCliqueOnSupport B w := by
          intro U
          rw [hMass]
          by_cases hUJ : U = J
          · subst U
            have hBJ : B J = 2 := by
              change integerAgeLowerAt d 4 F J 2 J = 2
              simp only [integerAgeLowerAt,if_pos rfl,hMax]
              decide
            rw [hBJ]
            change (if j ∈ ({j} : Finset (Fin d)) then 2 else 0) +
              (if k ∈ ({j} : Finset (Fin d)) then 1 else 0) ≤ 2
            simp [hkj]
          · have hBU : B U = F U := by simp [B,integerAgeLowerAt,hUJ]
            rw [hBU]
            by_cases hju : j ∈ U.1
            · rw [hAt U hju,if_pos hju]
              split_ifs <;> decide
            · rw [if_neg hju]
              have hPos := (hF.1 U).1
              split_ifs <;> omega
        have hSat : integerCliqueOnSupport w T = F T := by
          rw [hMass,if_pos hj,if_pos hk,hAt T hj]
        rw [← hSat]
        exact witnessValue_le_canonical integerCliqueOnSupport B w hFeasible T
      · have hEq : integerGraphAgeCanonical d 4 B T = F T := by
          apply integerGraphAgeCanonical_single_bound_locality d 4 (by decide)
            F hF J T 2
          intro U hUJ hUT
          obtain ⟨i,hi⟩ := U.2.1
          have hij : i = j := by
            have h := hUJ hi
            change i ∈ ({j} : Finset (Fin d)) at h
            exact Finset.mem_singleton.mp h
          exact False.elim (hj (hij ▸ hUT hi))
        rw [hEq]

/-- The clipped age is itself genuine. No separate canonicality
assumption on the new split profile is needed. -/
theorem k4_singleton_cap_two_is_age (d : Nat)
    (F : IntegerGraphSupport d 4 → Nat) (hF : IsIntegerGraphAge d 4 F)
    (j : Fin d) :
    IsIntegerGraphAge d 4
      (integerAgeLowerAt d 4 F (trackFSingletonSupport d 4 j (by decide)) 2) := by
  let J := trackFSingletonSupport d 4 j (by decide)
  let B := integerAgeLowerAt d 4 F J 2
  have hOne : AgeLe (fun _ => 1) B := by
    intro T
    by_cases hTJ : T = J
    · subst T
      simpa [B,integerAgeLowerAt] using le_min (hF.1 J).1 (by decide : 1 ≤ 2)
    · simpa [B,integerAgeLowerAt,hTJ] using (hF.1 T).1
  have h := integerGraphAgeCanonical_is_age d 4 B (fun _ => 1)
    (integerGraphAge_const_one_is_age d 4 (by decide)) hOne
  rw [show integerGraphAgeCanonical d 4 B = B from
    k4_canonical_singleton_cap_two d F hF j] at h
  exact h

/-- The exact raw common pool for any support containing a zero-padded
coordinate. The private new bits can only affect its own singleton. -/
theorem lowerPhysical_private_split_pool
    {d e : Nat} (m H : Nat) (E : Nat → Nat → Bool)
    (u : Fin d → HensonOneType 4 E) (w : Fin e → HensonOneType 4 E)
    (pi : Fin e → Fin d) (j : Fin e)
    (hmH : m ≤ H) (hu : ∀ i, (u i).level = m)
    (hExt : ∀ i, u (pi i) ≤ w i)
    (hOther : ∀ i, i ≠ j → (w i).neighbours = (u (pi i)).neighbours)
    (T : IntegerGraphSupport e 4)
    (hT : T ≠ trackFSingletonSupport e 4 j (by decide)) :
    trackFCommonNeighbourPool e H (fun i => (w i).neighbours) T.1 =
      trackFCommonNeighbourPool d m (fun i => (u i).neighbours)
        (integerGraphSupportImage pi T).1 := by
  classical
  have hOtherMem : ∃ i ∈ T.1, i ≠ j := by
    by_contra hn
    apply hT
    apply Subtype.ext
    change T.1 = {j}
    obtain ⟨i,hi⟩ := T.2.1
    have hij : i = j := by by_contra hne; exact hn ⟨i,hi,hne⟩
    apply Finset.eq_singleton_iff_unique_mem.mpr
    refine ⟨hij ▸ hi,?_⟩
    intro k hk
    by_contra hne
    exact hn ⟨k,hk,hne⟩
  obtain ⟨i,hi,hij⟩ := hOtherMem
  ext x
  simp only [trackFCommonNeighbourPool,Finset.mem_filter,Finset.mem_range]
  change (x < H ∧ ∀ i ∈ T.1, x ∈ (w i).neighbours) ↔
    (x < m ∧ ∀ k ∈ T.1.image pi, x ∈ (u k).neighbours)
  constructor
  · rintro ⟨_,hAll⟩
    have hxOld : x ∈ (u (pi i)).neighbours := by
      have h := hAll i hi
      rwa [hOther i hij] at h
    have hxm : x < m := by
      have h := (u (pi i)).below x hxOld
      rwa [hu (pi i)] at h
    refine ⟨hxm,?_⟩
    intro k hk
    obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp hk
    exact ((hExt l).2 x (by rw [hu (pi l)]; exact hxm)).mpr (hAll l hl)
  · rintro ⟨hxm,hAll⟩
    refine ⟨hxm.trans_le hmH,?_⟩
    intro l hl
    exact ((hExt l).2 x (by rw [hu (pi l)]; exact hxm)).mp
      (hAll (pi l) (Finset.mem_image.mpr ⟨l,hl,rfl⟩))

/-- Arbitrary-position private source refinement has exactly the
full split canonical profile, including all joint supports. -/
theorem lowerPhysical_private_split_age
    {d e : Nat} (m H : Nat) (E : Nat → Nat → Bool)
    (u : Fin d → HensonOneType 4 E) (w : Fin e → HensonOneType 4 E)
    (pi : Fin e → Fin d) (j : Fin e)
    (hmH : m ≤ H) (hu : ∀ i, (u i).level = m)
    (hw : ∀ i, (w i).level = H)
    (hExt : ∀ i, u (pi i) ≤ w i)
    (hOther : ∀ i, i ≠ j → (w i).neighbours = (u (pi i)).neighbours)
    (hRank : rank (w j)+1 = min (rank (u (pi j))+1) 2) :
    trackFPhysicalFrontCanonicalAge e 4 H E w =
      integerAgeLowerAt e 4
        (fun T => trackFPhysicalFrontCanonicalAge d 4 m E u
          (integerGraphSupportImage pi T))
        (trackFSingletonSupport e 4 j (by decide)) 2 := by
  classical
  let B : IntegerGraphSupport d 4 → Nat := fun T =>
    trackFCommonRawAge d 4 m E (fun i => (u i).neighbours) T.1
  let C : IntegerGraphSupport e 4 → Nat := fun T => B (integerGraphSupportImage pi T)
  let J := trackFSingletonSupport e 4 j (by decide)
  have hRaw : (fun T : IntegerGraphSupport e 4 =>
      trackFCommonRawAge e 4 H E (fun i => (w i).neighbours) T.1) =
      integerAgeLowerAt e 4 C J 2 := by
    funext T
    by_cases he : T = J
    · subst T
      have hImage : integerGraphSupportImage pi J =
          trackFSingletonSupport d 4 (pi j) (by decide) := by
        apply Subtype.ext
        change ({j} : Finset (Fin e)).image pi = {pi j}
        simp
      change trackFCommonRawAge e 4 H E (fun i => (w i).neighbours) {j} = _
      rw [lowerPhysical_rawSingleton_rank e H E w hw j]
      unfold integerAgeLowerAt
      rw [if_pos rfl]
      change rank (w j)+1 = min (B (integerGraphSupportImage pi J)) 2
      rw [hImage]
      change rank (w j)+1 = min
        (trackFCommonRawAge d 4 m E (fun i => (u i).neighbours) {pi j}) 2
      rw [lowerPhysical_rawSingleton_rank d m E u hu (pi j)]
      exact hRank
    · rw [show integerAgeLowerAt e 4 C J 2 T = C T by simp [integerAgeLowerAt,he]]
      change 3-finiteDirectedCliqueCapacity E
        (trackFCommonNeighbourPool e H (fun i => (w i).neighbours) T.1) =
        3-finiteDirectedCliqueCapacity E
          (trackFCommonNeighbourPool d m (fun i => (u i).neighbours)
            (integerGraphSupportImage pi T).1)
      rw [lowerPhysical_private_split_pool m H E u w pi j hmH hu hExt hOther T he]
  have hMono : TrackFRawSupportMonotone d 4 B := by
    intro S T hST
    exact trackFCommonRawAge_mono_support d 4 m E
      (fun i => (u i).neighbours) S.1 T.1 hST
  have hC : integerGraphAgeCanonical e 4 C =
      fun T => trackFPhysicalFrontCanonicalAge d 4 m E u
        (integerGraphSupportImage pi T) := by
    funext T
    exact integerGraphAgeCanonical_pullback_mono pi (by decide) B hMono T
  have hOld := trackFActualFront_canonical_is_integer_graph_age d 4 m (by decide) E u hu
  have hPulled := isIntegerGraphAge_pullback pi (by decide)
    (trackFPhysicalFrontCanonicalAge d 4 m E u) hOld
  unfold trackFPhysicalFrontCanonicalAge at *
  rw [hRaw,integerGraphAgeCanonical_lowerAt_canonical,hC]
  exact k4_canonical_singleton_cap_two e _ hPulled j

end Kk
