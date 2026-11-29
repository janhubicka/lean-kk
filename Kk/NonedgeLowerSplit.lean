import Kk.NonedgeLowerJointCover
import Kk.NonedgeProfileBridge
import Kk.TrackFTargetLexOrderPersistence
import Kk.TrackFPairwiseTargetSeparation
import Mathlib.Tactic

/-!
# Actual split checkpoints for the direct nonedge lower bound

The compatible source/target construction uses real coding fibres and
a genuine source split. The separate chronological target theorem
identifies the split at the first *target* disagreement.
-/

namespace Kk
open HensonOneType NonedgeHistory NonedgeProfileBridge

theorem lowerPhysical_rank_add_capacity {E : Nat → Nat → Bool}
    (u : HensonOneType 4 E) :
    rank u + finiteDirectedCliqueCapacity E u.neighbours = 2 := by
  have hSafe := (finitePoolCliqueCheck_false_iff_capacity_lt E 3 u.neighbours).mp u.safe
  unfold rank finiteHensonTypeRank
  omega

theorem lowerPhysical_rank_le_one_of_mem {E : Nat → Nat → Bool}
    (u : HensonOneType 4 E) (q : Nat) (hq : q ∈ u.neighbours) :
    rank u ≤ 1 := by
  classical
  have hClique : IsDirectedCliqueOn E ({q} : Finset Nat) := by
    intro x hx y hy hne
    have hxq := Finset.mem_singleton.mp hx
    have hyq := Finset.mem_singleton.mp hy
    exact False.elim (hne (hxq.trans hyq.symm))
  have hCap : 1 ≤ finiteDirectedCliqueCapacity E u.neighbours := by
    have h := directedClique_card_le_capacity E u.neighbours {q}
      (Finset.singleton_subset_iff.mpr hq) hClique
    simpa using h
  have h := lowerPhysical_rank_add_capacity u
  omega

/-- On a two-sort front the genuine joint pool is the intersection,
not the union of the two old positive-neighbour sets. -/
theorem lowerPhysical_pair_joint_pool
    (m : Nat) (E : Nat → Nat → Bool) (u : Fin 2 → HensonOneType 4 E)
    (hLevel : ∀ i, (u i).level = m) :
    trackFCommonNeighbourPool 2 m (fun i => (u i).neighbours) {0,1} =
      (u 0).neighbours ∩ (u 1).neighbours := by
  classical
  ext x
  simp only [trackFCommonNeighbourPool,Finset.mem_filter,Finset.mem_range,Finset.mem_inter]
  constructor
  · rintro ⟨_,h⟩
    exact ⟨h 0 (by simp),h 1 (by simp)⟩
  · rintro ⟨h0,h1⟩
    refine ⟨by simpa only [hLevel 0] using (u 0).below x h0,?_⟩
    intro i _
    fin_cases i
    · exact h0
    · exact h1

/-- The split age follows from the actual nested pools and singleton
ranks. This also applies to the prefixes at a true target split. -/
theorem lowerPhysical_nested_pair_split_age
    (m : Nat) (E : Nat → Nat → Bool) (u : Fin 2 → HensonOneType 4 E)
    (hLevel : ∀ i, (u i).level = m) (r : Rank)
    (hLeft : rank (u 0) = r.val) (hRight : rank (u 1) = min r.val 1)
    (hSub : (u 0).neighbours ⊆ (u 1).neighbours) :
    trackFPhysicalFrontCanonicalAge 2 4 m E u = toAge (splitProfile r) := by
  classical
  have hCap := splitProfile_capacities r
  have hL : trackFCommonRawAge 2 4 m E (fun i => (u i).neighbours)
      leftSupport.1 = r.val+1 := by
    have h := lowerPhysical_rawSingleton_rank 2 m E u hLevel 0
    change trackFCommonRawAge 2 4 m E (fun i => (u i).neighbours) {0} =
      rank (u 0)+1 at h
    change trackFCommonRawAge 2 4 m E (fun i => (u i).neighbours) {0} = _
    rw [h,hLeft]
  have hR : trackFCommonRawAge 2 4 m E (fun i => (u i).neighbours)
      rightSupport.1 = min r.val 1+1 := by
    have h := lowerPhysical_rawSingleton_rank 2 m E u hLevel 1
    change trackFCommonRawAge 2 4 m E (fun i => (u i).neighbours) {1} =
      rank (u 1)+1 at h
    change trackFCommonRawAge 2 4 m E (fun i => (u i).neighbours) {1} = _
    rw [h,hRight]
  have hJ : trackFCommonRawAge 2 4 m E (fun i => (u i).neighbours)
      jointSupport.1 = r.val+1 := by
    change 3 - finiteDirectedCliqueCapacity E
      (trackFCommonNeighbourPool 2 m (fun i => (u i).neighbours) {0,1}) = _
    rw [lowerPhysical_pair_joint_pool m E u hLevel,Finset.inter_eq_left.mpr hSub]
    have h := lowerPhysical_rank_add_capacity (u 0)
    omega
  have hRaw : (fun T : Support => trackFCommonRawAge 2 4 m E
      (fun i => (u i).neighbours) T.1) = toAge (splitProfile r) := by
    funext T
    rcases support_cases T with rfl | rfl | rfl
    · rw [hL,toAge_left,hCap.1]
      rfl
    · rw [hR,toAge_right,hCap.2.1]
      simp only [capacity]
      omega
    · rw [hJ,toAge_joint,hCap.2.2]
      rfl
  unfold trackFPhysicalFrontCanonicalAge
  rw [hRaw]
  exact canonical_fixed _ (splitProfile_isProfile r)

/-- At ranks zero and one, a real isolated fresh positive original
makes a proper same-rank daughter. No claim of same rank at rank two. -/
theorem lowerPhysical_isolated_same_rank_daughter
    (E : Nat → Nat → Bool)
    (hAvoid : ∀ bad, bad ∈ hensonForbiddenFamily 4 (by decide) →
      bad.Avoids (normalizedGraphModel E))
    (hDense : OnePointLeftDense E 4) (u : HensonOneType 4 E)
    (hr : rank u ≤ 1) :
    ∃ z : HensonOneType 4 E, u ≤ z ∧ rank z = rank u ∧
      z.neighbours ≠ u.neighbours := by
  classical
  have hEmpty : finitePoolCliqueCheck E 3 (∅ : Finset Nat) = false := by
    apply (finitePoolCliqueCheck_false_iff_capacity_lt E 3 _).mpr
    rw [finiteDirectedCliqueCapacity_empty]
    decide
  obtain ⟨q,hq,hCol⟩ := henson_leftDense_realizes_exact_finite_neighbour_set
    4 (by decide) E hAvoid hDense u.level ∅ (by simp) hEmpty
  have hNot : q ∉ u.neighbours := fun h => (not_lt_of_ge hq) (u.below q h)
  have hCap := lowerPhysical_rank_add_capacity u
  have hOld : 1 ≤ finiteDirectedCliqueCapacity E u.neighbours := by omega
  have hNo : ∀ x ∈ u.neighbours, E x q = false := by
    intro x hx
    simpa using (hCol x ((u.below x hx).trans_le hq)).1
  have hNew := finiteDirectedCliqueCapacity_insert_no_growth E u.neighbours q hNot hNo hOld
  have hSafe : finitePoolCliqueCheck E 3 (insert q u.neighbours) = false := by
    apply (finitePoolCliqueCheck_false_iff_capacity_lt E 3 _).mpr
    rw [hNew]
    omega
  let z : HensonOneType 4 E :=
    ⟨q+1,insert q u.neighbours,by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · omega
      · have hh := u.below x hx
        omega,hSafe⟩
  refine ⟨z,?_,?_,?_⟩
  · refine ⟨by change u.level ≤ q+1; omega,?_⟩
    intro x hx
    change x ∈ u.neighbours ↔ x ∈ insert q u.neighbours
    have hne : x ≠ q := by omega
    simp [Finset.mem_insert,hne]
  · change 3 - finiteDirectedCliqueCapacity E (insert q u.neighbours) - 1 =
      3 - finiteDirectedCliqueCapacity E u.neighbours - 1
    rw [hNew]
  · intro h
    apply hNot
    have hx : q ∈ z.neighbours := by change q ∈ insert q u.neighbours; simp
    rw [← h]
    exact hx

/-- Construct genuine compatible common-level source and target
split checkpoints. The displayed labels are still the SOURCE labels;
for low ranks the target lex order may reverse them. -/
theorem lowerPhysical_compatible_split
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
      trackFPhysicalFrontCanonicalAge 2 4 H Etgt V = toAge (splitProfile r) := by
  classical
  have hChoice : ∃ (z : HensonOneType 4 Esrc) (t : HensonOneType 4 Etgt),
      u ≤ z ∧ z.neighbours ≠ u.neighbours ∧ rank z = min r.val 1 ∧ v ≤ t ∧
      rank t = rank z ∧ RankLargeness.Large rank
        (sourceCodingFibre (E := Esrc) Etgt e t) (rank z) z := by
    by_cases hLow : r.val ≤ 1
    · obtain ⟨z,hz,hzr,hne⟩ := lowerPhysical_isolated_same_rank_daughter
        Esrc hSrcAvoid hDense u (by omega)
      have hZ : rank z = min r.val 1 := by omega
      refine ⟨z,v,hz,hne,hZ,le_refl _,hRank.trans hzr.symm,?_⟩
      rw [hzr]
      exact RankLargeness.large_mono_cone rank
        (sourceCodingFibre (E := Esrc) Etgt e v) (rank u) u z hz hLarge
    · have hTwo : r.val = 2 := by have hh := r.isLt; omega
      obtain ⟨t,z,ht,_hCut,hz,hDrop,hEq,hZLarge⟩ :=
        k4_sourceCodingFibre_continue_drop_rank Esrc Etgt hAvoid e he hInduced
          v cutoff u (by omega) hLarge
      have hZ : rank z = min r.val 1 := by omega
      have hne : z.neighbours ≠ u.neighbours := by
        intro h
        have hh : rank z = rank u :=
          congrArg (fun N : Finset Nat => finiteHensonTypeRank 4 Esrc N-1) h
        omega
      exact ⟨z,t,hz,hne,hZ,ht,hEq,hZLarge⟩
  obtain ⟨z,t,hz,hne,hZ,ht,hEq,hZLarge⟩ := hChoice
  let a := zeroPad u z.level hz.1
  let U0 : Fin 2 → HensonOneType 4 Esrc := ![a,z]
  let V0 : Fin 2 → HensonOneType 4 Etgt := ![v,t]
  have hUL (i : Fin 2) : (U0 i).level = z.level := by
    fin_cases i <;> rfl
  have hUE (i : Fin 2) : u ≤ U0 i := by
    fin_cases i
    · exact le_zeroPad u z.level hz.1
    · exact hz
  have hVE (i : Fin 2) : v ≤ V0 i := by
    fin_cases i
    · exact le_refl _
    · exact ht
  have hUI : Function.Injective U0 := by
    intro i j h
    fin_cases i <;> fin_cases j
    · rfl
    · exfalso
      apply hne
      exact (congrArg (fun x : HensonOneType 4 Esrc => x.neighbours) h).symm
    · exfalso
      apply hne
      change z = a at h
      have hh := congrArg (fun x : HensonOneType 4 Esrc => x.neighbours) h
      exact hh
    · rfl
  have hRanks (i : Fin 2) : rank (V0 i) = rank (U0 i) := by
    fin_cases i
    · exact hRank
    · exact hEq
  have hLarges (i : Fin 2) : RankLargeness.Large rank
      (sourceCodingFibre (E := Esrc) Etgt e (V0 i)) (rank (U0 i)) (U0 i) := by
    fin_cases i
    · change RankLargeness.Large rank (sourceCodingFibre (E := Esrc) Etgt e v)
        (rank a) a
      rw [show rank a = rank u from rfl]
      exact RankLargeness.large_mono_cone rank
        (sourceCodingFibre (E := Esrc) Etgt e v) (rank u) u a
        (le_zeroPad u z.level hz.1) hLarge
    · exact hZLarge
  have hSub : (U0 0).neighbours ⊆ (U0 1).neighbours := by
    intro x hx
    change x ∈ u.neighbours at hx
    exact (hz.2 x (u.below x hx)).mp hx
  have hAge := lowerPhysical_nested_pair_split_age z.level Esrc U0 hUL r hR hZ hSub
  obtain ⟨H,M,U,V,hCut,hU,hV,hUinj,hVinj,hUS,hVS⟩ :=
    lowerPhysical_sync_checkpoint 2 z.level cutoff Esrc Etgt hAvoid e he hInduced
      U0 V0 hUL hUI hRanks hLarges
  have hFinalRank (i : Fin 2) : rank (V i) = rank (U0 i) :=
    (hV i).2.2.1.trans (hU i).2.2
  refine ⟨H,M,U,V,hCut,?_,?_,hUinj,hVinj,(hFinalRank 0).trans hR,
    (hFinalRank 1).trans hZ,hUS.trans hAge,hVS.trans hAge⟩
  · intro i
    exact ⟨(hU i).1,(hUE i).trans (hU i).2.1⟩
  · intro i
    exact ⟨(hV i).1,(hVE i).trans (hV i).2.1,(hV i).2.2⟩

/-- Two distinct common-level target types have a true least bit
difference, oriented using the TARGET lex order. -/
theorem lowerPhysical_lex_or_reverse {E : Nat → Nat → Bool}
    (a b : HensonOneType 4 E) (hLevel : a.level = b.level) (hne : a ≠ b) :
    lexBefore a b ∨ lexBefore b a := by
  classical
  let P (p : Nat) : Prop := p < a.level ∧
    ¬ (p ∈ a.neighbours ↔ p ∈ b.neighbours)
  have hExists : ∃ p, P p := by
    by_contra hNone
    apply hne
    apply eq_of_level_neighbours a b hLevel
    ext x
    by_cases hx : x < a.level
    · by_contra hDiff
      exact hNone ⟨x,hx,hDiff⟩
    · have hA : x ∉ a.neighbours := fun h => hx (a.below x h)
      have hB : x ∉ b.neighbours := fun h => hx (by rw [hLevel]; exact b.below x h)
      simp [hA,hB]
  let p := Nat.find hExists
  have hp := Nat.find_spec hExists
  have hpB : p < b.level := by rw [← hLevel]; exact hp.1
  have hAgree (x : Nat) (hx : x < p) :
      x ∈ a.neighbours ↔ x ∈ b.neighbours := by
    by_contra hDiff
    exact Nat.find_min hExists hx ⟨hx.trans hp.1,hDiff⟩
  by_cases hA : p ∈ a.neighbours
  · have hB : p ∉ b.neighbours := by
      intro hb
      exact hp.2 ⟨fun _ => hb,fun _ => hA⟩
    exact Or.inr ⟨p,hpB,hp.1,fun x hx => (hAgree x hx).symm,hB,hA⟩
  · have hB : p ∈ b.neighbours := by
      by_contra hb
      exact hp.2 ⟨fun h => False.elim (hA h),fun h => False.elim (hb h)⟩
    exact Or.inl ⟨p,hp.1,hpB,hAgree,hA,hB⟩

/-- Rank two forces the negative daughter in any actual target split. -/
theorem lowerPhysical_rank_two_not_lex_later {E : Nat → Nat → Bool}
    (a b : HensonOneType 4 E) (h : rank b = 2) :
    ¬ lexBefore a b := by
  rintro ⟨p,_,_,_,_,hp⟩
  have hh := lowerPhysical_rank_le_one_of_mem b p hp
  omega

/-- The actual target first disagreement has the correct common
unary rank immediately before it and the exact split age immediately
after it. The labels must already be in actual target lex order. -/
theorem lowerPhysical_target_split_geometry
    {E : Nat → Nat → Bool} (H : Nat) (v : HensonOneType 4 E)
    (w : Fin 2 → HensonOneType 4 E)
    (hLevel : ∀ i, (w i).level = H) (hExt : ∀ i, v ≤ w i)
    (r : Rank) (hRank : rank v = r.val)
    (hLeft : rank (w 0) = r.val) (hRight : rank (w 1) = min r.val 1)
    (hLex : lexBefore (w 0) (w 1)) :
    ∃ p : Nat, v.level ≤ p ∧ p < H ∧
      ∃ pre : HensonOneType 4 E, ∃ post : Fin 2 → HensonOneType 4 E,
        pre.level = p ∧ v ≤ pre ∧ rank pre = r.val ∧
        (∀ i, (post i).level = p+1 ∧ pre ≤ post i ∧ post i ≤ w i) ∧
        p ∉ (post 0).neighbours ∧ p ∈ (post 1).neighbours ∧
        trackFPhysicalFrontCanonicalAge 2 4 (p+1) E post = toAge (splitProfile r) := by
  classical
  obtain ⟨p,hp0,hp1,hAgree,hZero,hOne⟩ := hLex
  have hpH : p < H := by simpa only [hLevel 0] using hp0
  have hvp : v.level ≤ p := by
    by_contra hh
    have hlt : p < v.level := by omega
    exact hZero (((hExt 0).2 p hlt).mp (((hExt 1).2 p hlt).mpr hOne))
  have hLe (i : Fin 2) : p+1 ≤ (w i).level := by rw [hLevel i]; omega
  let pre := restrictPrefix (w 0) p hp0.le
  let post (i : Fin 2) := restrictPrefix (w i) (p+1) (hLe i)
  have hPostLevel (i : Fin 2) : (post i).level = p+1 := rfl
  have hPreExt : v ≤ pre := le_restrictPrefix_of_le v (w 0) (hExt 0) p hvp hp0.le
  have hPreRank : rank pre = r.val :=
    (rank_restrictPrefix_eq_of_endpoint_eq v (w 0) (hExt 0)
      (hRank.trans hLeft.symm) p hvp hp0.le).trans hLeft
  have hPostExt (i : Fin 2) : v ≤ post i :=
    le_restrictPrefix_of_le v (w i) (hExt i) (p+1) (by omega) (hLe i)
  have hPostTo (i : Fin 2) : post i ≤ w i := restrictPrefix_le _ _ _
  have hPrePost (i : Fin 2) : pre ≤ post i := by
    refine ⟨by change p ≤ p+1; omega,?_⟩
    intro x hx
    change x < p at hx
    change x ∈ (w 0).neighbours.filter (fun y => y < p) ↔
      x ∈ (w i).neighbours.filter (fun y => y < p+1)
    simp only [Finset.mem_filter,hx,show x < p+1 by omega,and_true]
    fin_cases i
    · rfl
    · exact hAgree x hx
  have hNeg : p ∉ (post 0).neighbours := by
    intro h
    exact hZero (Finset.mem_filter.mp h).1
  have hPos : p ∈ (post 1).neighbours := Finset.mem_filter.mpr ⟨hOne,by omega⟩
  have hLR : rank (post 0) = r.val :=
    (rank_restrictPrefix_eq_of_endpoint_eq v (w 0) (hExt 0)
      (hRank.trans hLeft.symm) (p+1) (by omega) (hLe 0)).trans hLeft
  have hRR : rank (post 1) = min r.val 1 := by
    have h1 : rank (post 1) ≤ rank v := rank_antitone (hPostExt 1)
    have h2 : rank (w 1) ≤ rank (post 1) := rank_antitone (hPostTo 1)
    have h3 := lowerPhysical_rank_le_one_of_mem (post 1) p hPos
    rw [hRank] at h1
    rw [hRight] at h2
    omega
  have hSub : (post 0).neighbours ⊆ (post 1).neighbours := by
    intro x hx
    have hxData := Finset.mem_filter.mp hx
    have hxp : x < p := by
      have hlt : x < p+1 := hxData.2
      have hn : x ≠ p := fun h => hNeg (h ▸ hx)
      omega
    exact Finset.mem_filter.mpr ⟨(hAgree x hxp).mp hxData.1,hxData.2⟩
  refine ⟨p,hvp,hpH,pre,post,rfl,hPreExt,hPreRank,?_,hNeg,hPos,
    lowerPhysical_nested_pair_split_age (p+1) E post hPostLevel r hLR hRR hSub⟩
  intro i
  exact ⟨hPostLevel i,hPrePost i,hPostTo i⟩

end Kk
