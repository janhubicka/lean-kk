import Kk.NonedgeLowerCompatibleCover
import Kk.PhysicalCanonicalCoverStage
import Kk.IntegerAgeCoverUnitDrop
import Mathlib.Tactic

/-!
# Ordinary compatible cover checkpoints with unchanged singleton ages

Reuse the physical isolated-block construction, with complete source
columns and all intervening gaps. Reconstruct actual consistent source
types, retain the rank-large cones, then synchronize to the arbitrary
target. This is an endpoint construction, not a full history induction.
-/

namespace Kk
open HensonOneType

/-- The two raw-age interfaces read exactly the same complete columns. -/
theorem lowerPhysical_raw_eq_column
    (d m : Nat) (E : Nat → Nat → Bool)
    (U : Fin d → Finset Nat) (c : Nat → Fin d → Bool)
    (hBit : ∀ x, x < m → ∀ i, x ∈ U i ↔ c x i = true)
    (T : IntegerGraphSupport d 4) :
    trackFCommonRawAge d 4 m E U T.1 =
      finiteOldColumnRawBound E 4 d (Finset.range m) c T := by
  classical
  have hPool : trackFCommonNeighbourPool d m U T.1 =
      oldSupportCommonNeighbourPool (Finset.range m) c T.1 := by
    ext x
    simp only [trackFCommonNeighbourPool, oldSupportCommonNeighbourPool,
      Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hx,hall⟩
      exact ⟨hx,fun i hi => (hBit x hx i).mp (hall i hi)⟩
    · rintro ⟨hx,hall⟩
      exact ⟨hx,fun i hi => (hBit x hx i).mpr (hall i hi)⟩
  unfold trackFCommonRawAge finiteOldColumnRawBound
  rw [hPool]

/-- A complete finite Boolean column whose canonical singleton
capacities are positive determines a genuine consistent type front.
All raw support capacities are preserved by the readout. -/
theorem lowerPhysical_front_of_columns
    (d m : Nat) (E : Nat → Nat → Bool)
    (c : Nat → Fin d → Bool) (A : IntegerGraphSupport d 4 → Nat)
    (hAge : integerGraphAgeCanonical d 4
      (finiteOldColumnRawBound E 4 d (Finset.range m) c) = A)
    (hPos : ∀ i, 1 ≤ A (trackFSingletonSupport d 4 i (by decide))) :
    ∃ w : Fin d → HensonOneType 4 E,
      (∀ i, (w i).level = m) ∧
      (∀ i x, x < m → (x ∈ (w i).neighbours ↔ c x i = true)) ∧
      trackFPhysicalFrontCanonicalAge d 4 m E w = A := by
  classical
  let U (i : Fin d) : Finset Nat := (Finset.range m).filter (fun x => c x i = true)
  have hBelow (i : Fin d) (x : Nat) (hx : x ∈ U i) : x < m :=
    Finset.mem_range.mp (Finset.mem_filter.mp hx).1
  have hBit (x : Nat) (hx : x < m) (i : Fin d) :
      x ∈ U i ↔ c x i = true := by simp [U,hx]
  have hRaw (T : IntegerGraphSupport d 4) :
      trackFCommonRawAge d 4 m E U T.1 =
        finiteOldColumnRawBound E 4 d (Finset.range m) c T :=
    lowerPhysical_raw_eq_column d m E U c hBit T
  have hSafe (i : Fin d) : finitePoolCliqueCheck E 3 (U i) = false := by
    let T := trackFSingletonSupport d 4 i (by decide)
    have hBound := integerGraphAgeCanonical_le_raw d 4
      (finiteOldColumnRawBound E 4 d (Finset.range m) c) T
    rw [hAge,← hRaw T] at hBound
    change A T ≤ 3 - finiteDirectedCliqueCapacity E
      (trackFCommonNeighbourPool d m U {i}) at hBound
    rw [trackFCommonNeighbourPool_singleton d m U hBelow i] at hBound
    have hPositive : 1 ≤ A T := hPos i
    apply (finitePoolCliqueCheck_false_iff_capacity_lt E 3 (U i)).mpr
    omega
  let w (i : Fin d) : HensonOneType 4 E :=
    ⟨m,U i,hBelow i,hSafe i⟩
  refine ⟨w,fun _ => rfl,fun i x hx => hBit x hx i,?_⟩
  change integerGraphAgeCanonical d 4
    (fun T => trackFCommonRawAge d 4 m E U T.1) = A
  exact (congrArg (integerGraphAgeCanonical d 4) (funext hRaw)).trans hAge

/-- Every strict cover which does not change any singleton age admits
a genuine compatible source/target checkpoint. In particular this
handles the two-sort joint-essential cover. -/
theorem lowerPhysical_compatible_sameSingleton_cover
    (d m cutoff : Nat) (hd : 0 < d)
    (Esrc Etgt : Nat → Nat → Bool)
    (hSrcAvoid : ∀ bad, bad ∈ hensonForbiddenFamily 4 (by decide) →
      bad.Avoids (normalizedGraphModel Esrc))
    (hDense : OnePointLeftDense Esrc 4)
    (hAvoid : ∀ bad, bad ∈ hensonForbiddenFamily 4 (by decide) →
      bad.Avoids (normalizedGraphModel Etgt))
    (e : Nat → Nat) (he : Function.Injective e)
    (hInduced : ∀ a b, a ≠ b → Esrc a b = Etgt (e a) (e b))
    (u : Fin d → HensonOneType 4 Esrc) (v : Fin d → HensonOneType 4 Etgt)
    (hLevel : ∀ i, (u i).level = m) (hInj : Function.Injective u)
    (hRank : ∀ i, rank (v i) = rank (u i))
    (hLarge : ∀ i, RankLargeness.Large rank
      (sourceCodingFibre (E := Esrc) Etgt e (v i)) (rank (u i)) (u i))
    (T : IntegerGraphSupport d 4) (lower upper : IntegerGraphSupport d 4 → Nat)
    (hCover : AgeCover (IsIntegerGraphAge d 4) lower upper)
    (hPrior : trackFPhysicalFrontCanonicalAge d 4 m Esrc u = upper)
    (hChanged : lower T < upper T)
    (hSame : ∀ i, lower (trackFSingletonSupport d 4 i (by decide)) =
      upper (trackFSingletonSupport d 4 i (by decide))) :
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
  let c (x : Nat) (i : Fin d) : Bool := decide (x ∈ (u i).neighbours)
  have hBit (x : Nat) (_hx : x < m) (i : Fin d) :
      x ∈ (u i).neighbours ↔ c x i = true := by simp [c]
  have hPriorC : integerGraphAgeCanonical d 4
      (finiteOldColumnRawBound Esrc 4 d (Finset.range m) c) = upper := by
    calc
      _ = trackFPhysicalFrontCanonicalAge d 4 m Esrc u := by
        unfold trackFPhysicalFrontCanonicalAge
        apply congrArg (integerGraphAgeCanonical d 4)
        funext S
        exact (lowerPhysical_raw_eq_column d m Esrc
          (fun i => (u i).neighbours) c hBit S).symm
      _ = upper := hPrior
  let r := 3 - lower T
  have hAt := integerGraphAge_cover_changed_support_unit_drop d 4
    lower upper hCover T hChanged
  have hSize : 0 < r ∧ r < 4 ∧ 4 = lower T + r + 1 :=
    integerGraphAge_cover_changed_support_block_size d 4 lower upper hCover T hChanged
  obtain ⟨Q,F,hCard,hWithin,_hClique,_hIso,hAge,_hFeasible,_hStage⟩ :=
    henson_leftDense_exists_physical_finite_canonical_cover_stage
      d 4 m 0 r (by decide) hd Esrc hSrcAvoid hDense c T
      lower upper hCover hSize.2.2 hAt hPriorC
  have hQpos : 0 < Q.card := by rw [hCard]; exact hSize.1
  obtain ⟨q,hq⟩ := Finset.card_pos.mp hQpos
  have hmF : m ≤ F := (hWithin q hq).1.trans (hWithin q hq).2.le
  let c' := supportBlockGappedColumn m Q T.1 c
  obtain ⟨w,hwLevel,hwBit,hwAge⟩ := lowerPhysical_front_of_columns
    d F Esrc c' lower hAge (fun i => (hCover.lower_age.1 _).1)
  have hwExt (i : Fin d) : u i ≤ w i := by
    refine ⟨by rw [hLevel i,hwLevel i]; exact hmF,?_⟩
    intro x hx
    have hxm : x < m := by simpa only [hLevel i] using hx
    have hxQ : x ∉ Q := fun h => (not_le_of_gt hxm) (hWithin x h).1
    have hKeep : c' x i = c x i := by
      simp [c',supportBlockGappedColumn,supportBlockOldColumn,delayedOldColumn,hxQ,hxm]
    have hW := hwBit i x (hxm.trans_le hmF)
    rw [hKeep] at hW
    exact (hBit x hxm i).trans hW.symm
  have hwRank (i : Fin d) : rank (w i) = rank (u i) := by
    let S := trackFSingletonSupport d 4 i (by decide)
    have hU : upper S = rank (u i)+1 :=
      (congrFun hPrior S).symm.trans (lowerPhysical_singleton_rank d m Esrc u hLevel i)
    have hW : lower S = rank (w i)+1 :=
      (congrFun hwAge S).symm.trans (lowerPhysical_singleton_rank d F Esrc w hwLevel i)
    have hEq : lower S = upper S := hSame i
    omega
  have hwLarge (i : Fin d) : RankLargeness.Large rank
      (sourceCodingFibre (E := Esrc) Etgt e (v i)) (rank (w i)) (w i) := by
    rw [hwRank i]
    exact RankLargeness.large_mono_cone rank
      (sourceCodingFibre (E := Esrc) Etgt e (v i)) (rank (u i)) (u i) (w i)
      (hwExt i) (hLarge i)
  obtain ⟨H,M,U,V,hCut,hU,hV,hUI,hVI,hUS,hVS⟩ :=
    lowerPhysical_sync_checkpoint d F cutoff Esrc Etgt hAvoid e he hInduced
      w v hwLevel (lowerPhysical_front_injective_of_extension m u w hLevel hInj hwExt)
      (fun i => (hRank i).trans (hwRank i).symm) hwLarge
  refine ⟨H,M,U,V,hCut,?_,hV,hUI,hVI,hUS.trans hwAge,hVS.trans hwAge⟩
  intro i
  exact ⟨(hU i).1,(hwExt i).trans (hU i).2.1⟩

/-- The singleton and unchanged-singleton cases exhaust genuine
canonical covers. The required unit drop is derived, not assumed. -/
theorem lowerPhysical_compatible_cover
    (d m cutoff : Nat) (hd : 0 < d)
    (Esrc Etgt : Nat → Nat → Bool)
    (hSrcAvoid : ∀ bad, bad ∈ hensonForbiddenFamily 4 (by decide) →
      bad.Avoids (normalizedGraphModel Esrc))
    (hDense : OnePointLeftDense Esrc 4)
    (hAvoid : ∀ bad, bad ∈ hensonForbiddenFamily 4 (by decide) →
      bad.Avoids (normalizedGraphModel Etgt))
    (e : Nat → Nat) (he : Function.Injective e)
    (hInduced : ∀ a b, a ≠ b → Esrc a b = Etgt (e a) (e b))
    (u : Fin d → HensonOneType 4 Esrc) (v : Fin d → HensonOneType 4 Etgt)
    (hLevel : ∀ i, (u i).level = m) (hInj : Function.Injective u)
    (hRank : ∀ i, rank (v i) = rank (u i))
    (hLarge : ∀ i, RankLargeness.Large rank
      (sourceCodingFibre (E := Esrc) Etgt e (v i)) (rank (u i)) (u i))
    (T : IntegerGraphSupport d 4) (lower upper : IntegerGraphSupport d 4 → Nat)
    (hCover : AgeCover (IsIntegerGraphAge d 4) lower upper)
    (hPrior : trackFPhysicalFrontCanonicalAge d 4 m Esrc u = upper)
    (hChanged : lower T < upper T) :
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
  by_cases h : ∃ i, lower (trackFSingletonSupport d 4 i (by decide)) <
      upper (trackFSingletonSupport d 4 i (by decide))
  · obtain ⟨i,hi⟩ := h
    exact lowerPhysical_compatible_singleton_cover d m cutoff Esrc Etgt hAvoid
      e he hInduced u v hLevel hInj hRank hLarge i lower upper hCover hPrior
      (integerGraphAge_cover_changed_support_unit_drop d 4 lower upper hCover _ hi)
  · apply lowerPhysical_compatible_sameSingleton_cover d m cutoff hd Esrc Etgt
      hSrcAvoid hDense hAvoid e he hInduced u v hLevel hInj hRank hLarge
      T lower upper hCover hPrior hChanged
    intro i
    exact le_antisymm (hCover.le _) (Nat.le_of_not_gt (fun hi => h ⟨i,hi⟩))

end Kk
