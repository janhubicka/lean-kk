import Kk.NonedgePhaseParser
import Kk.NonedgeUnaryTransitions
import Kk.NonedgeChronologicalSplit
import Mathlib.Tactic

/-!
# Read actual capacities at native event boundaries

Using the actual event pre-old pools avoids an additional coordinate
reindexing at each parser step. Consecutive events share the same
boundary pool; the limit graph certifies agreement on that pool and
on all surviving terminals. The boundary profile and unary capacity
are therefore coherent, including at a change of round.
-/

namespace Kk
open NonedgeHistory NonedgeProfileBridge

noncomputable def nativePreAge {d : Nat}
    (s0 : ResolvedBareStage 4 (resolvedEvenTail 0)) (k : Nat)
    (target : Fin d → Nat) : IntegerGraphSupport d 4 → Nat :=
  resolvedTargetAge (resolvedFairEvent s0 k).edge 4
    (resolvedFairEvent s0 k).preOld (fun i => 2*target i)

noncomputable def nativePostAge {d : Nat}
    (s0 : ResolvedBareStage 4 (resolvedEvenTail 0)) (k : Nat)
    (target : Fin d → Nat) : IntegerGraphSupport d 4 → Nat :=
  resolvedTargetAge (resolvedFairEvent s0 k).edge 4
    (resolvedFairEvent s0 k).postOld (fun i => 2*target i)

theorem nativePreAge_is_age
    (s0 : ResolvedBareStage 4 (resolvedEvenTail 0)) (k : Nat)
    {d : Nat} (target : Fin d → Nat)
    (ht : ∀ i, k ≤ resolvedFairCodingEvent s0 (target i)) :
    IsIntegerGraphAge d 4 (nativePreAge s0 k target) :=
  (resolvedFairEvent_certificate s0 k).preTargetAge_is_age _
    (fun i => resolvedFairEvent_original_live_le s0 k (target i) (ht i))

theorem nativePreAge_succ_eq_postAge
    (s0 : ResolvedBareStage 4 (resolvedEvenTail 0)) (hEmpty : s0.old = ∅)
    (k : Nat) {d : Nat} (target : Fin d → Nat)
    (ht : ∀ i, k < resolvedFairCodingEvent s0 (target i)) :
    nativePreAge s0 (k+1) target = nativePostAge s0 k target := by
  unfold nativePreAge nativePostAge
  rw [← resolvedFairEvent_postOld_eq_next s0 hEmpty k]
  have hP (p : Nat) (hp : p ∈ (resolvedFairEvent s0 k).postOld) :
      p ∈ (resolvedFairEvent s0 (k+1)).postOld := by
    rw [resolvedFairEvent_postOld_eq_next s0 hEmpty k] at hp
    exact Finset.mem_union.mpr (Or.inl hp)
  apply resolvedTargetAge_congr_on
  · intro x hx y hy
    exact (resolvedFairEvent_agreement s0 (k+1) x y (Or.inl (hP x hx))
      (Or.inl (hP y hy))).symm.trans
      (resolvedFairEvent_agreement s0 k x y (Or.inl hx) (Or.inl hy))
  · intro x hx i
    exact (resolvedFairEvent_agreement s0 (k+1) x (2*target i) (Or.inl (hP x hx))
      (Or.inr (resolvedFairEvent_original_live_le s0 (k+1) (target i) (ht i)))).symm.trans
      (resolvedFairEvent_agreement s0 k x (2*target i) (Or.inl hx)
        (Or.inr (resolvedFairEvent_later_original_live s0 k (target i) (ht i))))

/-- A code occurrence is exactly the distinguished code of its own
round. This follows from the disjoint actual event blocks. -/
theorem resolvedFairEvent_code_eq_roundCode
    (s0 : ResolvedBareStage 4 (resolvedEvenTail 0)) (hEmpty : s0.old = ∅)
    (k : Nat) (hk : (resolvedFairEvent s0 k).kind = .code) :
    k = resolvedFairCodingEvent s0 (resolvedFairEventLocation s0 k).1 := by
  let n := (resolvedFairEventLocation s0 k).1
  have hB := (resolvedFairEvent_certificate s0 k).code_block hk
  have hC := (resolvedFairCodingEvent_spec s0 n).2
  by_contra hn
  have hDisj := resolvedFairEventBlock_disjoint s0 hEmpty k
    (resolvedFairCodingEvent s0 n) hn
  have hb : 2*n ∈ resolvedFairEventBlock s0 k := by
    change 2*n ∈ (resolvedFairEvent s0 k).block
    rw [hB]
    simp [n]
  have hc : 2*n ∈ resolvedFairEventBlock s0 (resolvedFairCodingEvent s0 n) := by
    change 2*n ∈ (resolvedFairEvent s0 (resolvedFairCodingEvent s0 n)).block
    rw [hC]
    simp
  exact hDisj hb hc

theorem nativeCode_neutral
    (s0 : ResolvedBareStage 4 (resolvedEvenTail 0)) (hEmpty : s0.old = ∅)
    (k : Nat) (hk : (resolvedFairEvent s0 k).kind = .code)
    {d : Nat} (target : Fin d → Nat)
    (ht : ∀ i, k < resolvedFairCodingEvent s0 (target i)) :
    nativePreAge s0 (k+1) target = nativePreAge s0 k target := by
  rw [nativePreAge_succ_eq_postAge s0 hEmpty k target ht]
  have hCode := resolvedFairEvent_code_eq_roundCode s0 hEmpty k hk
  have hLive (i : Fin d) : 2*target i ∈ resolvedEvenTail (resolvedFairEventLocation s0 k).1 ∧
      2*target i ≠ 2*(resolvedFairEventLocation s0 k).1 := by
    refine ⟨resolvedFairEvent_later_original_live s0 k (target i) (ht i),?_⟩
    intro he
    have he' : target i = (resolvedFairEventLocation s0 k).1 := by omega
    have hh := ht i
    rw [he',← hCode] at hh
    exact (Nat.lt_irrefl _) hh
  exact ((resolvedFairEvent_certificate s0 k).code_targetAge_neutral hk _ hLive).symm

def diaryReadRank (v : Nat) : Rank := ⟨min (v-1) 2,by omega⟩

theorem capacity_diaryReadRank (v : Nat) (hv : 1 ≤ v ∧ v ≤ 3) :
    capacity (diaryReadRank v) = v := by
  change min (v-1) 2 + 1 = v
  omega

@[simp] theorem diaryReadRank_capacity (r : Rank) :
    diaryReadRank (capacity r) = r := by
  apply Fin.ext
  change min (r.val+1-1) 2 = r.val
  have hr := r.isLt
  omega

def diaryReadBounds (F : Support → Nat) : Bounds :=
  (diaryReadRank (F leftSupport), diaryReadRank (F rightSupport),
    diaryReadRank (F jointSupport))

@[simp] theorem diaryReadBounds_toAge (p : Bounds) :
    diaryReadBounds (toAge p) = p := by
  rcases p with ⟨a,b,c⟩
  simp [diaryReadBounds,leftCapacity,rightCapacity,jointCapacity]

theorem diaryReadBounds_valid (F : Support → Nat) (hF : IsIntegerGraphAge 2 4 F) :
    toAge (diaryReadBounds F) = F ∧ IsProfile (diaryReadBounds F) := by
  have hEq : toAge (diaryReadBounds F) = F := by
    funext T
    rcases support_cases T with rfl | rfl | rfl
    · exact (toAge_left _).trans (capacity_diaryReadRank _ (hF.1 leftSupport))
    · exact (toAge_right _).trans (capacity_diaryReadRank _ (hF.1 rightSupport))
    · exact (toAge_joint _).trans (capacity_diaryReadRank _ (hF.1 jointSupport))
  exact ⟨hEq,(toAge_is_age_iff _).mp (hEq.symm ▸ hF)⟩

noncomputable def nativeUnaryRank
    (s0 : ResolvedBareStage 4 (resolvedEvenTail 0)) (v k : Nat) : Rank :=
  diaryReadRank (nativePreAge s0 k (fun _ : Fin 1 => v) unaryDiarySupport)

noncomputable def nativePairProfile
    (s0 : ResolvedBareStage 4 (resolvedEvenTail 0)) (v w k : Nat) : Bounds :=
  diaryReadBounds (nativePreAge s0 k (![v,w] : Fin 2 → Nat))

/-- The empty initial old pool gives capacity three, without assuming
a designated initial rank for the actual sequence. -/
theorem nativeUnaryRank_initial
    (s0 : ResolvedBareStage 4 (resolvedEvenTail 0)) (hEmpty : s0.old = ∅)
    (v : Nat) : nativeUnaryRank s0 v 0 = 2 := by
  classical
  have hP : (resolvedFairEvent s0 0).preOld = ∅ := by
    ext x
    simp [resolvedFairEvent_preOld_iff s0 hEmpty 0 x]
  let E := (resolvedFairEvent s0 0).edge
  let B := finiteOldColumnRawBound E 4 1 (∅ : Finset Nat) (fun p _ => E p (2*v))
  have hRaw (T : IntegerGraphSupport 1 4) : B T = 3 := by
    change 4-1-finiteDirectedCliqueCapacity E
      (oldSupportCommonNeighbourPool ∅ (fun (p : Nat) (_ : Fin 1) => E p (2*v)) T.1) = 3
    have hN : oldSupportCommonNeighbourPool (∅ : Finset Nat)
        (fun p (_ : Fin 1) => E p (2*v)) T.1 = ∅ := by
      simp [oldSupportCommonNeighbourPool]
    rw [hN]
    have hCap : finiteDirectedCliqueCapacity E ∅ = 0 := by
      obtain ⟨C,hC,_,hCard⟩ := finiteDirectedCliqueCapacity_attained E ∅
      have hC' : C = ∅ := Finset.subset_empty.mp hC
      simpa [hC'] using hCard.symm
    rw [hCap]
  let z : IntegerCliqueWeights 1 4 := ⟨fun _ => 3,by decide⟩
  have hz : WitnessRespects integerCliqueOnSupport B z := by
    intro T
    rw [hRaw]
    exact integerCliqueOnSupport_le z T
  have hMass : integerCliqueOnSupport z unaryDiarySupport = 3 := by decide
  have hLower : integerCliqueOnSupport z unaryDiarySupport ≤
      integerGraphAgeCanonical 1 4 B unaryDiarySupport :=
    witnessValue_le_canonical integerCliqueOnSupport B z hz unaryDiarySupport
  rw [hMass] at hLower
  have hUpper := integerGraphAgeCanonical_le_raw 1 4 B unaryDiarySupport
  rw [hRaw] at hUpper
  have hVal : integerGraphAgeCanonical 1 4 B unaryDiarySupport = 3 := le_antisymm hUpper hLower
  unfold nativeUnaryRank nativePreAge resolvedTargetAge
  rw [hP]
  change diaryReadRank (integerGraphAgeCanonical 1 4 B unaryDiarySupport) = 2
  rw [hVal]
  rfl

/-- Unary boundary step, including invisible unselected codes. -/
theorem nativeUnaryRank_step
    (s0 : ResolvedBareStage 4 (resolvedEvenTail 0)) (hEmpty : s0.old = ∅)
    (v k : Nat) (hk : k < resolvedFairCodingEvent s0 v) :
    nativeUnaryRank s0 v (k+1) = nativeUnaryRank s0 v k ∨
      capacity (nativeUnaryRank s0 v (k+1))+1 = capacity (nativeUnaryRank s0 v k) := by
  let target : Fin 1 → Nat := fun _ => v
  have ht : ∀ i : Fin 1, k < resolvedFairCodingEvent s0 (target i) := fun _ => hk
  have hNext := nativePreAge_succ_eq_postAge s0 hEmpty k target ht
  by_cases hKind : (resolvedFairEvent s0 k).kind = .code
  · left
    unfold nativeUnaryRank
    exact congrArg (fun F => diaryReadRank (F unaryDiarySupport))
      (nativeCode_neutral s0 hEmpty k hKind target ht)
  · by_cases hEq : nativePostAge s0 k target = nativePreAge s0 k target
    · left
      unfold nativeUnaryRank
      exact congrArg (fun F => diaryReadRank (F unaryDiarySupport)) (hNext.trans hEq)
    · obtain ⟨a,b,ha,hb,hUnit,_hLen,_hBits⟩ :=
        (resolvedFairEvent_certificate s0 k).unary_aux_descriptor hKind (2*v)
          (resolvedFairEvent_later_original_live s0 k v hk) hEq
      have hA : nativeUnaryRank s0 v k = a := by
        unfold nativeUnaryRank
        change diaryReadRank (nativePreAge s0 k target unaryDiarySupport) = a
        rw [show nativePreAge s0 k target unaryDiarySupport = capacity a from ha,
          diaryReadRank_capacity]
      have hB : nativeUnaryRank s0 v (k+1) = b := by
        unfold nativeUnaryRank
        change diaryReadRank (nativePreAge s0 (k+1) target unaryDiarySupport) = b
        rw [hNext,show nativePostAge s0 k target unaryDiarySupport = capacity b from hb,
          diaryReadRank_capacity]
      right
      rw [hA,hB]
      exact hUnit

/-- The later code has exactly the capacity required by codeLast. -/
theorem nativeUnaryRank_last
    (s0 : ResolvedBareStage 4 (resolvedEvenTail 0)) (v : Nat) :
    capacity (nativeUnaryRank s0 v (resolvedFairCodingEvent s0 v)) = 1 := by
  have h := (resolvedFairCodingEvent_certificate s0 v).unary_code_capacity
    (resolvedFairCodingEvent_spec s0 v).1
  unfold nativeUnaryRank
  have hVal : nativePreAge s0 (resolvedFairCodingEvent s0 v)
      (fun _ : Fin 1 => v) unaryDiarySupport = 1 := h
  rw [hVal,capacity_diaryReadRank 1 (by decide)]

/-- Pair profiles at a native boundary are genuine canonical ages. -/
theorem nativePairProfile_spec
    (s0 : ResolvedBareStage 4 (resolvedEvenTail 0)) (v w k : Nat)
    (hv : k ≤ resolvedFairCodingEvent s0 v) (hw : k ≤ resolvedFairCodingEvent s0 w) :
    toAge (nativePairProfile s0 v w k) = nativePreAge s0 k (![v,w] : Fin 2 → Nat) ∧
      IsProfile (nativePairProfile s0 v w k) := by
  apply diaryReadBounds_valid
  apply nativePreAge_is_age
  intro i
  fin_cases i
  · exact hv
  · exact hw

/-- The two-sort step when the two old classes are distinct and neither
selected vertex is coded in the current event. -/
theorem nativePairProfile_step
    (s0 : ResolvedBareStage 4 (resolvedEvenTail 0)) (hEmpty : s0.old = ∅)
    (v w k : Nat)
    (hv : k < resolvedFairCodingEvent s0 v) (hw : k < resolvedFairCodingEvent s0 w)
    (hDistinct : ∃ p ∈ (resolvedFairEvent s0 k).preOld,
      (resolvedFairEvent s0 k).edge p (2*v) ≠ (resolvedFairEvent s0 k).edge p (2*w)) :
    nativePairProfile s0 v w (k+1) = nativePairProfile s0 v w k ∨
      Covers (nativePairProfile s0 v w (k+1)) (nativePairProfile s0 v w k) := by
  classical
  let target : Fin 2 → Nat := ![v,w]
  have ht (i : Fin 2) : k < resolvedFairCodingEvent s0 (target i) := by
    fin_cases i
    · exact hv
    · exact hw
  have hNext := nativePreAge_succ_eq_postAge s0 hEmpty k target ht
  let e := resolvedFairEvent s0 k
  let W := resolvedEvenTail (resolvedFairEventLocation s0 k).1
  let a : Fin 2 → Nat := ![2*v,2*w]
  have hA : (fun i => 2*target i) = a := by
    funext i
    fin_cases i <;> rfl
  have hV : 2*v ∈ W := resolvedFairEvent_later_original_live s0 k v hv
  have hW : 2*w ∈ W := resolvedFairEvent_later_original_live s0 k w hw
  have hTargets : ∀ i, a i ∈ W := by
    intro i
    fin_cases i
    · exact hV
    · exact hW
  have hCoverEq :
      nativePostAge s0 k target = nativePreAge s0 k target ∨
      AgeCover (IsIntegerGraphAge 2 4) (nativePostAge s0 k target) (nativePreAge s0 k target) := by
    by_cases hCode : e.kind = .code
    · left
      exact hNext.symm.trans (nativeCode_neutral s0 hEmpty k hCode target ht)
    · by_cases hCov : e.kind = .cover
      · have hDistinct' (i j : Fin 2) (hne : i ≠ j) :
            ∃ p ∈ e.preOld, e.edge p (a i) ≠ e.edge p (a j) := by
          obtain ⟨p,hp,hne'⟩ := hDistinct
          fin_cases i <;> fin_cases j
          · exact False.elim (hne rfl)
          · exact ⟨p,hp,hne'⟩
          · exact ⟨p,hp,hne'.symm⟩
          · exact False.elim (hne rfl)
        unfold nativePreAge nativePostAge
        rw [hA]
        exact (resolvedFairEvent_certificate s0 k).cover_targetAge_cover_or_eq
          hCov a hTargets hDistinct'
      · have hMark : e.kind = .marker := by
          cases hk : e.kind <;> simp_all
        have h := (resolvedFairEvent_certificate s0 k).nonedge_marker_after_split
          hMark (2*v) (2*w) hV hW hDistinct
        rcases h with he | ⟨p,b,hp,hUp,hDown,hC,_⟩
        · left
          unfold nativePreAge nativePostAge
          rw [hA]
          exact he
        · right
          unfold nativePreAge nativePostAge
          rw [hA,hUp,hDown]
          exact (covers_iff_ageCover _ _).mp hC
  have hSpec := nativePairProfile_spec s0 v w k hv.le hw.le
  have hSpec' := nativePairProfile_spec s0 v w (k+1)
    (Nat.succ_le_of_lt hv) (Nat.succ_le_of_lt hw)
  rcases hCoverEq with he | hc
  · left
    apply toAge_injective
    exact hSpec'.1.trans (hNext.trans (he.trans hSpec.1.symm))
  · right
    apply (covers_iff_ageCover _ _).mpr
    rw [hSpec'.1,hSpec.1,hNext]
    exact hc

end Kk
