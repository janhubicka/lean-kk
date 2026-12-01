import Kk.IndependentSmallAgeDictionary
import Kk.TrackFSurvivorReindex
import Kk.TrackFSingletonCapacity
import Kk.CanonicalAgeSortPullback
import Mathlib.Tactic

/-!
# All-support transition dictionary for the finite independent history machine

Cover search is in the full mathematical age poset. The ordered
split and code formulas are read back on actual supports.
-/

namespace Kk.IndependentSmall

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem profileLE_iff_ageLe (d : Nat) (hd : d ≤ 3) (q p : Profile)
    (hq : q.length = 2^d-1) (hp : p.length = 2^d-1) :
    profileLE q p = true ↔ AgeLe (readAge d q) (readAge d p) := by
  have hLen : q.length = p.length := hq.trans hp.symm
  simp only [profileLE,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
    hLen,true_and]
  constructor
  · intro h T
    obtain ⟨i,hi,hEq⟩ := List.mem_map.mp (supportMask_mem d hd T)
    have hip : i ∈ List.range p.length := by
      rw [hp]
      exact hi
    have hh := h i hip
    change capacity q (supportMask d T) ≤ capacity p (supportMask d T)
    rw [← hEq]
    exact hh
  · intro h i hi
    have hm : i+1 ∈ masks d := List.mem_map.mpr
      ⟨i,by rwa [hp] at hi,rfl⟩
    obtain ⟨T,hT⟩ := supportMask_surj d hd (i+1) hm
    have hh := h T
    change capacity q (supportMask d T) ≤ capacity p (supportMask d T) at hh
    rwa [hT] at hh

theorem profileLT_iff_ageLt (d : Nat) (hd : d ≤ 3) (q p : Profile)
    (hq : q.length = 2^d-1) (hp : p.length = 2^d-1) :
    profileLT q p = true ↔
      readAge d q ≠ readAge d p ∧ AgeLe (readAge d q) (readAge d p) := by
  simp only [profileLT,Bool.and_eq_true,decide_eq_true_eq,
    profileLE_iff_ageLe d hd q p hq hp]
  constructor
  · rintro ⟨hn,h⟩
    exact ⟨fun he => hn (readAge_injective_of_length d hd q p hq hp he),h⟩
  · rintro ⟨hn,h⟩
    exact ⟨fun he => hn (congrArg (readAge d) he),h⟩

theorem readAge_clipRaw (d : Nat) (hd : d ≤ 3) (p : Profile) (S : Support d) :
    readAge d (clipRaw d p (supportMask d S)) =
      integerAgeLowerAt d 4 (readAge d p) S (readAge d p S-1) := by
  funext T
  unfold readAge clipRaw
  rw [capacity_map_masks d hd _ _ (supportMask_mem d hd T)]
  by_cases he : T = S
  · subst T
    simp only [integerAgeLowerAt,if_pos rfl,if_true]
    omega
  · have hm : supportMask d T ≠ supportMask d S :=
      fun h => he (supportMask_injective d hd T S h)
    simp [integerAgeLowerAt,he,hm]

theorem readAge_clip (d : Nat) (hd : d ≤ 3) (p : Profile) (S : Support d) :
    readAge d (canonical d (clipRaw d p (supportMask d S))) =
      independentSmallClip d (readAge d p) S := by
  rw [readAge_canonical d hd,readAge_clipRaw d hd]
  rfl

theorem mem_clips_iff (d : Nat) (p q : Profile) :
    q ∈ clips d p ↔ ∃ m ∈ masks d, 1 < capacity p m ∧
      q = canonical d (clipRaw d p m) := by
  unfold clips
  rw [List.mem_eraseDups,List.mem_filterMap]
  constructor
  · rintro ⟨m,hm,h⟩
    by_cases hc : 1 < capacity p m
    · simp only [if_pos hc,Option.some.injEq] at h
      exact ⟨m,hm,hc,h.symm⟩
    · simp [hc] at h
  · rintro ⟨m,hm,hc,rfl⟩
    exact ⟨m,hm,by rw [if_pos hc]⟩

theorem mem_clips_length (d : Nat) (p q : Profile) (h : q ∈ clips d p) :
    q.length = 2^d-1 := by
  obtain ⟨m,hm,hc,rfl⟩ := (mem_clips_iff d p q).mp h
  exact canonical_length d _

theorem mem_clips_iff_realClip (d : Nat) (hd : d ≤ 3) (p q : Profile)
    (hq : q.length = 2^d-1) :
    q ∈ clips d p ↔ IndependentSmallIsClip d (readAge d p) (readAge d q) := by
  rw [mem_clips_iff]
  constructor
  · rintro ⟨m,hm,hc,rfl⟩
    obtain ⟨S,rfl⟩ := supportMask_surj d hd m hm
    exact ⟨S,hc,readAge_clip d hd p S⟩
  · rintro ⟨S,hS,hEq⟩
    refine ⟨supportMask d S,supportMask_mem d hd S,hS,?_⟩
    apply readAge_injective_of_length d hd _ _ hq (canonical_length d _)
    exact hEq.trans (readAge_clip d hd p S).symm

/-- The filtered list retains exactly its maximal distinct clips. -/
theorem mem_covers_iff (d : Nat) (p q : Profile) :
    q ∈ covers d p ↔ q ∈ clips d p ∧
      ∀ r ∈ clips d p, profileLT q r ≠ true := by
  unfold covers
  rw [List.mem_filter]
  constructor
  · rintro ⟨hq,hmax⟩
    refine ⟨hq,?_⟩
    intro r hr he
    have hAny : (clips d p).any (fun r => profileLT q r) = true :=
      List.any_eq_true.mpr ⟨r,hr,he⟩
    simpa [hAny] using hmax
  · rintro ⟨hq,hmax⟩
    refine ⟨hq,?_⟩
    cases hAny : (clips d p).any (fun r => profileLT q r)
    · simp [hAny]
    · obtain ⟨r,hr,he⟩ := List.any_eq_true.mp hAny
      exact False.elim (hmax r hr he)

theorem mem_covers_iff_ageCover (d : Nat) (hd : d ≤ 3) (p q : Profile)
    (hp : p.length = 2^d-1) (hq : q.length = 2^d-1)
    (hAge : IsIntegerGraphAge d 4 (readAge d p)) :
    q ∈ covers d p ↔
      AgeCover (IsIntegerGraphAge d 4) (readAge d q) (readAge d p) := by
  rw [mem_covers_iff,independentSmall_cover_iff_maximal_clip d _ _ hAge,
    mem_clips_iff_realClip d hd p q hq]
  constructor
  · rintro ⟨hClip,hMax⟩
    refine ⟨hClip,?_⟩
    intro R hR hQR
    let r := encodeAge d R
    have hr : r.length = 2^d-1 := encodeAge_length d R
    have hRead : readAge d r = R := readAge_encodeAge d hd R
    have hrClip : r ∈ clips d p :=
      (mem_clips_iff_realClip d hd p r hr).mpr (by rw [hRead]; exact hR)
    by_contra hn
    have hLT : profileLT q r = true := (profileLT_iff_ageLt d hd q r hq hr).mpr
      ⟨by rw [hRead]; exact Ne.symm hn,by rw [hRead]; exact hQR⟩
    exact hMax r hrClip hLT
  · rintro ⟨hClip,hMax⟩
    refine ⟨hClip,?_⟩
    intro r hr hLT
    have hrLen := mem_clips_length d p r hr
    have hR := (mem_clips_iff_realClip d hd p r hrLen).mp hr
    have h := (profileLT_iff_ageLt d hd q r hq hrLen).mp hLT
    exact h.1 (hMax _ hR h.2).symm

/-- Every genuine cover has exactly one well-shaped table
representative in the computed cover list. -/
theorem realCover_exists_table (d : Nat) (hd : d ≤ 3) (p : Profile)
    (hp : p.length = 2^d-1)
    (F : Support d → Nat)
    (h : AgeCover (IsIntegerGraphAge d 4) F (readAge d p)) :
    ∃! q : Profile, q ∈ covers d p ∧ readAge d q = F := by
  let q := encodeAge d F
  have hq : q.length = 2^d-1 := encodeAge_length d F
  have he : readAge d q = F := readAge_encodeAge d hd F
  have hmem : q ∈ covers d p :=
    (mem_covers_iff_ageCover d hd p q hp hq h.upper_age).mpr
      (by rw [he]; exact h)
  refine ⟨q,⟨hmem,he⟩,?_⟩
  intro r hr
  have hrLen := mem_clips_length d p r ((mem_covers_iff d p r).mp hr.1).1
  exact readAge_injective_of_length d hd r q hrLen hq (hr.2.trans he.symm)

/-- The old support mask of a singleton is its one binary bit. -/
theorem supportMask_singleton (d : Nat) (j : Fin d) :
    supportMask d (trackFSingletonSupport d 4 j (by decide)) = 2^j.val := by
  simp [supportMask,trackFSingletonSupport]

theorem supportMask_testBit (d : Nat) (hd : d ≤ 3) :
    ∀ (T : Support d) (j : Fin d),
      (supportMask d T).testBit j.val = true ↔ j ∈ T.1 := by
  interval_cases d <;> decide

/-- Adding a missing sort changes exactly its one binary bit. -/
theorem supportMask_insert_eq (d : Nat) (hd : d ≤ 3) :
    ∀ (U V : Support d) (j : Fin d), j ∉ U.1 →
      (V.1 = insert j U.1 ↔ supportMask d V = supportMask d U + 2^j.val) := by
  interval_cases d <;> decide

def addSupport (d : Nat) (hd : d ≤ 3) (j : Fin d) (U : Support d) : Support d :=
  ⟨insert j U.1, ⟨⟨j,Finset.mem_insert_self _ _⟩, by
    have hCard : (insert j U.1).card ≤ d := by
      simpa using Finset.card_le_card
        (Finset.subset_univ (insert j U.1))
    omega⟩⟩

def RealCodeReady (d : Nat) (F : Support d → Nat) (j : Fin d) : Prop :=
  F (trackFSingletonSupport d 4 j (by decide)) = 1 ∧
    ∀ U V : Support d, j ∉ U.1 → V.1 = insert j U.1 → F V = F U

/-- The full legal zero-passing code test, including all mixed
supports, agrees with the finite machine. -/
theorem codeReady_iff_real (d : Nat) (hd : d ≤ 3) (p : Profile) (j : Fin d) :
    codeReady d p j.val = true ↔ RealCodeReady d (readAge d p) j := by
  simp only [codeReady,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
    RealCodeReady,readAge,supportMask_singleton]
  constructor
  · rintro ⟨hSingle,hErase⟩
    refine ⟨hSingle,?_⟩
    intro U V hNot hInsert
    have hBit : (supportMask d U).testBit j.val = false := by
      cases hb : (supportMask d U).testBit j.val
      · rfl
      · exact False.elim (hNot ((supportMask_testBit d hd U j).mp hb))
    have hEq := hErase (supportMask d U) (supportMask_mem d hd U)
    rw [hBit] at hEq
    have he := (supportMask_insert_eq d hd U V j hNot).mp hInsert
    rw [he]
    simpa using hEq
  · rintro ⟨hSingle,hErase⟩
    refine ⟨hSingle,?_⟩
    intro m hm
    obtain ⟨U,rfl⟩ := supportMask_surj d hd m hm
    cases hBit : (supportMask d U).testBit j.val
    · have hn : j ∉ U.1 := by
        intro h
        have hh := (supportMask_testBit d hd U j).mpr h
        rw [hBit] at hh
        contradiction
      let V := addSupport d hd j U
      have he := (supportMask_insert_eq d hd U V j hn).mp rfl
      have hh := hErase U V hn rfl
      rw [he] at hh
      simpa [hBit] using hh
    · simp [hBit]

/-- The actual deletion map agrees with the arithmetic label shift. -/
theorem deleteMap_eq_succAbove (d : Nat) (hd : d+1 ≤ 3) :
    ∀ (j : Fin (d+1)) (i : Fin d),
      deleteMap j.val i.val = (Fin.succAboveEmb j i).val := by
  have hd' : d ≤ 2 := by omega
  interval_cases d <;> decide

theorem supportMask_delete_image (d : Nat) (hd : d+1 ≤ 3) :
    ∀ (j : Fin (d+1)) (T : Support d),
      imageMask (d+1) d (deleteMap j.val) (supportMask d T) =
        supportMask (d+1) (trackFMapSupport (Fin.succAboveEmb j) T) := by
  have hd' : d ≤ 2 := by omega
  interval_cases d <;> decide

theorem readAge_codeProfile (d : Nat) (hd : d+1 ≤ 3) (p : Profile)
    (j : Fin (d+1)) :
    readAge d (codeProfile (d+1) p j.val) =
      fun T => readAge (d+1) p (trackFMapSupport (Fin.succAboveEmb j) T) := by
  funext T
  have hdd : d ≤ 3 := by omega
  unfold readAge codeProfile
  simp only [Nat.add_sub_cancel]
  rw [capacity_map_masks d hdd _ _ (supportMask_mem d hdd T),
    supportMask_delete_image d hd j T]

/-- Actual ordered collapse; adjacent daughters j and j+1 have
the same parent, and the order of all other labels is preserved. -/
def collapseSort (d : Nat) (j : Fin d) (i : Fin (d+1)) : Fin d :=
  ⟨splitMap j.val i.val,by
    unfold splitMap
    split_ifs
    · have hj := j.isLt
      omega
    · have hi := i.isLt
      omega⟩

def positiveDaughter (d : Nat) (j : Fin d) : Fin (d+1) :=
  ⟨j.val+1,by have hj := j.isLt; omega⟩

theorem supportMask_split_image (d : Nat) (hd : d+1 ≤ 3) :
    ∀ (j : Fin d) (T : Support (d+1)),
      imageMask d (d+1) (splitMap j.val) (supportMask (d+1) T) =
        supportMask d (integerGraphSupportImage (collapseSort d j) T) := by
  have hd' : d ≤ 2 := by omega
  interval_cases d <;> decide

theorem supportMask_positive_singleton_iff (d : Nat) (hd : d+1 ≤ 3) :
    ∀ (j : Fin d) (T : Support (d+1)),
      supportMask (d+1) T = 2^(j.val+1) ↔
        T = trackFSingletonSupport (d+1) 4 (positiveDaughter d j) (by decide) := by
  have hd' : d ≤ 2 := by omega
  interval_cases d <;> decide

/-- The literal ordered split formula in the manuscript, on every
actual support of the enlarged front. This is a numerical identity,
not the geometric compatible-split existence theorem. -/
theorem readAge_splitProfile (d : Nat) (hd : d+1 ≤ 3) (p : Profile) (j : Fin d) :
    readAge (d+1) (splitProfile d p j.val) =
      fun T => if T = trackFSingletonSupport (d+1) 4 (positiveDaughter d j) (by decide)
        then min (readAge d p (trackFSingletonSupport d 4 j (by decide))) 2
        else readAge d p (integerGraphSupportImage (collapseSort d j) T) := by
  funext T
  unfold readAge splitProfile
  rw [capacity_map_masks (d+1) hd _ _ (supportMask_mem (d+1) hd T)]
  have he := supportMask_positive_singleton_iff d hd j T
  by_cases h : T = trackFSingletonSupport (d+1) 4 (positiveDaughter d j) (by decide)
  · simp only [if_pos (he.mpr h),if_pos h,supportMask_singleton]
  · simp only [if_neg (fun hm => h (he.mp hm)),if_neg h,
      supportMask_split_image d hd j T]

end Kk.IndependentSmall
