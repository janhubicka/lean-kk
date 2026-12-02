import Kk.IndependentSmallTerminalCompletion
import Kk.ResolvedEventDescriptor
import Kk.ResolvedEventBirthGeometry
import Kk.ResolvedFairCodingNeutrality
import Kk.IndependentSmallPrivateSplit

/-!
# Local native independent-set transitions

All statements concern actual resolved-event certificates. A code is
controlled on every support of the surviving selected front, including
the two-survivor support of a triple. A private marker has only one
positive old class, and its singleton cap at two is canonical.
-/

namespace Kk
open IndependentSmall

/-- A saturated singleton coding class can be adjoined to any
nonempty union of survivor classes to which it is nonadjacent.
The full support maximum is unchanged: any clique containing the
coded original is a singleton, and the survivor union is occupied. -/
theorem ResolvedLiveStage.saturatedCode_independent_support {d : Nat}
    {W : Set Nat} {sort : Nat → Fin d} (s : ResolvedLiveStage d 4 W sort)
    (r : Nat) (hSat : s.oldAge = s.futureAge)
    (hSingleton : ∀ x ∈ W, sort x = sort r → x = r)
    (T U : IntegerGraphSupport d 4)
    (hT : T.1 = insert (sort r) U.1)
    (hOccupied : ∃ v ∈ W, sort v ∈ U.1)
    (hNonedge : ∀ v ∈ W, sort v ∈ U.1 → s.edge r v = false) :
    s.oldAge T = s.oldAge U := by
  classical
  rw [hSat]
  change resolvedActualAge s.edge 4 W sort T = resolvedActualAge s.edge 4 W sort U
  obtain ⟨v,hv,hvU⟩ := hOccupied
  have hOne : 1 ≤ resolvedActualAge s.edge 4 W sort U := by
    have hc : IsDirectedCliqueOn s.edge ({v} : Finset Nat) := by
      intro x hx y hy hxy
      exact False.elim (hxy ((Finset.mem_singleton.mp hx).trans
        (Finset.mem_singleton.mp hy).symm))
    have hh := resolvedActualAge_count_le s.edge W sort ({v} : Finset Nat)
      (by simp) (by intro x hx; exact (Finset.mem_singleton.mp hx).symm ▸ hv) hc U
    have hf : ({v} : Finset Nat).filter (fun x => sort x ∈ U.1) = {v} := by
      ext x
      simp only [Finset.mem_filter,Finset.mem_singleton]
      constructor
      · exact And.left
      · intro hx
        subst x
        exact ⟨rfl,hvU⟩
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
        · have hEdge := hClique r hrC x hx (fun h => he h.symm)
          rw [hNonedge x (hMem x hx).1 hX] at hEdge
          cases hEdge
      have hSmallC : C.card ≤ 1 := by simpa using Finset.card_le_card hSub
      exact hSmallC.trans hOne
    · have hUall : ∀ x ∈ C, sort x ∈ U.1 := by
        intro x hx
        have hX := (hMem x hx).2
        rw [hT] at hX
        rcases Finset.mem_insert.mp hX with hX | hX
        · exact False.elim (hrC (hSingleton x (hMem x hx).1 hX ▸ hx))
        · exact hX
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
      rw [hT]
      exact Finset.mem_insert_of_mem (hMem x hx).2
    have hh := resolvedActualAge_count_le s.edge W sort C hSmall
      (fun x hx => (hMem x hx).1) hClique T
    have hf : C.filter (fun x => sort x ∈ T.1) = C := by
      ext x
      simp only [Finset.mem_filter]
      exact ⟨And.left,fun hx => ⟨hx,hTall x hx⟩⟩
    rwa [hf] at hh

/-- At the actual selected code, the ENTIRE selected age passes the
independent code test. No pairwise-to-triple inference is used. -/
theorem ResolvedEventCertificate.independent_code_ready {W : Set Nat} {r n : Nat}
    {e : ResolvedEvent} (h : ResolvedEventCertificate W r e)
    (hKind : e.kind = .code) (target : Fin n → Nat)
    (ht : ∀ i, target i ∈ W) (j : Fin n)
    (hj : target j = r)
    (hNonedge : ∀ i, i ≠ j → e.edge r (target i) = false) :
    RealCodeReady n (resolvedTargetAge e.edge 4 e.preOld target) j := by
  classical
  cases h with
  | marker => simp at hKind
  | cover => simp at hKind
  | code s hr hSat hExact hSingleton hConst =>
      rename_i d sort
      let F := resolvedTargetAge s.edge 4 s.old target
      let pi : Fin n → Fin d := fun i => sort (target i)
      have hPull (T : Support n) : F T = s.oldAge (integerGraphSupportImage pi T) :=
        s.targetAge_pullback target ht (by decide) T
      change RealCodeReady n F j
      constructor
      · rw [hPull]
        apply s.saturatedCode_singleton_capacity r hr hSat hSingleton
        change ({j} : Finset (Fin n)).image pi = {sort r}
        rw [Finset.image_singleton]
        simp only [pi,hj]
      · intro U V hU hV
        rw [hPull,hPull]
        apply s.saturatedCode_independent_support r hSat hSingleton
          (integerGraphSupportImage pi V) (integerGraphSupportImage pi U)
        · change V.1.image pi = insert (sort r) (U.1.image pi)
          rw [hV,Finset.image_insert]
          simp only [pi,hj]
        · obtain ⟨i,hi⟩ := U.2.1
          refine ⟨target i,ht i,?_⟩
          change pi i ∈ U.1.image pi
          exact Finset.mem_image.mpr ⟨i,hi,rfl⟩
        · intro v hv hMem
          change sort v ∈ U.1.image pi at hMem
          obtain ⟨i,hi,he⟩ := Finset.mem_image.mp hMem
          have hij : i ≠ j := fun heq => hU (heq ▸ hi)
          exact (hConst v hv (target i) (ht i) he.symm).trans (hNonedge i hij)

/-- Code removal is the exact numerical transition after deleting
its selected class. The complete survivor age is neutral across
the code, regardless of the total number of old classes. -/
theorem ResolvedEventCertificate.independent_code_table {W : Set Nat} {r d : Nat}
    {e : ResolvedEvent} (h : ResolvedEventCertificate W r e)
    (hKind : e.kind = .code) (hd : d+1 ≤ 3)
    (target : Fin (d+1) → Nat) (ht : ∀ i, target i ∈ W) (j : Fin (d+1))
    (hj : target j = r)
    (hNonedge : ∀ i, i ≠ j → e.edge r (target i) = false)
    (hSurvive : ∀ i : Fin d, target (Fin.succAboveEmb j i) ≠ r) :
    let p := encodeAge (d+1) (resolvedTargetAge e.edge 4 e.preOld target)
    codeReady (d+1) p j.val = true ∧
    encodeAge d (resolvedTargetAge e.edge 4 e.postOld
      (fun i => target (Fin.succAboveEmb j i))) = codeProfile (d+1) p j.val := by
  dsimp only
  let F := resolvedTargetAge e.edge 4 e.preOld target
  let p := encodeAge (d+1) F
  have hp : readAge (d+1) p = F := readAge_encodeAge (d+1) hd F
  have hReady := h.independent_code_ready hKind target ht j hj hNonedge
  constructor
  · apply (codeReady_iff_real (d+1) hd p j).mpr
    rw [hp]
    exact hReady
  · have hNeutral := h.code_targetAge_neutral hKind
      (fun i => target (Fin.succAboveEmb j i))
      (fun i => ⟨ht _,hSurvive i⟩)
    rw [← hNeutral,resolvedTargetAge_reindex _ _ target (Fin.succAboveEmb j) (by decide)]
    apply readAge_injective_of_length d (by omega) _ _
      (encodeAge_length d _) (by simp [codeProfile,masks])
    rw [readAge_encodeAge d (by omega),readAge_codeProfile_image d hd p j,hp]

/-- At capacity three the singleton cap at two changes exactly one
table entry, so it is a true cover; below three it is neutral. -/
theorem k4_singleton_cap_two_cover_or_eq (d : Nat)
    (F : Support d → Nat) (hF : IsIntegerGraphAge d 4 F) (j : Fin d) :
    let J := trackFSingletonSupport d 4 j (by decide)
    let L := integerAgeLowerAt d 4 F J 2
    L = F ∨ AgeCover (IsIntegerGraphAge d 4) L F := by
  classical
  dsimp only
  let J := trackFSingletonSupport d 4 j (by decide)
  let L := integerAgeLowerAt d 4 F J 2
  have hOther (T : Support d) (hT : T ≠ J) : L T = F T := by
    simp [L,integerAgeLowerAt,hT]
  have hAt : L J = min (F J) 2 := by simp [L,integerAgeLowerAt]
  by_cases hLow : F J ≤ 2
  · left
    funext T
    by_cases hT : T = J
    · subst T
      exact hAt.trans (Nat.min_eq_left hLow)
    · exact hOther T hT
  · right
    have hMax : F J = 3 := by have hb := (hF.1 J).2; omega
    have hTwo : L J = 2 := by rw [hAt,hMax]; decide
    have hLE : AgeLe L F := by
      intro T
      by_cases hT : T = J
      · subst T
        rw [hTwo,hMax]
        decide
      · rw [hOther T hT]
    refine ⟨k4_singleton_cap_two_is_age d F hF j,hF,hLE,?_,?_⟩
    · intro he
      have heJ := congrFun he J
      change L J = F J at heJ
      omega
    · intro G _hG hLG hGF
      have hGJ₁ := hLG J
      have hGJ₂ := hGF J
      change L J ≤ G J at hGJ₁
      have hChoice : G J = L J ∨ G J = F J := by omega
      have hSame (T : Support d) (hT : T ≠ J) : G T = F T := by
        have hl := hLG T
        change L T ≤ G T at hl
        rw [hOther T hT] at hl
        exact le_antisymm (hGF T) hl
      rcases hChoice with hEq | hEq
      · left
        funext T
        by_cases hT : T = J
        · subst T
          exact hEq
        · exact (hSame T hT).trans (hOther T hT).symm
      · right
        funext T
        by_cases hT : T = J
        · subst T
          exact hEq
        · exact hSame T hT

theorem rawCliqueBlockBound_marker_eq (d : Nat)
    (F : Support d → Nat) (j : Fin d) :
    rawCliqueBlockBound 4 1 F (trackFSingletonSupport d 4 j (by decide)) =
      integerAgeLowerAt d 4 F (trackFSingletonSupport d 4 j (by decide)) 2 := by
  rfl

/-- Marker columns on distinct old selected classes are either all
zero or positive on a unique representative. If the age changes,
the actual marker is the uniquely determined singleton cover. -/
theorem ResolvedEventCertificate.marker_independent_descriptor
    {W : Set Nat} {r n : Nat} {e : ResolvedEvent}
    (h : ResolvedEventCertificate W r e) (hKind : e.kind = .marker)
    (target : Fin n → Nat) (ht : ∀ i, target i ∈ W)
    (hDistinct : ∀ i j : Fin n, i ≠ j →
      ∃ p ∈ e.preOld, e.edge p (target i) ≠ e.edge p (target j))
    (hStrict : resolvedTargetAge e.edge 4 e.postOld target ≠
      resolvedTargetAge e.edge 4 e.preOld target) :
    let L := resolvedTargetAge e.edge 4 e.postOld target
    let F := resolvedTargetAge e.edge 4 e.preOld target
    ∃ U : Support n,
      AgeCover (IsIntegerGraphAge n 4) L F ∧ L U < F U ∧
      (∀ V : Support n, V.1 ⊆ U.1 → V.1 ≠ U.1 → L V = F V) ∧
      e.block.length = 3 - L U ∧
      ∀ p ∈ e.block, ∀ i, e.edge p (target i) = decide (i ∈ U.1) := by
  classical
  dsimp only
  let F := resolvedTargetAge e.edge 4 e.preOld target
  let L := resolvedTargetAge e.edge 4 e.postOld target
  have hAux : e.kind ≠ .code := by rw [hKind]; decide
  obtain ⟨q,hq⟩ := h.marker_block_singleton hKind
  have hqMem : q ∈ e.block := by simp [hq]
  have hPos : ∃ j, e.edge q (target j) = true := by
    by_contra hn
    apply hStrict
    apply h.aux_targetAge_zero_neutral target
    intro p hp i
    have he : p = q := by simpa [hq] using hp
    subst p
    cases hb : e.edge q (target i)
    · rfl
    · exact False.elim (hn ⟨i,hb⟩)
  obtain ⟨j,hj⟩ := hPos
  let J := trackFSingletonSupport n 4 j (by decide)
  have hBits : ∀ p ∈ e.block, ∀ i, e.edge p (target i) = decide (i ∈ J.1) := by
    intro p hp i
    have he : p = q := by simpa [hq] using hp
    subst p
    change e.edge q (target i) = decide (i ∈ ({j} : Finset (Fin n)))
    by_cases hi : i = j
    · subst i
      simpa using hj
    · have hz : e.edge q (target i) = false := by
        cases hb : e.edge q (target i)
        · rfl
        · obtain ⟨a,ha,hNe⟩ := hDistinct i j hi
          exact False.elim (hNe (h.marker_positive_same_old hKind q hqMem
            (target i) (target j) (ht i) (ht j) hb hj a ha))
      simp [hi,hz]
  have hLen : e.block.length = 1 := by simp [hq]
  have hClip := h.aux_targetAge_clip hAux target J hBits
  change L = integerGraphAgeCanonical n 4 (rawCliqueBlockBound 4 e.block.length F J) at hClip
  rw [hLen,rawCliqueBlockBound_marker_eq,
    k4_canonical_singleton_cap_two n F (h.preTargetAge_is_age target ht) j] at hClip
  have hCov : AgeCover (IsIntegerGraphAge n 4) L F := by
    rcases k4_singleton_cap_two_cover_or_eq n F (h.preTargetAge_is_age target ht) j with he | hc
    · exact False.elim (hStrict (hClip.trans he))
    · rw [hClip]
      exact hc
  change L = integerAgeLowerAt n 4 F J 2 at hClip
  have hAt : L J = min (F J) 2 := by
    rw [hClip]
    exact ite_eq_left rfl
  have hOther (T : Support n) (hT : T ≠ J) : L T = F T := by
    rw [hClip]
    exact ite_eq_right hT
  have hDrop : L J < F J := by
    by_contra hn
    apply hCov.strict
    funext T
    by_cases he : T = J
    · subst T
      exact le_antisymm (hCov.le J) (Nat.le_of_not_gt hn)
    · exact hOther T he
  have hMax : F J = 3 := by
    have hh := (hCov.upper_age.1 J).2
    omega
  have hTwo : L J = 2 := by rw [hAt,hMax]; decide
  refine ⟨J,hCov,hDrop,?_,?_,hBits⟩
  · intro V _hSub hNe
    exact hOther V (fun he => hNe (congrArg Subtype.val he))
  · change e.block.length = 3 - L J
    omega

/-- Covers and markers which change an already separated selected
front have precisely the same age-determined descriptor interface. -/
theorem ResolvedEventCertificate.independent_aux_descriptor
    {W : Set Nat} {r n : Nat} {e : ResolvedEvent}
    (h : ResolvedEventCertificate W r e) (hAux : e.kind ≠ .code)
    (target : Fin n → Nat) (ht : ∀ i, target i ∈ W)
    (hDistinct : ∀ i j : Fin n, i ≠ j →
      ∃ p ∈ e.preOld, e.edge p (target i) ≠ e.edge p (target j))
    (hStrict : resolvedTargetAge e.edge 4 e.postOld target ≠
      resolvedTargetAge e.edge 4 e.preOld target) :
    let L := resolvedTargetAge e.edge 4 e.postOld target
    let F := resolvedTargetAge e.edge 4 e.preOld target
    ∃ U : Support n,
      AgeCover (IsIntegerGraphAge n 4) L F ∧ L U < F U ∧
      (∀ V : Support n, V.1 ⊆ U.1 → V.1 ≠ U.1 → L V = F V) ∧
      e.block.length = 3 - L U ∧
      ∀ p ∈ e.block, ∀ i, e.edge p (target i) = decide (i ∈ U.1) := by
  by_cases hCover : e.kind = .cover
  · exact h.cover_descriptor hCover target ht hDistinct hStrict
  · have hMarker : e.kind = .marker := by cases he : e.kind <;> simp_all
    exact h.marker_independent_descriptor hMarker target ht hDistinct hStrict

/-- Two lists representing the same old prefix classes have the
full canonical pullback age, also when the map duplicates a class. -/
theorem resolvedTargetAge_pullback_columns {d n : Nat}
    (E : Nat → Nat → Bool) (P : Finset Nat)
    (old : Fin d → Nat) (new : Fin n → Nat) (pi : Fin n → Fin d)
    (hOld : ∀ p ∈ P, ∀ i, E p (new i) = E p (old (pi i))) :
    resolvedTargetAge E 4 P new =
      fun U => resolvedTargetAge E 4 P old (integerGraphSupportImage pi U) := by
  have hEq : resolvedTargetAge E 4 P new =
      resolvedTargetAge E 4 P (fun i => old (pi i)) := by
    unfold resolvedTargetAge
    rw [resolvedOldCanonical_congr_columns (ell := 4) E P
      (fun p i => E p (old (pi i))) (fun p i => E p (new i)) hOld]
  exact hEq.trans (resolvedTargetAge_reindex E P old pi (by decide))

/-- The selected positive daughter of an actual marker receives
exactly the singleton cap, while every mixed support is pulled
back from the old parent tuple. The labels are the ordered ones. -/
theorem ResolvedEventCertificate.independent_split_table
    {W : Set Nat} {r d : Nat} {e : ResolvedEvent}
    (h : ResolvedEventCertificate W r e) (hKind : e.kind = .marker)
    (hd : d+1 ≤ 3) (old : Fin d → Nat) (new : Fin (d+1) → Nat)
    (ht : ∀ i, old i ∈ W) (j : Fin d)
    (hOld : ∀ p ∈ e.preOld, ∀ i,
      e.edge p (new i) = e.edge p (old (collapseSort d j i)))
    (hBits : ∀ p ∈ e.block, ∀ i,
      e.edge p (new i) = decide (i = positiveDaughter d j)) :
    let p := encodeAge d (resolvedTargetAge e.edge 4 e.preOld old)
    encodeAge (d+1) (resolvedTargetAge e.edge 4 e.postOld new) =
      splitProfile d p j.val := by
  classical
  dsimp only
  let F := resolvedTargetAge e.edge 4 e.preOld old
  let p := encodeAge d F
  let pi := collapseSort d j
  let J := trackFSingletonSupport (d+1) 4 (positiveDaughter d j) (by decide)
  let G : Support (d+1) → Nat := fun U => F (integerGraphSupportImage pi U)
  have hG : IsIntegerGraphAge (d+1) 4 G :=
    isIntegerGraphAge_pullback pi (by decide) F (h.preTargetAge_is_age old ht)
  have hPre : resolvedTargetAge e.edge 4 e.preOld new = G :=
    resolvedTargetAge_pullback_columns e.edge e.preOld old new pi hOld
  have hAux : e.kind ≠ .code := by rw [hKind]; decide
  have hColumn : ∀ q ∈ e.block, ∀ i, e.edge q (new i) = decide (i ∈ J.1) := by
    intro q hq i
    change e.edge q (new i) = decide (i ∈ ({positiveDaughter d j} : Finset (Fin (d+1))))
    simpa using hBits q hq i
  obtain ⟨q,hq⟩ := h.marker_block_singleton hKind
  have hLen : e.block.length = 1 := by simp [hq]
  have hClip := h.aux_targetAge_clip hAux new J hColumn
  rw [hLen,hPre,rawCliqueBlockBound_marker_eq,
    k4_canonical_singleton_cap_two (d+1) G hG (positiveDaughter d j)] at hClip
  apply readAge_injective_of_length (d+1) hd _ _
    (encodeAge_length _ _) (by simp [splitProfile,masks])
  rw [readAge_encodeAge (d+1) hd,hClip,readAge_splitProfile_clipped d hd p j]
  have hp : readAge d p = F := readAge_encodeAge d (by omega) F
  rw [hp]

end Kk

namespace Kk.IndependentSmall

/-- An actual mathematical cover becomes an outgoing edge of the
finite machine, not merely an order-decreasing transition. -/
theorem nativeCover_table_mem (d : Nat) (hd : d ≤ 3)
    (F L : Support d → Nat) (h : AgeCover (IsIntegerGraphAge d 4) L F) :
    encodeAge d L ∈ covers d (encodeAge d F) := by
  apply (mem_covers_iff_ageCover d hd _ _
    (encodeAge_length d F) (encodeAge_length d L) _).mpr
  · rw [readAge_encodeAge d hd,readAge_encodeAge d hd]
    exact h
  · rw [readAge_encodeAge d hd]
    exact h.upper_age

theorem outgoing_cover_intro (d remaining : Nat) (p q : Profile)
    (hd : 0 < d) (hq : q ∈ covers d p) :
    (⟨.cover,⟨d,remaining,q⟩⟩ : Step) ∈ outgoing ⟨d,remaining,p⟩ := by
  simp only [outgoing,List.mem_toFinset,outgoingList,ite_eq_right (Nat.ne_of_gt hd),
    List.mem_append]
  exact Or.inl (Or.inl (List.mem_map.mpr ⟨q,hq,rfl⟩))

theorem outgoing_split_intro (d remaining : Nat) (p : Profile)
    (j : Fin d) (hr : 0 < remaining) :
    (⟨.split j.val,⟨d+1,remaining-1,splitProfile d p j.val⟩⟩ : Step) ∈
      outgoing ⟨d,remaining,p⟩ := by
  have hd : 0 < d := Nat.zero_lt_of_lt j.isLt
  simp only [outgoing,List.mem_toFinset,outgoingList,ite_eq_right (Nat.ne_of_gt hd),
    ite_eq_right (Nat.ne_of_gt hr),List.mem_append]
  exact Or.inl (Or.inr (List.mem_map.mpr ⟨j.val,List.mem_range.mpr j.isLt,rfl⟩))

theorem outgoing_code_intro (d remaining : Nat) (p : Profile)
    (j : Fin d) (hReady : codeReady d p j.val = true) :
    (⟨.code j.val,⟨d-1,remaining,codeProfile d p j.val⟩⟩ : Step) ∈
      outgoing ⟨d,remaining,p⟩ := by
  have hd : 0 < d := Nat.zero_lt_of_lt j.isLt
  simp only [outgoing,List.mem_toFinset,outgoingList,ite_eq_right (Nat.ne_of_gt hd),
    List.mem_append]
  exact Or.inr (List.mem_map.mpr ⟨j.val,List.mem_filter.mpr
    ⟨List.mem_range.mpr j.isLt,hReady⟩,rfl⟩)

end Kk.IndependentSmall
