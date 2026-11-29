import Kk.ResolvedDiaryRetention
import Kk.FiniteOldColumnAgePositive
import Kk.IntegerAgeCoverRestriction
import Mathlib.Tactic

/-!
# Actual visible-event descriptors

The full cover certificate determines the essential selected support
and the literal number of old vertices in its block. An injective
choice of occupied-class representatives is used for the cover.
The raw event edge table itself supplies the positive column.
-/

namespace Kk

set_option maxHeartbeats 400000

/-- A surviving essential support has a unique preimage and remains
the inclusion-minimal changed support of the restricted cover. -/
theorem integerGraphAge_cover_restriction_descriptor {e d ell : Nat}
    (pi : Fin e → Fin d) (hi : Function.Injective pi) (hell : 0 < ell)
    (lower upper : IntegerGraphSupport d ell → Nat)
    (hCover : AgeCover (IsIntegerGraphAge d ell) lower upper)
    (T : IntegerGraphSupport d ell) (hChanged : lower T < upper T)
    (hMin : ∀ U : IntegerGraphSupport d ell, U.1 ⊆ T.1 → U.1 ≠ T.1 →
      lower U = upper U)
    (hStrict : (fun U => lower (integerGraphSupportImage pi U)) ≠
      (fun U => upper (integerGraphSupportImage pi U))) :
    ∃ U : IntegerGraphSupport e ell,
      integerGraphSupportImage pi U = T ∧
      (∀ i, pi i ∈ T.1 ↔ i ∈ U.1) ∧
      lower (integerGraphSupportImage pi U) < upper (integerGraphSupportImage pi U) ∧
      (∀ V : IntegerGraphSupport e ell, V.1 ⊆ U.1 → V.1 ≠ U.1 →
        lower (integerGraphSupportImage pi V) = upper (integerGraphSupportImage pi V)) := by
  classical
  have hSurvive := (integerGraphAge_cover_restriction_strict_iff pi hi hell
    lower upper hCover T hChanged hMin).mp hStrict
  obtain ⟨U,hU⟩ := integerGraphSupportImage_exists_of_subset pi hi T hSurvive
  have hImage : U.1.image pi = T.1 := congrArg Subtype.val hU
  refine ⟨U,hU,?_,?_,?_⟩
  · intro i
    rw [← hImage]
    constructor
    · intro h
      obtain ⟨j,hj,he⟩ := Finset.mem_image.mp h
      exact hi he ▸ hj
    · intro h
      exact Finset.mem_image.mpr ⟨i,h,rfl⟩
  · rw [hU]
    exact hChanged
  · intro V hVU hNe
    apply hMin
    · rw [← hImage]
      intro j hj
      obtain ⟨i,hi',rfl⟩ := Finset.mem_image.mp hj
      exact Finset.mem_image.mpr ⟨i,hVU hi',rfl⟩
    · intro he
      have he' : integerGraphSupportImage pi V = integerGraphSupportImage pi U := by
        apply Subtype.ext
        exact he.trans hImage.symm
      exact hNe (congrArg Subtype.val (integerGraphSupportImage_injective pi hi he'))

/-- Validity of the complete pre-old pool of every event. The marker
case uses the actual simultaneous batch extension, restricted to the
old names and already inserted markers. -/
theorem ResolvedEventCertificate.preOld_live_valid {W : Set Nat} {r : Nat}
    {e : ResolvedEvent} (h : ResolvedEventCertificate W r e) :
    (∀ p ∈ e.preOld, p ∉ W) ∧ ResolvedLiveFree e.edge 4 e.preOld W := by
  cases h with
  | marker s sort f hEven hSafe hExact i hMixed R hR hNot =>
      let t := s.refineBatch sort f hEven hSafe
      have hSub : s.old ∪ R ⊆ t.old := by
        intro p hp
        change p ∈ s.old ∪ resolvedMarkerNames s.old W sort f
        rcases Finset.mem_union.mp hp with hp | hp
        · exact Finset.mem_union.mpr (Or.inl hp)
        · exact Finset.mem_union.mpr (Or.inr (hR hp))
      exact ⟨fun p hp => t.separated p (hSub hp),
        fun C hC hc => t.free C
          (fun p hp => (hC p hp).imp (fun hm => hSub hm) id) hc⟩
  | cover s Q T hPQ hQW hBudget =>
      let t := s.insertBlock Q T hPQ hQW hBudget
      have hSub : s.old ⊆ t.old := Finset.subset_union_left
      exact ⟨fun p hp => t.separated p (hSub hp),
        fun C hC hc => t.free C
          (fun p hp => (hC p hp).imp (fun hm => hSub hm) id) hc⟩
  | code s => exact ⟨s.separated,s.free⟩

theorem ResolvedEventCertificate.postOld_live_free {W : Set Nat} {r : Nat}
    {e : ResolvedEvent} (h : ResolvedEventCertificate W r e) :
    ResolvedLiveFree e.edge 4 e.postOld W := by
  cases h with
  | marker s sort f hEven hSafe hExact i hMixed R hR hNot =>
      let t := s.refineBatch sort f hEven hSafe
      have hSub : (s.old ∪ R) ∪ [resolvedMarkerName s.old i].toFinset ⊆ t.old := by
        intro p hp
        change p ∈ s.old ∪ resolvedMarkerNames s.old W sort f
        rcases Finset.mem_union.mp hp with hp | hp
        · rcases Finset.mem_union.mp hp with hp | hp
          · exact Finset.mem_union.mpr (Or.inl hp)
          · exact Finset.mem_union.mpr (Or.inr (hR hp))
        · have he : p = resolvedMarkerName s.old i := by simpa using hp
          subst p
          exact Finset.mem_union.mpr (Or.inr
            ((mem_resolvedMarkerNames s.old W sort f _).mpr ⟨i,hMixed,rfl⟩))
      exact fun C hC hc => t.free C
        (fun p hp => (hC p hp).imp (fun hm => hSub hm) id) hc
  | cover s Q T hPQ hQW hBudget =>
      let t := s.insertBlock Q T hPQ hQW hBudget
      change ResolvedLiveFree t.edge 4 (s.old ∪ Q.sort.toFinset) W
      rw [Finset.sort_toFinset]
      exact t.free
  | code s hr =>
      intro C hC hc
      apply s.free C _ hc
      intro p hp
      rcases hC p hp with hp | hp
      · rcases Finset.mem_union.mp hp with hp | hp
        · exact Or.inl hp
        · have he : p = r := by simpa using hp
          exact Or.inr (he.symm ▸ hr)
      · exact Or.inr hp

/-- Every actual selected target admits a singleton over the old pool.
The full canonical age is therefore genuine, including all repeated
sort labels. No canonical-age positivity hypothesis is assumed. -/
theorem resolvedTargetAge_is_age_of_live {n : Nat}
    (E : Nat → Nat → Bool) (P : Finset Nat) (W : Set Nat)
    (target : Fin n → Nat) (hT : ∀ i, target i ∈ W)
    (hSep : ∀ p ∈ P, p ∉ W) (hSym : ∀ x y, E x y = E y x)
    (hFree : ResolvedLiveFree E 4 P W) :
    IsIntegerGraphAge n 4 (resolvedTargetAge E 4 P target) := by
  classical
  unfold resolvedTargetAge
  apply finiteOldColumnCanonical_is_age_of_singleton_safe E 4 n (by decide)
  intro i
  obtain ⟨C,hC,hClique,hCard⟩ :=
    finiteDirectedCliqueCapacity_attained E (P.filter (fun p => E p (target i) = true))
  have hNot : target i ∉ C := by
    intro h
    exact hSep (target i) (Finset.mem_filter.mp (hC h)).1 (hT i)
  have hAll : ∀ p ∈ insert (target i) C, p ∈ P ∨ p ∈ W := by
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hp
    · exact Or.inr (hT i)
    · exact Or.inl (Finset.mem_filter.mp (hC hp)).1
  have hNew : IsDirectedCliqueOn E (insert (target i) C) := by
    intro x hx y hy hxy
    rcases Finset.mem_insert.mp hx with rfl | hx
    · rcases Finset.mem_insert.mp hy with rfl | hy
      · exact False.elim (hxy rfl)
      · exact (hSym (target i) y).trans (Finset.mem_filter.mp (hC hy)).2
    · rcases Finset.mem_insert.mp hy with rfl | hy
      · exact (Finset.mem_filter.mp (hC hx)).2
      · exact hClique x hx y hy hxy
  have hb := hFree _ hAll hNew
  rw [Finset.card_insert_of_notMem hNot] at hb
  omega

theorem ResolvedEventCertificate.preTargetAge_is_age {W : Set Nat} {r n : Nat}
    {e : ResolvedEvent} (h : ResolvedEventCertificate W r e)
    (target : Fin n → Nat) (hT : ∀ i, target i ∈ W) :
    IsIntegerGraphAge n 4 (resolvedTargetAge e.edge 4 e.preOld target) :=
  resolvedTargetAge_is_age_of_live e.edge e.preOld W target hT
    h.preOld_live_valid.1 h.edge_sym h.preOld_live_valid.2

theorem ResolvedEventCertificate.auxPostTargetAge_is_age {W : Set Nat} {r n : Nat}
    {e : ResolvedEvent} (h : ResolvedEventCertificate W r e)
    (hAux : e.kind ≠ .code)
    (target : Fin n → Nat) (hT : ∀ i, target i ∈ W) :
    IsIntegerGraphAge n 4 (resolvedTargetAge e.edge 4 e.postOld target) := by
  apply resolvedTargetAge_is_age_of_live e.edge e.postOld W target hT
    _ h.edge_sym h.postOld_live_free
  intro p hp
  rcases Finset.mem_union.mp hp with hp | hp
  · exact h.preOld_live_valid.1 p hp
  · exact h.auxiliary_block_not_live hAux p (List.mem_toFinset.mp hp)

/-- Empty positive column creates no canonical-age restriction, even
if the globally inserted block has several vertices. -/
theorem ResolvedEventCertificate.aux_targetAge_zero_neutral {W : Set Nat} {r n : Nat}
    {e : ResolvedEvent} (h : ResolvedEventCertificate W r e)
    (target : Fin n → Nat)
    (hZero : ∀ q ∈ e.block, ∀ i, e.edge q (target i) = false) :
    resolvedTargetAge e.edge 4 e.postOld target =
      resolvedTargetAge e.edge 4 e.preOld target := by
  classical
  unfold resolvedTargetAge
  have hRaw : finiteOldColumnRawBound e.edge 4 n e.postOld
      (fun p i => e.edge p (target i)) =
      finiteOldColumnRawBound e.edge 4 n e.preOld
      (fun p i => e.edge p (target i)) := by
    funext T
    have hPool : oldSupportCommonNeighbourPool e.postOld
        (fun p i => e.edge p (target i)) T.1 =
        oldSupportCommonNeighbourPool e.preOld
          (fun p i => e.edge p (target i)) T.1 := by
      ext p
      simp only [oldSupportCommonNeighbourPool, Finset.mem_filter]
      constructor
      · rintro ⟨hp,hAll⟩
        rcases Finset.mem_union.mp hp with hp | hp
        · exact ⟨hp,hAll⟩
        · obtain ⟨i,hi⟩ := T.2.1
          have he := hAll i hi
          rw [hZero p (List.mem_toFinset.mp hp) i] at he
          cases he
      · rintro ⟨hp,hAll⟩
        exact ⟨Finset.mem_union.mpr (Or.inl hp),hAll⟩
    unfold finiteOldColumnRawBound
    rw [hPool]
  rw [hRaw]

/-- Literal descriptor of a strict projected cover: the positive
selected column is the unique minimal changed support, and the
actual block length is forced by the new capacity of that support. -/
theorem ResolvedEventCertificate.cover_descriptor {W : Set Nat} {r n : Nat}
    {e : ResolvedEvent} (h : ResolvedEventCertificate W r e)
    (hKind : e.kind = .cover) (target : Fin n → Nat)
    (hTarget : ∀ i, target i ∈ W)
    (hDistinct : ∀ i j : Fin n, i ≠ j →
      ∃ p ∈ e.preOld, e.edge p (target i) ≠ e.edge p (target j))
    (hStrict : resolvedTargetAge e.edge 4 e.postOld target ≠
      resolvedTargetAge e.edge 4 e.preOld target) :
    let lower := resolvedTargetAge e.edge 4 e.postOld target
    let upper := resolvedTargetAge e.edge 4 e.preOld target
    ∃ U : IntegerGraphSupport n 4,
      AgeCover (IsIntegerGraphAge n 4) lower upper ∧
      lower U < upper U ∧
      (∀ V : IntegerGraphSupport n 4, V.1 ⊆ U.1 → V.1 ≠ U.1 →
        lower V = upper V) ∧
      e.block.length = 3 - lower U ∧
      ∀ q ∈ e.block, ∀ i, e.edge q (target i) = decide (i ∈ U.1) := by
  classical
  have hProjected := h.cover_targetAge_cover_or_eq hKind target hTarget hDistinct
  have hCoverProjected : AgeCover (IsIntegerGraphAge n 4)
      (resolvedTargetAge e.edge 4 e.postOld target)
      (resolvedTargetAge e.edge 4 e.preOld target) :=
    hProjected.resolve_left hStrict
  cases h with
  | marker => simp at hKind
  | code => simp at hKind
  | cover s Q T hPQ hQW hBudget hCover hChanged hMinimal hSize hExact =>
      rename_i d sort
      let t := s.insertBlock Q T hPQ hQW hBudget
      let pi : Fin n → Fin d := fun i => sort (target i)
      have hKeep := s.insertBlock_preserves_live Q T hPQ hQW hBudget
      have hi : Function.Injective pi := by
        intro i j he
        by_contra hNe
        obtain ⟨p,hp,hBad⟩ := hDistinct i j hNe
        apply hBad
        exact (hKeep p (target i) (Or.inl hp) (Or.inr (hTarget i))).trans
          (((hExact (target i) (hTarget i) (target j) (hTarget j)).mp he p hp).trans
            (hKeep p (target j) (Or.inl hp) (Or.inr (hTarget j))).symm)
      have hOld : resolvedTargetAge t.edge 4 s.old target =
          (fun U => s.oldAge (integerGraphSupportImage pi U)) :=
        (resolvedTargetAge_congr_on t.edge s.edge s.old target
          (fun x hx y hy => hKeep x y (Or.inl hx) (Or.inl hy))
          (fun x hx i => hKeep x (target i) (Or.inl hx) (Or.inr (hTarget i)))).trans
          (funext (s.targetAge_pullback target hTarget (by decide)))
      have hPost : s.old ∪ Q.sort.toFinset = t.old := by
        change s.old ∪ Q.sort.toFinset = s.old ∪ Q
        rw [Finset.sort_toFinset]
      have hNew : resolvedTargetAge t.edge 4 (s.old ∪ Q.sort.toFinset) target =
          (fun U => t.oldAge (integerGraphSupportImage pi U)) := by
        rw [hPost]
        exact funext (t.targetAge_pullback target hTarget (by decide))
      have hStrict' : resolvedTargetAge t.edge 4 (s.old ∪ Q.sort.toFinset) target ≠
        resolvedTargetAge t.edge 4 s.old target := hStrict
      rw [hNew,hOld] at hStrict'
      obtain ⟨U,hU,hBits,hDrop,hMin⟩ := integerGraphAge_cover_restriction_descriptor
        pi hi (by decide) t.oldAge s.oldAge hCover T hChanged hMinimal hStrict'
      have hDrop' : resolvedTargetAge t.edge 4 (s.old ∪ Q.sort.toFinset) target U <
          resolvedTargetAge t.edge 4 s.old target U := by
        rw [hNew,hOld]
        exact hDrop
      have hMin' : ∀ V : IntegerGraphSupport n 4, V.1 ⊆ U.1 → V.1 ≠ U.1 →
          resolvedTargetAge t.edge 4 (s.old ∪ Q.sort.toFinset) target V =
          resolvedTargetAge t.edge 4 s.old target V := by
        intro V hVU hNe
        rw [hNew,hOld]
        exact hMin V hVU hNe
      have hLen : Q.sort.length = 3 -
          resolvedTargetAge t.edge 4 (s.old ∪ Q.sort.toFinset) target U := by
        rw [Finset.length_sort,hNew]
        change Q.card = 3 - t.oldAge (integerGraphSupportImage pi U)
        rw [hU]
        change 4 = t.oldAge T + Q.card + 1 at hSize
        omega
      have hCol : ∀ q ∈ Q.sort, ∀ i, t.edge q (target i) = decide (i ∈ U.1) := by
        intro q hq i
        have hqQ : q ∈ Q := by simpa using hq
        rw [(s.insertBlock_live_bits Q T hPQ hQW hBudget q (target i) hqQ
          (hTarget i)).1]
        change decide (pi i ∈ T.1) = decide (i ∈ U.1)
        simp only [hBits i]
      exact ⟨U,hCoverProjected,hDrop',hMin',hLen,hCol⟩

end Kk
