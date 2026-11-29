import Kk.NonedgeChronologicalSplit
import Mathlib.Tactic

/-!
# Retention flags are native event tests

The chronological keep test uses the increasing enumeration of all
selected future originals. We can instead use ANY enumeration of
that same finite set, with repetitions or empty lists allowed, and
test complete age and old-column equality in the native event table.
This removes order-enumeration bookkeeping from the nonedge parser.
-/

namespace Kk

theorem resolvedTargetAge_eq_of_same_range {a b ell : Nat}
    (E : Nat → Nat → Bool) (P Q : Finset Nat)
    (f : Fin a → Nat) (g : Fin b → Nat) (hell : 0 < ell)
    (hRange : Set.range f = Set.range g) :
    (resolvedTargetAge E ell P f = resolvedTargetAge E ell Q f) ↔
    (resolvedTargetAge E ell P g = resolvedTargetAge E ell Q g) := by
  classical
  have hOne {m n : Nat} (u : Fin m → Nat) (v : Fin n → Nat)
      (hSub : Set.range v ⊆ Set.range u)
      (hAge : resolvedTargetAge E ell P u = resolvedTargetAge E ell Q u) :
      resolvedTargetAge E ell P v = resolvedTargetAge E ell Q v := by
    have hRep (i : Fin n) : ∃ j : Fin m, u j = v i :=
      hSub ⟨i,rfl⟩
    let pi : Fin n → Fin m := fun i => Classical.choose (hRep i)
    have hEq : v = fun i => u (pi i) := by
      funext i
      exact (Classical.choose_spec (hRep i)).symm
    rw [hEq,resolvedTargetAge_reindex E P u pi hell,
      resolvedTargetAge_reindex E Q u pi hell,hAge]
  exact ⟨hOne f g (by rw [hRange]),hOne g f (by rw [hRange])⟩

/-- Each native block name has a chronological position inside
the block. Freshness excludes the preceding old pool. -/
theorem resolvedFairEvent_block_position
    (s0 : ResolvedBareStage 4 (resolvedEvenTail 0)) (hEmpty : s0.old = ∅)
    (k x : Nat) (hx : x ∈ (resolvedFairEvent s0 k).block) :
    ∃ p, resolvedFairEventBoundary s0 k ≤ p ∧
      p < resolvedFairEventBoundary s0 (k+1) ∧ resolvedFairEventVertex s0 p = x := by
  have hPost : x ∈ (resolvedFairEvent s0 k).postOld :=
    Finset.mem_union.mpr (Or.inr (List.mem_toFinset.mpr hx))
  rw [← resolvedFairEventBoundary_post_image s0 hEmpty k] at hPost
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hPost
  refine ⟨p,?_,Finset.mem_range.mp hp,rfl⟩
  by_contra hn
  have hp' : p < resolvedFairEventBoundary s0 k := by omega
  have hOld := (resolvedFairEventVertex_prefix s0 hEmpty k _).mp ⟨p,hp',rfl⟩
  exact (Finset.disjoint_left.mp (resolvedFairEvent_certificate s0 k).block_fresh)
    hOld (List.mem_toFinset.mpr hx)

theorem resolvedFairEvent_position_in_block
    (s0 : ResolvedBareStage 4 (resolvedEvenTail 0)) (k p : Nat)
    (h0 : resolvedFairEventBoundary s0 k ≤ p)
    (h1 : p < resolvedFairEventBoundary s0 (k+1)) :
    resolvedFairEventVertex s0 p ∈ (resolvedFairEvent s0 k).block := by
  have hi : resolvedFairVertexEventIndex s0 p = k :=
    (oneGapBatchIndex_eq_iff _ (resolvedFairEventBlock_positive s0) p k).mpr ⟨h0,h1⟩
  have hm := resolvedFairEventVertex_mem_block s0 p
  rwa [hi] at hm

/-- The exact whole-event neutrality test, in the native pool and
on any exhaustive selected future list. No injective enumeration
or distinct-class assumption is required for the neutrality test. -/
theorem resolvedDiaryAuxNeutral_native_iff
    (s0 : ResolvedBareStage 4 (resolvedEvenTail 0)) (hEmpty : s0.old = ∅)
    (S : Finset Nat) (k : Nat) {d : Nat} (f : Fin d → Nat)
    (hf : ∀ x, x ∈ resolvedDiaryFuture s0 S k ↔ ∃ i, f i = x) :
    let e := resolvedFairEvent s0 k
    resolvedDiaryAuxNeutral s0 S k ↔
      (resolvedTargetAge e.edge 4 e.postOld (fun i => 2*f i) =
        resolvedTargetAge e.edge 4 e.preOld (fun i => 2*f i)) ∧
      ∀ i j : Fin d,
        (∀ q ∈ e.preOld, e.edge q (2*f i) = e.edge q (2*f j)) →
        ∀ q ∈ e.block, e.edge q (2*f i) = e.edge q (2*f j) := by
  classical
  dsimp only
  let e := resolvedFairEvent s0 k
  let R := resolvedDiaryFuture s0 S k
  let a := R.orderEmbOfFin rfl
  have ht (i : Fin d) : k < resolvedFairCodingEvent s0 (f i) :=
    (Finset.mem_filter.mp ((hf (f i)).mpr ⟨i,rfl⟩)).2
  have hRange : Set.range (fun i => resolvedFairEventCodePosition s0 (f i)) =
      Set.range (resolvedDiaryTarget s0 S k) := by
    ext x
    constructor
    · rintro ⟨i,rfl⟩
      have hm : f i ∈ Set.range a := by
        change f i ∈ Set.range (R.orderEmbOfFin rfl)
        rw [R.range_orderEmbOfFin rfl]
        exact (hf (f i)).mpr ⟨i,rfl⟩
      obtain ⟨j,hj⟩ := hm
      refine ⟨j,?_⟩
      exact congrArg (resolvedFairEventCodePosition s0) hj
    · rintro ⟨j,rfl⟩
      have hm : a j ∈ R := by
        have hh : a j ∈ Set.range (R.orderEmbOfFin rfl) := ⟨j,rfl⟩
        rwa [R.range_orderEmbOfFin rfl] at hh
      obtain ⟨i,hi⟩ := (hf (a j)).mp hm
      exact ⟨i,congrArg (resolvedFairEventCodePosition s0) hi⟩
  have hBound : resolvedFairEventBoundary s0 k ≤ resolvedFairEventBoundary s0 (k+1) :=
    (oneGapBatchBoundary_strictMono _ (resolvedFairEventBlock_positive s0)).monotone
      (Nat.le_succ k)
  have hBefore := resolvedFairEvent_targetAge_transport s0 hEmpty k f ht
    (Finset.range (resolvedFairEventBoundary s0 k))
    (by intro q hq; exact Finset.mem_range.mpr ((Finset.mem_range.mp hq).trans_le hBound))
  have hAfter := resolvedFairEvent_targetAge_transport s0 hEmpty k f ht
    (Finset.range (resolvedFairEventBoundary s0 (k+1))) (Finset.Subset.refl _)
  rw [resolvedFairEventBoundary_pre_image s0 hEmpty k] at hBefore
  rw [resolvedFairEventBoundary_post_image s0 hEmpty k] at hAfter
  have hAges := resolvedTargetAge_eq_of_same_range (resolvedFairEventEdge s0)
    (Finset.range (resolvedFairEventBoundary s0 (k+1)))
    (Finset.range (resolvedFairEventBoundary s0 k))
    (fun i => resolvedFairEventCodePosition s0 (f i))
    (resolvedDiaryTarget s0 S k) (by decide : 0 < (4 : Nat)) hRange
  rw [hAfter,hBefore] at hAges
  constructor
  · intro h
    refine ⟨hAges.mpr h.1,?_⟩
    intro i j hOld q hq
    obtain ⟨p,hp0,hp1,rfl⟩ := resolvedFairEvent_block_position s0 hEmpty k q hq
    have hOld' := (resolvedFairEvent_oldColumns_iff s0 hEmpty k
      (f i) (f j) (ht i).le (ht j).le).mpr hOld
    have hBit := h.2 (f i) ((hf (f i)).mpr ⟨i,rfl⟩)
      (f j) ((hf (f j)).mpr ⟨j,rfl⟩) hOld' p hp0 hp1
    have hPost : resolvedFairEventVertex s0 p ∈ e.postOld :=
      Finset.mem_union.mpr (Or.inr (List.mem_toFinset.mpr hq))
    exact (resolvedFairEvent_column_at s0 k p (f i) hPost (ht i).le).symm.trans
      (hBit.trans (resolvedFairEvent_column_at s0 k p (f j) hPost (ht j).le))
  · rintro ⟨hAge,hSplit⟩
    refine ⟨hAges.mp hAge,?_⟩
    intro v hv w hw hOld p hp0 hp1
    obtain ⟨i,rfl⟩ := (hf v).mp hv
    obtain ⟨j,rfl⟩ := (hf w).mp hw
    have hNative := (resolvedFairEvent_oldColumns_iff s0 hEmpty k
      (f i) (f j) (ht i).le (ht j).le).mp hOld
    have hMem := resolvedFairEvent_position_in_block s0 k p hp0 hp1
    have hPost : resolvedFairEventVertex s0 p ∈ e.postOld :=
      Finset.mem_union.mpr (Or.inr (List.mem_toFinset.mpr hMem))
    exact (resolvedFairEvent_column_at s0 k p (f i) hPost (ht i).le).trans
      ((hSplit i j hNative _ hMem).trans
        (resolvedFairEvent_column_at s0 k p (f j) hPost (ht j).le).symm)

end Kk
