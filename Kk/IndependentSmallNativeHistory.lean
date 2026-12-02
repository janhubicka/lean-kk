import Kk.IndependentSmallNativeChronology
/-!
# Reading a finite history from an actual independent triple

The trace follows each event from the empty old pool to the last selected
coding event. Equal consecutive machine states leave the history unchanged.
-/

namespace Kk.NativeIndependentTuple
open IndependentSmall
variable {s0 : ResolvedBareStage 4 (resolvedEvenTail 0)}

theorem initial_frontState (P : NativeIndependentTuple s0 3) (hEmpty : s0.old = ∅) :
    P.frontState 0 (NativeBranchFront.initial 2) = initial 3 := by
  let v := P.indices 0
  let f := fun _ : Fin 1 => v
  have hRank := nativeUnaryRank_initial s0 hEmpty v
  have hAge := nativePreAge_is_age s0 0 f (fun _ => Nat.zero_le _)
  have hc := capacity_diaryReadRank _ (hAge.1 unaryDiarySupport)
  change NonedgeHistory.capacity (nativeUnaryRank s0 v 0) = _ at hc
  rw [hRank] at hc
  have he : nativePreAge s0 0 f = readAge 1 [3] := by
    funext T
    rw [unaryDiarySupport_unique T]
    exact hc.symm.trans (by decide)
  change (⟨1,(NativeBranchFront.initial 2).active.card-1,encodeAge 1 (nativePreAge s0 0 f)⟩ : State) =
    ⟨1,2,[3]⟩
  rw [he,encodeAge_readAge 1 (by decide) [3] (by decide),NativeBranchFront.initial_active]
  decide

/-- The event at each cut either leaves the state fixed or records precisely the
state reached by a legal move. The final cut has no live branches or splits. -/
inductive FrontTrace (P : NativeIndependentTuple s0 3) :
    (k n : Nat) → {d : Nat} → NativeBranchFront 3 d → List Step → Prop where
  | done {k d} {F : NativeBranchFront 3 d} (atCut : P.FrontAt k F)
      (terminal : Terminal (P.frontState k F)) : FrontTrace P k 0 F []
  | skip {k n d w es} {F : NativeBranchFront 3 d} {G : NativeBranchFront 3 w}
      (atCut : P.FrontAt k F) (event : FrontEvent P k F G none)
      (same : P.frontState (k+1) G = P.frontState k F)
      (tail : FrontTrace P (k+1) n G es) : FrontTrace P k (n+1) F es
  | move {k n d w es kind} {F : NativeBranchFront 3 d} {G : NativeBranchFront 3 w}
      (atCut : P.FrontAt k F) (event : FrontEvent P k F G (some kind))
      (legal : (⟨kind,P.frontState (k+1) G⟩ : Step) ∈ outgoing (P.frontState k F))
      (tail : FrontTrace P (k+1) n G es) :
      FrontTrace P k (n+1) F (⟨kind,P.frontState (k+1) G⟩ :: es)

theorem FrontTrace.accepts {P : NativeIndependentTuple s0 3} {k n d es}
    {F : NativeBranchFront 3 d} (trace : FrontTrace P k n F es) :
    Accepts (P.frontState k F) es := by
  induction trace with
  | done _ ht => exact ht
  | skip _ _ same _ ih => rwa [← same]
  | move _ _ legal _ ih =>
    refine ⟨?_,legal,ih⟩
    intro ht
    simp [outgoing,outgoingList,ht.1] at legal

theorem exists_frontTrace (P : NativeIndependentTuple s0 3) (hEmpty : s0.old = ∅)
    (n k : Nat) {d : Nat} (F : NativeBranchFront 3 d) (hF : P.FrontAt k F)
    (hEnd : ∀ a, resolvedFairCodingEvent s0 (P.indices a) < k+n) :
    ∃ es, FrontTrace P k n F es := by
  induction n generalizing k d with
  | zero =>
    have he : F.active = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro a ha
      exact (Nat.not_lt_of_le ((hF.1 a).mp ha)) (hEnd a)
    have hw := F.width_le_active
    rw [he,Finset.card_empty] at hw
    refine ⟨[],.done hF ?_⟩
    exact ⟨Nat.eq_zero_of_le_zero hw,by simp [frontState,he]⟩
  | succ n ih =>
    obtain ⟨w,G,hG,hs⟩ := P.frontAt_step hEmpty k F hF
    obtain ⟨es,tail⟩ := ih (k+1) G hG (fun a => by have h := hEnd a; omega)
    rcases hs with ⟨ev,same⟩ | ⟨kind,ev,legal⟩
    · exact ⟨es,.skip hF ev same tail⟩
    · exact ⟨_,.move hF ev legal tail⟩

/-- An accepted history witnessed by the actual sequence of occupied fronts of
the triple, ending immediately after the final selected code. -/
theorem exists_native_history (P : NativeIndependentTuple s0 3) (hEmpty : s0.old = ∅) :
    let last := Finset.univ.sup (fun a : Fin 3 => resolvedFairCodingEvent s0 (P.indices a))
    ∃ h : History (initial 3), FrontTrace P 0 (last+1) (NativeBranchFront.initial 2) h.val := by
  classical
  dsimp only
  let t (a : Fin 3) := resolvedFairCodingEvent s0 (P.indices a)
  have he (a : Fin 3) : t a < 0 + (Finset.univ.sup t + 1) := by
    have hh := Finset.le_sup (f := t) (Finset.mem_univ a)
    omega
  obtain ⟨es,trace⟩ := P.exists_frontTrace hEmpty (Finset.univ.sup t + 1) 0 _
    (P.frontAt_initial hEmpty) he
  exact ⟨⟨es,P.initial_frontState hEmpty ▸ trace.accepts⟩,trace⟩

end Kk.NativeIndependentTuple
