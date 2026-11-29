import Kk.NonedgeLocalTransitions
import Mathlib.Tactic

/-!
# The unary phases of the nonedge parser

One occupied selected class has just one nonempty support. The
actual projected auxiliary event is therefore either invisible or
a unit drop, with the correct literal block size and positive mask.
This applies before the first split (one class representative)
and after the first coding event (the remaining terminal).
-/

namespace Kk
open NonedgeHistory NonedgeProfileBridge

def unaryDiarySupport : IntegerGraphSupport 1 4 := ⟨{0}, by decide⟩

theorem unaryDiarySupport_unique (T : IntegerGraphSupport 1 4) :
    T = unaryDiarySupport := by
  classical
  apply Subtype.ext
  ext i
  have hi : i = (0 : Fin 1) := Subsingleton.elim _ _
  subst i
  have hm : (0 : Fin 1) ∈ T.1 := by
    obtain ⟨j,hj⟩ := T.2.1
    have he : j = (0 : Fin 1) := Subsingleton.elim _ _
    exact he ▸ hj
  simp [unaryDiarySupport,hm]

theorem unaryDiaryAge_eq_iff (F G : IntegerGraphSupport 1 4 → Nat) :
    F = G ↔ F unaryDiarySupport = G unaryDiarySupport := by
  constructor
  · intro h
    exact congrFun h _
  · intro h
    funext T
    rw [unaryDiarySupport_unique T]
    exact h

theorem unaryDiaryMarker_clip (F : IntegerGraphSupport 1 4 → Nat)
    (hF : IsIntegerGraphAge 1 4 F) :
    integerGraphAgeCanonical 1 4
      (rawCliqueBlockBound 4 1 F unaryDiarySupport) unaryDiarySupport =
      min (F unaryDiarySupport) 2 := by
  classical
  by_cases hSmall : F unaryDiarySupport ≤ 2
  · have hRaw : rawCliqueBlockBound 4 1 F unaryDiarySupport = F := by
      funext T
      rw [unaryDiarySupport_unique T]
      simp [rawCliqueBlockBound,Nat.min_eq_left hSmall]
    rw [hRaw,integerGraphAgeCanonical_fixed_of_age 1 4 F hF,
      Nat.min_eq_left hSmall]
  · have hAt : F unaryDiarySupport = 3 := by
      have hBound := (hF.1 unaryDiarySupport).2
      omega
    have hRaw : rawCliqueBlockBound 4 1 F unaryDiarySupport =
        integerAgeLowerAt 1 4 F unaryDiarySupport
          (F unaryDiarySupport-1) := by
      funext T
      rw [unaryDiarySupport_unique T]
      simp [rawCliqueBlockBound,integerAgeLowerAt,hAt]
    rw [hRaw,integerGraphAgeCanonical_clip_pred_at 1 4 F hF,
      hAt]
    decide

/-- A visible auxiliary event on one occupied selected class is
exactly a unit reduction, with its entire block positive on that
class and its actual length forced by the new capacity. -/
theorem ResolvedEventCertificate.unary_aux_descriptor {W : Set Nat} {r : Nat}
    {e : ResolvedEvent} (h : ResolvedEventCertificate W r e)
    (hAux : e.kind ≠ .code) (v : Nat) (hv : v ∈ W)
    (hStrict : resolvedTargetAge e.edge 4 e.postOld (fun _ : Fin 1 => v) ≠
      resolvedTargetAge e.edge 4 e.preOld (fun _ : Fin 1 => v)) :
    let F := resolvedTargetAge e.edge 4 e.preOld (fun _ : Fin 1 => v)
    let G := resolvedTargetAge e.edge 4 e.postOld (fun _ : Fin 1 => v)
    ∃ a b : Rank, F unaryDiarySupport = capacity a ∧
      G unaryDiarySupport = capacity b ∧ capacity b + 1 = capacity a ∧
      e.block.length = 3 - capacity b ∧
      ∀ q ∈ e.block, e.edge q v = true := by
  classical
  dsimp only
  let target : Fin 1 → Nat := fun _ => v
  let F := resolvedTargetAge e.edge 4 e.preOld target
  let G := resolvedTargetAge e.edge 4 e.postOld target
  have hF := h.preTargetAge_is_age target (fun _ => hv)
  have hG := h.auxPostTargetAge_is_age hAux target (fun _ => hv)
  let a := rankOfCapacity (F unaryDiarySupport) (hF.1 _)
  let b := rankOfCapacity (G unaryDiarySupport) (hG.1 _)
  have ha : capacity a = F unaryDiarySupport := capacity_rankOfCapacity _ _
  have hb : capacity b = G unaryDiarySupport := capacity_rankOfCapacity _ _
  have hNe : G unaryDiarySupport ≠ F unaryDiarySupport :=
    fun he => hStrict ((unaryDiaryAge_eq_iff G F).mpr he)
  have hGeom : G unaryDiarySupport + 1 = F unaryDiarySupport ∧
      e.block.length = 3 - G unaryDiarySupport ∧
      ∀ q ∈ e.block, e.edge q v = true := by
    by_cases hKind : e.kind = .cover
    · obtain ⟨U,hCover,hDrop,_hMinimal,hLen,hBits⟩ :=
        h.cover_descriptor hKind target (fun _ => hv)
          (by intro i j hne; exact False.elim (hne (Subsingleton.elim _ _))) hStrict
      have hUnit := integerGraphAge_cover_changed_support_unit_drop 1 4 G F hCover U hDrop
      rw [unaryDiarySupport_unique U] at hUnit hLen hBits
      refine ⟨hUnit.symm,hLen,?_⟩
      intro q hq
      simpa [unaryDiarySupport,target] using hBits q hq (0 : Fin 1)
    · have hMarker : e.kind = .marker := by
        cases hk : e.kind <;> simp_all
      obtain ⟨q,hq⟩ := h.marker_block_singleton hMarker
      have hPos : e.edge q v = true := by
        cases he : e.edge q v
        · exfalso
          apply hStrict
          apply h.aux_targetAge_zero_neutral target
          intro p hp _
          have heq : p = q := by simpa [hq] using hp
          subst p
          exact he
        · rfl
      have hLink : ∀ p ∈ e.block, ∀ i : Fin 1,
          e.edge p (target i) = decide (i ∈ unaryDiarySupport.1) := by
        intro p hp i
        have heq : p = q := by simpa [hq] using hp
        subst p
        have hi : i = (0 : Fin 1) := Subsingleton.elim _ _
        subst i
        simpa [unaryDiarySupport,target] using hPos
      have hClip := h.aux_targetAge_clip hAux target unaryDiarySupport hLink
      have hLen : e.block.length = 1 := by simp [hq]
      change G = integerGraphAgeCanonical 1 4
        (rawCliqueBlockBound 4 e.block.length F unaryDiarySupport) at hClip
      rw [hLen] at hClip
      have hVal : G unaryDiarySupport = min (F unaryDiarySupport) 2 :=
        (congrFun hClip _).trans (unaryDiaryMarker_clip F hF)
      have hOld : F unaryDiarySupport = 3 := by
        have hBound : F unaryDiarySupport ≤ 3 := (hF.1 unaryDiarySupport).2
        omega
      refine ⟨by omega,by omega,?_⟩
      intro p hp
      have heq : p = q := by simpa [hq] using hp
      subst p
      exact hPos
  exact ⟨a,b,ha.symm,hb.symm,by rw [ha,hb]; exact hGeom.1,
    by rw [hb]; exact hGeom.2.1,hGeom.2.2⟩

/-- A selected final coding event has the unary capacity required by
the legal codeLast transition. -/
theorem ResolvedEventCertificate.unary_code_capacity {W : Set Nat} {r : Nat}
    {e : ResolvedEvent} (h : ResolvedEventCertificate W r e)
    (hKind : e.kind = .code) :
    resolvedTargetAge e.edge 4 e.preOld (fun _ : Fin 1 => r) unaryDiarySupport = 1 := by
  cases h with
  | marker => simp at hKind
  | cover => simp at hKind
  | code s hr hSat hExact hSingleton hConst =>
      rename_i d sort
      let pi : Fin 1 → Fin d := fun _ => sort r
      have hT : (integerGraphSupportImage pi unaryDiarySupport : IntegerGraphSupport d 4).1 =
          {sort r} := by simp [integerGraphSupportImage,unaryDiarySupport,pi]
      exact (s.targetAge_pullback (fun _ : Fin 1 => r) (fun _ => hr)
        (by decide) unaryDiarySupport).trans
        (s.saturatedCode_singleton_capacity r hr hSat hSingleton
          (integerGraphSupportImage pi unaryDiarySupport) hT)

end Kk
