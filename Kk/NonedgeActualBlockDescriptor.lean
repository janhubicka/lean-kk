import Kk.NonedgeBlockDecoder
import Kk.NonedgeLocalTransitions
import Mathlib.Tactic

/-!
# Actual strict pair event and its deterministic block descriptor

This theorem identifies the literal clique size and both selected
columns, not only the order relation between age profiles. It is
independent of the chronological assembly or the chosen cap.
-/

namespace Kk
open NonedgeHistory NonedgeProfileBridge

theorem ResolvedEventCertificate.nonedge_pair_aux_descriptor {W : Set Nat} {r : Nat}
    {e : ResolvedEvent} (h : ResolvedEventCertificate W r e)
    (hAux : e.kind ≠ .code) (v w : Nat) (hv : v ∈ W) (hw : w ∈ W)
    (hDistinct : ∃ a ∈ e.preOld, e.edge a v ≠ e.edge a w)
    (p q : Bounds)
    (hUpper : resolvedTargetAge e.edge 4 e.preOld (![v,w] : Fin 2 → Nat) = toAge p)
    (hLower : resolvedTargetAge e.edge 4 e.postOld (![v,w] : Fin 2 → Nat) = toAge q)
    (hStrict : q ≠ p) :
    Covers q p ∧ e.block.length = pairCoverBlockSize q p ∧
      ∀ a ∈ e.block, (e.edge a v,e.edge a w) = (essentialPairSupport q p).positive := by
  classical
  let target : Fin 2 → Nat := ![v,w]
  have hT (i : Fin 2) : target i ∈ W := by
    fin_cases i
    · exact hv
    · exact hw
  have hNe : resolvedTargetAge e.edge 4 e.postOld target ≠
      resolvedTargetAge e.edge 4 e.preOld target := by
    intro he
    exact hStrict (toAge_injective (hLower.symm.trans (he.trans hUpper)))
  by_cases hKind : e.kind = .cover
  · have hDistinct' (i j : Fin 2) (hne : i ≠ j) :
        ∃ a ∈ e.preOld, e.edge a (target i) ≠ e.edge a (target j) := by
      obtain ⟨a,ha,hn⟩ := hDistinct
      fin_cases i <;> fin_cases j
      · exact False.elim (hne rfl)
      · exact ⟨a,ha,hn⟩
      · exact ⟨a,ha,hn.symm⟩
      · exact False.elim (hne rfl)
    obtain ⟨U,hC,hDrop,hMin,hLen,hBits⟩ :=
      h.cover_descriptor hKind target hT hDistinct' hNe
    change AgeCover (IsIntegerGraphAge 2 4)
      (resolvedTargetAge e.edge 4 e.postOld target)
      (resolvedTargetAge e.edge 4 e.preOld target) at hC
    have hp : Covers q p := (covers_iff_ageCover q p).mpr
      (by rw [← hUpper,← hLower]; exact hC)
    obtain ⟨t,ht⟩ := supportOfKind_surjective U
    have hDrop' : toAge q (supportOfKind t) < toAge p (supportOfKind t) := by
      rw [ht,← hUpper,← hLower]
      exact hDrop
    have hMin' : ∀ V : Support, V.1 ⊆ (supportOfKind t).1 →
        V.1 ≠ (supportOfKind t).1 → toAge q V = toAge p V := by
      intro V hVU hn
      rw [ht] at hVU hn
      rw [← hUpper,← hLower]
      exact hMin V hVU hn
    have he := (essentialPairSupport_minimal_unique q p hp).2 t
      (minimalDrop_of_actual_support q p t hDrop' hMin')
    refine ⟨hp,?_,?_⟩
    · change e.block.length = 3 - resolvedTargetAge e.edge 4 e.postOld target U at hLen
      rw [hLower,← ht,supportOfKind_value,he] at hLen
      exact hLen
    · intro a ha
      have hL := hBits a ha (0 : Fin 2)
      have hR := hBits a ha (1 : Fin 2)
      change e.edge a v = decide ((0 : Fin 2) ∈ U.1) at hL
      change e.edge a w = decide ((1 : Fin 2) ∈ U.1) at hR
      rw [hL,hR,← ht,supportOfKind_bits,he]
  · have hMarker : e.kind = .marker := by
      cases hk : e.kind <;> simp_all
    obtain he | ⟨p',right,hProf,hU,hL,hC,hBits⟩ :=
      h.nonedge_marker_after_split hMarker v w hv hw hDistinct
    · exact False.elim (hNe he)
    · have hP : p = p' := toAge_injective (hUpper.symm.trans hU)
      have hQ : q = markerPairClip p' right := toAge_injective (hLower.symm.trans hL)
      subst p
      subst q
      have hGeom := markerPairClip_strict_descriptor p' right hProf hStrict
      obtain ⟨x,hBlock⟩ := h.marker_block_singleton hMarker
      refine ⟨hC,?_,?_⟩
      · simpa only [hBlock,List.length_singleton] using hGeom.2.symm
      · intro a ha
        have hL' := hBits a ha (0 : Fin 2)
        have hR' := hBits a ha (1 : Fin 2)
        change e.edge a v = decide ((0 : Fin 2) ∈
          (if right then rightSupport else leftSupport).1) at hL'
        change e.edge a w = decide ((1 : Fin 2) ∈
          (if right then rightSupport else leftSupport).1) at hR'
        rw [hL',hR',hGeom.1]
        cases right <;> decide

end Kk
