import Kk.IntegerAgeCoverUnitDrop
import Kk.FiniteOldColumnAgePositive
import Mathlib.Tactic

/-!
# Efficient exact enumeration of integer-age covers

A genuine strict lower age is below some canonical single-support
predecessor clip. Thus the maximal *distinct* clips are precisely
the full-poset Hasse predecessors. No enumeration of intermediate
profiles, or assumption that every clip is a cover, is necessary.
-/

namespace Kk

noncomputable def independentSmallClip (d : Nat)
    (F : IntegerGraphSupport d 4 → Nat) (S : IntegerGraphSupport d 4) :
    IntegerGraphSupport d 4 → Nat :=
  integerGraphAgeCanonical d 4 (integerAgeLowerAt d 4 F S (F S - 1))

def IndependentSmallIsClip (d : Nat) (F Q : IntegerGraphSupport d 4 → Nat) : Prop :=
  ∃ S, 1 < F S ∧ Q = independentSmallClip d F S

theorem independentSmallClip_strict (d : Nat)
    (F : IntegerGraphSupport d 4 → Nat) (hF : IsIntegerGraphAge d 4 F)
    (S : IntegerGraphSupport d 4) (hS : 1 < F S) :
    IsIntegerGraphAge d 4 (independentSmallClip d F S) ∧
      AgeLe (independentSmallClip d F S) F ∧
      independentSmallClip d F S ≠ F := by
  classical
  let B := integerAgeLowerAt d 4 F S (F S - 1)
  have hOne : AgeLe (fun _ => 1) B := by
    intro U
    by_cases hUS : U = S
    · subst U
      have hPred : 1 ≤ F S - 1 := by omega
      simpa [B,integerAgeLowerAt] using le_min (hF.1 S).1 hPred
    · simpa [B,integerAgeLowerAt,hUS] using (hF.1 U).1
  refine ⟨integerGraphAgeCanonical_is_age d 4 B (fun _ => 1)
      (integerGraphAge_const_one_is_age d 4 (by decide)) hOne,?_,?_⟩
  · intro U
    exact (integerGraphAgeCanonical_le_raw d 4 B U).trans
      (integerAgeLowerAt_le d 4 F S (F S-1) U)
  · intro he
    have hAt := integerGraphAgeCanonical_clip_pred_at d 4 F hF S
    change independentSmallClip d F S S = F S - 1 at hAt
    rw [he] at hAt
    omega

/-- Every strict lower positive canonical age lies below a canonical
one-unit clip. Positivity guarantees the chosen clip is legal. -/
theorem independentSmall_lower_below_clip (d : Nat)
    (F G : IntegerGraphSupport d 4 → Nat)
    (hG : IsIntegerGraphAge d 4 G) (hGF : AgeLe G F) (hne : G ≠ F) :
    ∃ Q, IndependentSmallIsClip d F Q ∧ AgeLe G Q := by
  classical
  have hChanged : ∃ S, G S < F S := by
    by_contra hn
    apply hne
    funext S
    exact le_antisymm (hGF S) (Nat.le_of_not_gt (fun h => hn ⟨S,h⟩))
  obtain ⟨S,hS⟩ := hChanged
  have hPred : G S ≤ F S - 1 := by omega
  have hOne : 1 < F S := lt_of_le_of_lt (hG.1 S).1 hS
  refine ⟨independentSmallClip d F S,⟨S,hOne,rfl⟩,?_⟩
  apply integerGraphAgeCanonical_greatest d 4 _ G hG
  intro U
  by_cases hUS : U = S
  · subst U
    simpa [integerAgeLowerAt] using le_min (hGF S) hPred
  · simpa [integerAgeLowerAt,hUS] using hGF U

/-- Exact finite cover search: filter the at-most-one-per-support
candidate list by maximality, with equal profiles deduplicated. -/
theorem independentSmall_cover_iff_maximal_clip (d : Nat)
    (F Q : IntegerGraphSupport d 4 → Nat) (hF : IsIntegerGraphAge d 4 F) :
    AgeCover (IsIntegerGraphAge d 4) Q F ↔
      IndependentSmallIsClip d F Q ∧
      ∀ R, IndependentSmallIsClip d F R → AgeLe Q R → R = Q := by
  constructor
  · intro h
    obtain ⟨R,hR,hQR⟩ := independentSmall_lower_below_clip d F Q
      h.lower_age h.le h.strict
    obtain ⟨S,hS,hEq⟩ := hR
    subst R
    obtain ⟨hRA,hRF,hRne⟩ := independentSmallClip_strict d F hF S hS
    have hRQ : independentSmallClip d F S = Q :=
      (h.no_intermediate _ hRA hQR hRF).resolve_right hRne
    refine ⟨⟨S,hS,hRQ.symm⟩,?_⟩
    intro R hR hQR
    obtain ⟨T,hT,hEq⟩ := hR
    subst R
    obtain ⟨hRA,hRF,hRne⟩ := independentSmallClip_strict d F hF T hT
    exact (h.no_intermediate _ hRA hQR hRF).resolve_right hRne
  · rintro ⟨hQ,hMax⟩
    obtain ⟨S,hS,hEq⟩ := hQ
    subst Q
    obtain ⟨hQA,hQF,hQne⟩ := independentSmallClip_strict d F hF S hS
    refine ⟨hQA,hF,hQF,hQne,?_⟩
    intro H hHA hQH hHF
    by_cases he : H = F
    · exact Or.inr he
    · left
      obtain ⟨R,hR,hHR⟩ := independentSmall_lower_below_clip d F H hHA hHF he
      have hQR : AgeLe (independentSmallClip d F S) R :=
        fun T => (hQH T).trans (hHR T)
      have hRQ := hMax R hR hQR
      rw [hRQ] at hHR
      funext T
      exact le_antisymm (hHR T) (hQH T)

end Kk
