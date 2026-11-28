import Kk.IntegerAgeCoverRestriction
import Kk.TrackFK4FullSingletonTransport
import Kk.TrackFExactTargetPrefixRestriction
import Mathlib.Tactic

/-!
# A chronological cover is exactly one change

These lemmas are for the direct lower bound in an arbitrary
enumeration, not the special resolved graph of the upper proof.
The cover threshold is obtained from actual monotonicity, not
from an assumption that intermediate levels have been skipped.
-/

namespace Kk

theorem ageCover_antitone_threshold {d ell : Nat}
    (lower upper : IntegerGraphSupport d ell → Nat)
    (hc : AgeCover (IsIntegerGraphAge d ell) lower upper)
    (hne : lower ≠ upper)
    (A : Nat → IntegerGraphSupport d ell → Nat) (l r : Nat)
    (hlr : l ≤ r)
    (hAge : ∀ k, l ≤ k → k ≤ r → IsIntegerGraphAge d ell (A k))
    (hAnti : ∀ j k, l ≤ j → j ≤ k → k ≤ r → AgeLe (A k) (A j))
    (hLeft : A l = upper) (hRight : A r = lower) :
    ∃ c : Nat, l < c ∧ c ≤ r ∧
      ∀ k, l ≤ k → k ≤ r →
        A k = if k < c then upper else lower := by
  classical
  let P : Nat → Prop := fun k => l ≤ k ∧ A k = lower
  have hExists : ∃ k, P k := ⟨r,hlr,hRight⟩
  let c := Nat.find hExists
  have hC : P c := Nat.find_spec hExists
  have hcr : c ≤ r := Nat.find_min' hExists (show P r from ⟨hlr,hRight⟩)
  have hlc : l < c := by
    have hle : l ≤ c := hC.1
    apply lt_of_le_of_ne hle
    intro he
    have h := hC.2
    change A c = lower at h
    rw [← he,hLeft] at h
    exact hne h.symm
  refine ⟨c,hlc,hcr,?_⟩
  intro k hL hR
  have hLo : AgeLe lower (A k) := by
    rw [← hRight]
    exact hAnti k r hL hR le_rfl
  have hHi : AgeLe (A k) upper := by
    rw [← hLeft]
    exact hAnti l k le_rfl hL hR
  by_cases hk : k < c
  · rw [if_pos hk]
    rcases hc.no_intermediate (A k) (hAge k hL hR) hLo hHi with he | he
    · exact False.elim (Nat.find_min hExists hk ⟨hL,he⟩)
    · exact he
  · rw [if_neg hk]
    have hLe : AgeLe (A k) lower := by
      rw [← hC.2]
      exact hAnti c k hC.1 (le_of_not_gt hk) hR
    funext T
    exact le_antisymm (hLe T) (hLo T)

theorem ageCover_antitone_one_strict_change {d ell : Nat}
    (lower upper : IntegerGraphSupport d ell → Nat)
    (hc : AgeCover (IsIntegerGraphAge d ell) lower upper)
    (hne : lower ≠ upper)
    (A : Nat → IntegerGraphSupport d ell → Nat) (l r : Nat)
    (hlr : l ≤ r)
    (hAge : ∀ k, l ≤ k → k ≤ r → IsIntegerGraphAge d ell (A k))
    (hAnti : ∀ j k, l ≤ j → j ≤ k → k ≤ r → AgeLe (A k) (A j))
    (hLeft : A l = upper) (hRight : A r = lower) :
    ∃ c : Nat, l ≤ c ∧ c < r ∧ A c = upper ∧ A (c+1) = lower ∧
      ∀ k, l ≤ k → k < r → (A (k+1) ≠ A k ↔ k = c) := by
  obtain ⟨p,hpL,hpR,hP⟩ :=
    ageCover_antitone_threshold lower upper hc hne A l r hlr hAge hAnti hLeft hRight
  let c := p-1
  have hcL : l ≤ c := by omega
  have hcR : c < r := by omega
  have hc1 : c+1 = p := by omega
  have hU : A c = upper := by
    rw [hP c hcL hcR.le,if_pos (by omega)]
  have hD : A (c+1) = lower := by
    rw [hc1,hP p hpL.le hpR,if_neg (lt_irrefl p)]
  refine ⟨c,hcL,hcR,hU,hD,?_⟩
  intro k hkl hkr
  constructor
  · intro hChange
    by_contra hkc
    rcases lt_or_gt_of_ne hkc with hlt | hgt
    · apply hChange
      rw [hP k hkl hkr.le,hP (k+1) (by omega) (by omega),
        if_pos (by omega),if_pos (by omega)]
    · apply hChange
      rw [hP k hkl hkr.le,hP (k+1) (by omega) (by omega),
        if_neg (by omega),if_neg (by omega)]
  · rintro rfl
    rw [hD,hU]
    exact hne

namespace HensonOneType

variable {ell : Nat} {E : Nat → Nat → Bool}

/-- A total chronological rank trace obtained by clipping the requested
level at the endpoint. The earlier valid types are actual restrictions. -/
def prefixRank (w : HensonOneType ell E) (k : Nat) : Nat :=
  rank (restrictPrefix w (min k w.level) (min_le_right _ _))

theorem prefixRank_antitone (w : HensonOneType ell E) :
    Antitone (prefixRank w) := by
  intro j k hjk
  change rank (restrictPrefix w (min k w.level) (min_le_right _ _)) ≤
    rank (restrictPrefix w (min j w.level) (min_le_right _ _))
  exact rank_antitone (le_restrictPrefix_of_le
    (restrictPrefix w (min j w.level) (min_le_right _ _)) w
    (restrictPrefix_le w _ _) (min k w.level)
    (min_le_min_right w.level hjk) (min_le_right _ _))

theorem prefixRank_eq_of_extension (v w : HensonOneType ell E) (h : v ≤ w) :
    prefixRank w v.level = rank v := by
  unfold prefixRank
  have hm : min v.level w.level = v.level := min_eq_left h.1
  let t := restrictPrefix w (min v.level w.level) (min_le_right _ _)
  have ht : t = v := by
    apply le_antisymm
    · refine ⟨?_,?_⟩
      · exact hm.le
      · intro x hx
        have hxt : x < min v.level w.level := hx
        have hxv : x < v.level := by rwa [hm] at hxt
        change (x ∈ w.neighbours.filter (fun y => y < min v.level w.level)) ↔
          x ∈ v.neighbours
        rw [Finset.mem_filter]
        exact ⟨fun hh => (h.2 x hxv).mpr hh.1,
          fun hv => ⟨(h.2 x hxv).mp hv,hxt⟩⟩
    · exact le_restrictPrefix_of_le v w h _ (by rw [hm]) (min_le_right _ _)
  exact congrArg rank ht

/-- A compatible target rank drop by one gives exactly one visible
rank change in the true chronological prefix, even across gaps. -/
theorem prefixRank_unit_drop_threshold (v w : HensonOneType ell E)
    (h : v ≤ w) (hDrop : rank w + 1 = rank v) :
    ∃ c : Nat, v.level ≤ c ∧ c < w.level ∧
      prefixRank w c = rank v ∧ prefixRank w (c+1) = rank w ∧
      ∀ k, v.level ≤ k → k < w.level →
        (prefixRank w (k+1) ≠ prefixRank w k ↔ k = c) := by
  classical
  let A := prefixRank w
  let l := v.level
  let r := w.level
  let P : Nat → Prop := fun k => l ≤ k ∧ A k = rank w
  have hL : A l = rank v := prefixRank_eq_of_extension v w h
  have hR : A r = rank w := prefixRank_eq_of_extension w w (le_refl w)
  have hExists : ∃ k, P k := ⟨r,h.1,hR⟩
  let p := Nat.find hExists
  have hp : P p := Nat.find_spec hExists
  have hpr : p ≤ r := Nat.find_min' hExists (show P r from ⟨h.1,hR⟩)
  have hpl : l < p := by
    have hle : l ≤ p := hp.1
    apply lt_of_le_of_ne hle
    intro he
    have hEq := hp.2
    change A p = rank w at hEq
    rw [← he,hL] at hEq
    omega
  have hBefore (k : Nat) (hkL : l ≤ k) (hkP : k < p) :
      A k = rank v := by
    have hUpper := prefixRank_antitone w hkL
    have hLower := prefixRank_antitone w (hkP.le.trans hpr)
    change A k ≤ A l at hUpper
    change A r ≤ A k at hLower
    rw [hL] at hUpper
    rw [hR] at hLower
    have hn : A k ≠ rank w := fun he => Nat.find_min hExists hkP ⟨hkL,he⟩
    omega
  have hAfter (k : Nat) (hkP : p ≤ k) (hkR : k ≤ r) :
      A k = rank w := by
    have hUpper := prefixRank_antitone w hkP
    have hLower := prefixRank_antitone w hkR
    change A k ≤ A p at hUpper
    change A r ≤ A k at hLower
    rw [hp.2] at hUpper
    rw [hR] at hLower
    omega
  let c := p-1
  have hcL : l ≤ c := by omega
  have hcR : c < r := by omega
  have hc1 : c+1 = p := by omega
  refine ⟨c,hcL,hcR,hBefore c hcL (by omega),hAfter (c+1) (le_of_eq hc1.symm) (by omega),?_⟩
  intro k hkl hkr
  change A (k+1) ≠ A k ↔ k = c
  constructor
  · intro hChange
    by_contra hkc
    rcases lt_or_gt_of_ne hkc with hlt | hgt
    · exact hChange ((hBefore (k+1) (by omega) (by omega)).trans
        (hBefore k hkl (by omega)).symm)
    · exact hChange ((hAfter (k+1) (by omega) (by omega)).trans
        (hAfter k (by omega) hkr.le).symm)
  · rintro rfl
    rw [hBefore c hcL (by omega),hAfter (c+1) (le_of_eq hc1.symm) (by omega)]
    omega

end HensonOneType
end Kk
