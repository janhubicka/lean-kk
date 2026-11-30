import Kk.IndependentSmallCheckpoint
import Mathlib.Tactic

/-!
# Root, cover and split adapters for the independent-history induction

All local transitions now have a common past-aware checkpoint type.
The next layer must identify the trace of the eventual terminal codes.
-/

namespace Kk
open HensonOneType

/-- A common root, with no past codes, in the fixed left-dense source
and the arbitrary induced target. The rank-large hypothesis is proved,
not an assumed starting compatibility condition. -/
theorem independentCheckpoint_root
    (Esrc Etgt : Nat → Nat → Bool) (e : Nat → Nat)
    (hAvoid : ∀ bad, bad ∈ hensonForbiddenFamily 4 (by decide) →
      bad.Avoids (normalizedGraphModel Esrc))
    (hDense : OnePointLeftDense Esrc 4) :
    ∃ C : IndependentCheckpoint Esrc Etgt e 1 ∅,
      C.ms = 0 ∧ C.mt = 0 ∧
      lowerPhysical_readAge C.src C.ms = fun _ => 3 := by
  let u := root 4 Esrc (by decide)
  let v := root 4 Etgt (by decide)
  let U : Fin 1 → HensonOneType 4 Esrc := fun _ => u
  let V : Fin 1 → HensonOneType 4 Etgt := fun _ => v
  have hU (i : Fin 1) : (U i).level = 0 := rfl
  have hV (i : Fin 1) : (V i).level = 0 := rfl
  have hu : rank u = 2 := root_rank 4 Esrc (by decide)
  have hv : rank v = 2 := root_rank 4 Etgt (by decide)
  have hSupport : ∀ T : IntegerGraphSupport 1 4,
      T = trackFSingletonSupport 1 4 0 (by decide) := by decide
  have hUA : lowerPhysical_readAge U 0 = fun _ => 3 := by
    funext T
    rw [hSupport T]
    change trackFPhysicalFrontCanonicalAge 1 4 0 Esrc U
      (trackFSingletonSupport 1 4 0 (by decide)) = 3
    rw [lowerPhysical_singleton_rank 1 0 Esrc U hU 0]
    change rank u+1 = 3
    omega
  have hVA : lowerPhysical_readAge V 0 = fun _ => 3 := by
    funext T
    rw [hSupport T]
    change trackFPhysicalFrontCanonicalAge 1 4 0 Etgt V
      (trackFSingletonSupport 1 4 0 (by decide)) = 3
    rw [lowerPhysical_singleton_rank 1 0 Etgt V hV 0]
    change rank v+1 = 3
    omega
  let C : IndependentCheckpoint Esrc Etgt e 1 ∅ :=
    { ms := 0, mt := 0, src := U, tgt := V
      srcLevel := hU
      tgtLevel := hV
      srcInj := fun _ _ _ => Subsingleton.elim _ _
      tgtInj := fun _ _ _ => Subsingleton.elim _ _
      ranks := fun _ => hv.trans hu.symm
      large := fun _ => sourceCodingFibre_root_rank_large 4 (by decide)
        Esrc Etgt hAvoid hDense e u
      sameAge := hUA.trans hVA.symm
      sorted := by intro i j hij; have he : i = j := Subsingleton.elim _ _; subst j; exact False.elim ((lt_irrefl _) hij)
      pastIndependent := by intro p hp; simp at hp
      pastZeros := by intro p hp; simp at hp }
  exact ⟨C,rfl,rfl,hUA⟩

/-- A genuine cover has a complete compatible realization with
exactly one visible target-age change. Every earlier independent
code remains below and nonadjacent to all live branches. -/
theorem independentCheckpoint_cover
    {d : Nat} {Esrc Etgt : Nat → Nat → Bool} {e : Nat → Nat}
    {past : Finset Nat}
    (C : IndependentCheckpoint Esrc Etgt e d past) (hd : 0 < d)
    (hSrcAvoid : ∀ bad, bad ∈ hensonForbiddenFamily 4 (by decide) →
      bad.Avoids (normalizedGraphModel Esrc))
    (hDense : OnePointLeftDense Esrc 4)
    (hAvoid : ∀ bad, bad ∈ hensonForbiddenFamily 4 (by decide) →
      bad.Avoids (normalizedGraphModel Etgt))
    (he : Function.Injective e)
    (hInduced : ∀ a b, a ≠ b → Esrc a b = Etgt (e a) (e b))
    (lower : IntegerGraphSupport d 4 → Nat)
    (hCover : AgeCover (IsIntegerGraphAge d 4) lower
      (lowerPhysical_readAge C.src C.ms)) :
    ∃ D : IndependentCheckpoint Esrc Etgt e d past, ∃ c : Nat,
      (∀ i, C.src i ≤ D.src i ∧ C.tgt i ≤ D.tgt i) ∧
      lowerPhysical_readAge D.src D.ms = lower ∧
      C.mt ≤ c ∧ c < D.mt ∧
      lowerPhysical_readAge D.tgt c = lowerPhysical_readAge C.tgt C.mt ∧
      lowerPhysical_readAge D.tgt (c+1) = lower ∧
      ∀ k, C.mt ≤ k → k < D.mt →
        (lowerPhysical_readAge D.tgt (k+1) ≠ lowerPhysical_readAge D.tgt k ↔ k = c) := by
  classical
  have hChanged : ∃ T, lower T < lowerPhysical_readAge C.src C.ms T := by
    by_contra hn
    apply hCover.strict
    funext T
    exact le_antisymm (hCover.le T) (Nat.le_of_not_gt (fun h => hn ⟨T,h⟩))
  obtain ⟨T,hT⟩ := hChanged
  obtain ⟨H,M,U,V,hCut,hU,hV,hUI,hVI,hUS,hVS⟩ :=
    lowerPhysical_compatible_cover d C.ms C.mt hd Esrc Etgt
      hSrcAvoid hDense hAvoid e he hInduced C.src C.tgt
      C.srcLevel C.srcInj C.ranks C.large T lower
      (lowerPhysical_readAge C.src C.ms) hCover rfl hT
  let D : IndependentCheckpoint Esrc Etgt e d past :=
    { ms := M, mt := H, src := U, tgt := V
      srcLevel := fun i => (hU i).1
      tgtLevel := fun i => (hV i).1
      srcInj := hUI
      tgtInj := hVI
      ranks := fun i => (hV i).2.2.1
      large := fun i => (hV i).2.2.2
      sameAge := hUS.trans hVS.symm
      sorted := targetLexSorted_of_extensions d 4 Etgt C.tgt V C.sorted
        (fun i => (hV i).2.1)
      pastIndependent := C.pastIndependent
      pastZeros := independentPastZeros_refine C.src C.tgt U V id C.pastZeros
        (fun i => (hU i).2) (fun i => (hV i).2.1) }
  have hL : lowerPhysical_readAge V C.mt = lowerPhysical_readAge C.src C.ms :=
    (lowerPhysical_readAge_extension C.tgt V (fun i => (hV i).2.1)
      C.mt (fun i => by rw [C.tgtLevel])).trans C.sameAge.symm
  obtain ⟨c,hcL,hcH,hBefore,hAfter,hUnique⟩ :=
    ageCover_antitone_one_strict_change lower (lowerPhysical_readAge C.src C.ms)
      hCover hCover.strict (lowerPhysical_readAge V) C.mt H hCut
      (fun k _ _ => lowerPhysical_readAge_is_age V k)
      (fun a b _ hab _ => lowerPhysical_readAge_antitone V a b hab)
      hL hVS
  exact ⟨D,c,fun i => ⟨(hU i).2,(hV i).2.1⟩,hUS,hcL,hcH,
    hBefore.trans C.sameAge,hAfter,hUnique⟩

namespace IndependentSmall

def negativeDaughter (d : Nat) (j : Fin d) : Fin (d+1) :=
  ⟨j.val,by have h := j.isLt; omega⟩

/-- The order-preserving section selects the negative daughter
and omits the positive daughter. These are exhaustive finite
label checks, independent of ages or graph data. -/
theorem orderedSplit_label_data (d : Nat) (hd : d+1 ≤ 3) :
    ∀ j : Fin d,
      negativeDaughter d j ≠ positiveDaughter d j ∧
      collapseSort d j (negativeDaughter d j) = collapseSort d j (positiveDaughter d j) ∧
      collapseSort d j (positiveDaughter d j) = j ∧
      (∀ i : Fin d, collapseSort d j (Fin.succAboveEmb (positiveDaughter d j) i) = i) ∧
      (∀ i : Fin d, Fin.succAboveEmb (positiveDaughter d j) i ≠ positiveDaughter d j) ∧
      (∀ i k : Fin (d+1), i ≠ positiveDaughter d j → k ≠ positiveDaughter d j →
        collapseSort d j i = collapseSort d j k → i = k) ∧
      (∀ i k : Fin (d+1), i < k →
        collapseSort d j i < collapseSort d j k ∨
          (i = negativeDaughter d j ∧ k = positiveDaughter d j)) := by
  have hd' : d ≤ 2 := by omega
  interval_cases d <;> decide

theorem readAge_splitProfile_clipped (d : Nat) (hd : d+1 ≤ 3)
    (p : Profile) (j : Fin d) :
    readAge (d+1) (splitProfile d p j.val) =
      integerAgeLowerAt (d+1) 4
        (fun T => readAge d p (integerGraphSupportImage (collapseSort d j) T))
        (trackFSingletonSupport (d+1) 4 (positiveDaughter d j) (by decide)) 2 := by
  classical
  rw [readAge_splitProfile d hd p j]
  funext T
  let J := trackFSingletonSupport (d+1) 4 (positiveDaughter d j) (by decide)
  have hImage : integerGraphSupportImage (collapseSort d j) J =
      trackFSingletonSupport d 4 j (by decide) := by
    apply Subtype.ext
    change ({positiveDaughter d j} : Finset (Fin (d+1))).image (collapseSort d j) = {j}
    rw [Finset.image_singleton,(orderedSplit_label_data d hd j).2.2.1]
  by_cases h : T = J
  · subst T
    simp [J,integerAgeLowerAt,show integerGraphSupportImage (collapseSort d j)
      (trackFSingletonSupport (d+1) 4 (positiveDaughter d j) (by decide)) =
      trackFSingletonSupport d 4 j (by decide) from hImage]
  · simp [integerAgeLowerAt,show T ≠ trackFSingletonSupport (d+1) 4
      (positiveDaughter d j) (by decide) from h]

end IndependentSmall

/-- Instantiate the ordered compatible split at either actual split
position of a small front. The full past-aware checkpoint survives,
and the actual split coordinate and neutral intervals are returned. -/
theorem independentCheckpoint_split
    {d : Nat} {Esrc Etgt : Nat → Nat → Bool} {e : Nat → Nat}
    {past : Finset Nat}
    (C : IndependentCheckpoint Esrc Etgt e d past) (hd : d+1 ≤ 3)
    (hSrcAvoid : ∀ bad, bad ∈ hensonForbiddenFamily 4 (by decide) →
      bad.Avoids (normalizedGraphModel Esrc))
    (hDense : OnePointLeftDense Esrc 4)
    (hAvoid : ∀ bad, bad ∈ hensonForbiddenFamily 4 (by decide) →
      bad.Avoids (normalizedGraphModel Etgt))
    (he : Function.Injective e)
    (hInduced : ∀ a b, a ≠ b → Esrc a b = Etgt (e a) (e b))
    (p : IndependentSmall.Profile)
    (hProfile : lowerPhysical_readAge C.src C.ms = IndependentSmall.readAge d p)
    (j : Fin d) :
    ∃ D : IndependentCheckpoint Esrc Etgt e (d+1) past, ∃ s : Nat,
      (∀ i, C.src (IndependentSmall.collapseSort d j i) ≤ D.src i ∧
        C.tgt (IndependentSmall.collapseSort d j i) ≤ D.tgt i) ∧
      lowerPhysical_readAge D.src D.ms =
        IndependentSmall.readAge (d+1) (IndependentSmall.splitProfile d p j.val) ∧
      C.mt ≤ s ∧ s < D.mt ∧
      (∀ x, x < s →
        (x ∈ (D.tgt (IndependentSmall.negativeDaughter d j)).neighbours ↔
         x ∈ (D.tgt (IndependentSmall.positiveDaughter d j)).neighbours)) ∧
      s ∉ (D.tgt (IndependentSmall.negativeDaughter d j)).neighbours ∧
      s ∈ (D.tgt (IndependentSmall.positiveDaughter d j)).neighbours ∧
      (∀ k, C.mt ≤ k → k ≤ s →
        lowerPhysical_readAge
          (fun i => D.tgt (Fin.succAboveEmb (IndependentSmall.positiveDaughter d j) i))
          k = lowerPhysical_readAge C.tgt C.mt) ∧
      ∀ k, s+1 ≤ k → k ≤ D.mt →
        lowerPhysical_readAge D.tgt k = lowerPhysical_readAge D.src D.ms := by
  let a := IndependentSmall.negativeDaughter d j
  let b := IndependentSmall.positiveDaughter d j
  let pi := IndependentSmall.collapseSort d j
  let sigma : Fin d → Fin (d+1) := Fin.succAboveEmb b
  obtain ⟨hab,hParent,hParentJ,hSection,hAvoidB,hPi,hOrder⟩ :=
    IndependentSmall.orderedSplit_label_data d hd j
  obtain ⟨H,M,s,U,V,hCut,hU,hV,hUI,hVI,hSorted,hSource,hTarget,
    hms,hsH,hAgree,hNeg,hPos,hBefore,hAfter⟩ :=
    lowerPhysical_compatible_chronological_front_split d (d+1) C.ms C.mt C.mt
      Esrc Etgt hSrcAvoid hDense hAvoid e he hInduced C.src C.tgt
      C.srcLevel C.tgtLevel C.srcInj C.ranks C.large C.sameAge
      pi sigma a b hab hParent hSection hAvoidB hPi C.sorted hOrder
  let D : IndependentCheckpoint Esrc Etgt e (d+1) past :=
    { ms := M, mt := H, src := U, tgt := V
      srcLevel := fun i => (hU i).1
      tgtLevel := fun i => (hV i).1
      srcInj := hUI
      tgtInj := hVI
      ranks := fun i => (hV i).2.2.1
      large := fun i => (hV i).2.2.2
      sameAge := hTarget.symm
      sorted := hSorted
      pastIndependent := C.pastIndependent
      pastZeros := independentPastZeros_refine C.src C.tgt U V pi C.pastZeros
        (fun i => (hU i).2) (fun i => (hV i).2.1) }
  refine ⟨D,s,fun i => ⟨(hU i).2,(hV i).2.1⟩,?_,hms,hsH,
    hAgree,hNeg,hPos,hBefore,hAfter⟩
  change lowerPhysical_readAge U M = _
  rw [hSource,hProfile,IndependentSmall.readAge_splitProfile_clipped d hd p j]

end Kk
