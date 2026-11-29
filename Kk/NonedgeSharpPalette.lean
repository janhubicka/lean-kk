import Kk.NonedgeHistorySources
import Kk.ResolvedFairRetainedPalette
import SuccessorTree.V10.GPlusCanonicalRepresentatives
import Mathlib.Tactic

/-!
# Sharp history-indexed palette

Only the chosen source tuples are counted. The common finite height
is supplied by their canonical representing pairs, not by a new
enumeration of all tuples below that height. For an unrealized
history the representative can be arbitrary; it is never used to
cover an actual target.
-/

namespace Kk

open SuccessorTree SuccessorTree.V10

/-- Stabilize a finite indexed family of genuine G+ source tuples
under ALL global monoid maps. The number of colours is bounded by
the index type, not the much larger bounded representation palette. -/
theorem finiteIndexedGPlus_sources_colour_bound
    {db du dd : Nat} {ι κ : Type*} [Fintype ι] [Fintype κ]
    (family : List (NormalizedForbidden db du dd)) (q : Nat)
    (src : ι → Fin q → FiniteGPlusVertex family)
    (χ : (Fin q → FiniteGPlusVertex family) → κ) :
    ∃ (W : SMTree.ShapeSubspace (normalizedKptSMTree family) 0)
      (colours : Finset κ),
      colours.card ≤ Fintype.card ι ∧
      ∀ i : ι, ∀ F : SMTree.MMap (normalizedKptSMTree family),
        χ (fun a => gPlusShapeImage W.1.map
          (gPlusShapeImage F.map (src i a))) ∈ colours := by
  classical
  let H := normalizedKptSMTree family
  let P (i : ι) (a : Fin q) := GPlusRepresentingPair.canonical (src i a)
  let b := (Finset.univ : Finset (ι × Fin q)).sup
    (fun z => LevelTree.lev (P z.1 z.2).upper)
  let Q (i : ι) (a : Fin q) : BoundedGPlusRepresentingPair family b :=
    ⟨P i a, Finset.le_sup (s := (Finset.univ : Finset (ι × Fin q)))
      (f := fun z => LevelTree.lev (P z.1 z.2).upper) (Finset.mem_univ (i,a))⟩
  have hQ (i : ι) (a : Fin q) : (Q i a).val.vertex = src i a :=
    GPlusRepresentingPair.canonical_vertex (src i a)
  have hPalette (i : ι) : src i ∈ boundedGPlusTuplePalette family b q :=
    ⟨Q i,funext (hQ i)⟩
  let e (i : ι) : boundedGPlusPaletteIndices family b q := ⟨src i,hPalette i⟩
  let a0 : SMTree.AM H 0 (b+1) := (SMTree.MMap.id H).toAM H 0 (b+1)
    (SMTree.MMap.id_fixesBelow H 0)
  obtain ⟨W,hW⟩ := normalizedKpt_GPlus_palette_colour_stabilization family b q χ
  let colour (i : ι) := χ (fun a => gPlusShapeImage W.1.map
    (gPlusShapeImage (a0.representative H).map (src i a)))
  let colours := Finset.univ.image colour
  refine ⟨W,colours,?_,?_⟩
  · calc
      colours.card ≤ (Finset.univ : Finset ι).card := Finset.card_image_le
      _ = Fintype.card ι := Finset.card_univ
  intro i F
  have hFix : F.FixesBelow H 0 := by intro x hx; omega
  let a := F.toAM H 0 (b+1) hFix
  have hAgree : ∀ x : AdmissibleKptNode family, LevelTree.lev x ≤ b →
      (a.representative H).map x = F.map x := by
    intro x hx
    exact SMTree.MMap.toAM_representative_agrees H F 0 (b+1) hFix x (by omega)
  have hTuple := gPlusShapeImage_eq_of_agree_bounded_tuple family b q
    (a.representative H).map F.map hAgree (src i) (hPalette i)
  have hColour : χ (fun z => gPlusShapeImage W.1.map
      (gPlusShapeImage F.map (src i z))) = colour i := by
    calc
      _ = χ (fun z => gPlusShapeImage W.1.map
          (gPlusShapeImage (a.representative H).map (src i z))) :=
        congrArg (fun t : Fin q → FiniteGPlusVertex family =>
          χ (fun z => gPlusShapeImage W.1.map (t z))) hTuple.symm
      _ = colour i := hW (e i) a a0
  rw [hColour]
  exact Finset.mem_image.mpr ⟨i,Finset.mem_univ i,rfl⟩

structure NativeNonedgePair (s0 : ResolvedBareStage 4 (resolvedEvenTail 0)) where
  first : Nat
  last : Nat
  increasing : first < last
  nonedge : s0.edge (2*first) (2*last) = false

namespace NativeNonedgePair
open NonedgeHistory

variable {s0 : ResolvedBareStage 4 (resolvedEvenTail 0)}

def indices (P : NativeNonedgePair s0) : Fin 2 → Nat := ![P.first,P.last]

noncomputable def history (P : NativeNonedgePair s0) (hEmpty : s0.old = ∅) : History :=
  nativeNonedgeHistory s0 hEmpty P.first P.last P.increasing P.nonedge

noncomputable def retained (P : NativeNonedgePair s0) : Finset Nat :=
  resolvedFairRetainedPositions s0 (resolvedDiaryKeep s0 {P.first,P.last}) P.last

noncomputable def sourceCode (P : NativeNonedgePair s0) (a : Fin 2) :
    FinitePartialCode 1 0 1 :=
  let R := P.retained.filter (fun p => p ≤ resolvedFairEventCodePosition s0 (P.indices a))
  oneGapRetainedCode (resolvedFairEventEdge s0) (oneGapFinsetSelectionExtend R) R.card

theorem exists_common_source (P : NativeNonedgePair s0) (hEmpty : s0.old = ∅) :
    ∃ F : SMTree.MMap (normalizedKptSMTree (hensonForbiddenFamily 4 (by decide))),
      ∃ t : Fin 2 → FiniteGPlusVertex (hensonForbiddenFamily 4 (by decide)),
      ∀ a, gPlusShapeImage F.map (t a) =
        resolvedFairEventOneGapOriginal s0 hEmpty (P.indices a) ∧
        (t a).val = P.sourceCode a := by
  classical
  let S : Finset Nat := {P.first,P.last}
  have hSup : S.sup id = P.last := by
    apply le_antisymm
    · apply Finset.sup_le
      intro x hx
      change x ∈ ({P.first,P.last} : Finset Nat) at hx
      rcases Finset.mem_insert.mp hx with h | h
      · rw [h]; exact P.increasing.le
      · exact le_of_eq (Finset.mem_singleton.mp h)
    · exact Finset.le_sup (f := id) (show P.last ∈ S by simp [S])
  obtain ⟨F,hF⟩ := resolvedDiarySelection_sources s0 hEmpty S
  have hA (a : Fin 2) : ∃ A : FiniteGPlusVertex (hensonForbiddenFamily 4 (by decide)),
      gPlusShapeImage F.map A =
        resolvedFairEventOneGapOriginal s0 hEmpty (P.indices a) ∧
      A.val = P.sourceCode a := by
    have ha : P.indices a ∈ S := by
      fin_cases a <;> simp [indices,S]
    obtain ⟨A,hImage,hCode⟩ := hF (P.indices a) ha
    refine ⟨A,hImage,?_⟩
    dsimp only at hCode
    rw [hSup] at hCode
    exact hCode
  choose t ht using hA
  exact ⟨F,t,ht⟩

theorem equal_history_sourceCode (P Q : NativeNonedgePair s0)
    (hEmpty : s0.old = ∅) (h : P.history hEmpty = Q.history hEmpty) :
    ∀ a : Fin 2, P.sourceCode a = Q.sourceCode a :=
  nativeNonedge_equalHistory_codes s0 s0 hEmpty hEmpty
    P.first P.last Q.first Q.last P.increasing Q.increasing P.nonedge Q.nonedge h

end NativeNonedgePair

open NonedgeHistory

/-- Every native selected nonedge is a global image of the source
assigned to its history. No lower-bound or all-histories-realized
hypothesis is required for this upper-bound interface. -/
theorem nativeNonedge_history_orbits
    (s0 : ResolvedBareStage 4 (resolvedEvenTail 0)) (hEmpty : s0.old = ∅) :
    ∃ src : History → Fin 2 → FiniteGPlusVertex (hensonForbiddenFamily 4 (by decide)),
      ∀ P : NativeNonedgePair s0,
        ∃ F : SMTree.MMap (normalizedKptSMTree (hensonForbiddenFamily 4 (by decide))),
          ∀ a, gPlusShapeImage F.map (src (P.history hEmpty) a) =
            resolvedFairEventOneGapOriginal s0 hEmpty (P.indices a) := by
  classical
  have hSource := fun P : NativeNonedgePair s0 => P.exists_common_source hEmpty
  choose F t hT using hSource
  let realized (h : History) := ∃ P : NativeNonedgePair s0, P.history hEmpty = h
  let src (h : History) : Fin 2 → FiniteGPlusVertex (hensonForbiddenFamily 4 (by decide)) :=
    if hh : realized h then t (Classical.choose hh)
    else fun _ => resolvedFairEventOneGapOriginal s0 hEmpty 0
  refine ⟨src,?_⟩
  intro P
  have hr : realized (P.history hEmpty) := ⟨P,rfl⟩
  let Q := Classical.choose hr
  have hQ : Q.history hEmpty = P.history hEmpty := Classical.choose_spec hr
  have hSame (a : Fin 2) : t Q a = t P a := by
    apply Subtype.ext
    rw [(hT Q a).2,(hT P a).2]
    exact Q.equal_history_sourceCode P hEmpty hQ a
  refine ⟨F P,?_⟩
  intro a
  have hSrc : src (P.history hEmpty) a = t Q a := by
    unfold src
    rw [dif_pos hr]
  rw [hSrc,hSame a]
  exact (hT P a).1

/-- The actual selected copy, after one genuine successor-tree Ramsey
map, has at most 24 colours on its increasing nonedge tuples. The
ordinary graph interpretation is the next application layer. -/
theorem nativeNonedge_GPlus_colour_bound24
    {κ : Type*} [Fintype κ]
    (s0 : ResolvedBareStage 4 (resolvedEvenTail 0)) (hEmpty : s0.old = ∅)
    (χ : (Fin 2 → FiniteGPlusVertex (hensonForbiddenFamily 4 (by decide))) → κ) :
    ∃ (W : SMTree.ShapeSubspace (normalizedKptSMTree (hensonForbiddenFamily 4 (by decide))) 0)
      (colours : Finset κ), colours.card ≤ 24 ∧
      ∀ P : NativeNonedgePair s0,
        χ (fun a => gPlusShapeImage W.1.map
          (resolvedFairEventOneGapOriginal s0 hEmpty (P.indices a))) ∈ colours := by
  obtain ⟨src,hOrbit⟩ := nativeNonedge_history_orbits s0 hEmpty
  obtain ⟨W,colours,hCard,hColour⟩ := finiteIndexedGPlus_sources_colour_bound
    (hensonForbiddenFamily 4 (by decide)) 2 src χ
  rw [history_card] at hCard
  refine ⟨W,colours,hCard,?_⟩
  intro P
  obtain ⟨F,hF⟩ := hOrbit P
  have h := hColour (P.history hEmpty) F
  simpa only [hF] using h

end Kk
