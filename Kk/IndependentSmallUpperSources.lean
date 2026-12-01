import Kk.IndependentSmallLowerBound
import Kk.IndependentRetainedWord
import Kk.NonedgeSharpUpper
import Mathlib.Tactic

/-!
# Native finite independent tuples and the upper-bound reduction

The source orbit step and the transfer to ordinary graphs are generic.
The only remaining triple-specific input is a history-indexed equality
of retained source codes. The theorem below states that obligation
explicitly and does not assume the degree bound itself.
-/

namespace Kk
open SuccessorTree SuccessorTree.V10

structure NativeIndependentTuple (s0 : ResolvedBareStage 4 (resolvedEvenTail 0))
    (q : Nat) where
  selected : Finset Nat
  card_eq : selected.card = q
  nonedge : ∀ i ∈ selected, ∀ j ∈ selected, i ≠ j →
    s0.edge (2*i) (2*j) = false

namespace NativeIndependentTuple

variable {s0 : ResolvedBareStage 4 (resolvedEvenTail 0)} {q : Nat}

noncomputable def indices (P : NativeIndependentTuple s0 q) : Fin q → Nat :=
  P.selected.orderEmbOfFin P.card_eq

theorem indices_mem (P : NativeIndependentTuple s0 q) (a : Fin q) :
    P.indices a ∈ P.selected :=
  P.selected.orderEmbOfFin_mem P.card_eq a

theorem indices_strictMono (P : NativeIndependentTuple s0 q) :
    StrictMono P.indices :=
  (P.selected.orderEmbOfFin P.card_eq).strictMono

noncomputable def retained (P : NativeIndependentTuple s0 q) : Finset Nat :=
  resolvedFairRetainedPositions s0 (resolvedDiaryKeep s0 P.selected) (P.selected.sup id)

noncomputable def sourceCode (P : NativeIndependentTuple s0 q) (a : Fin q) :
    FinitePartialCode 1 0 1 :=
  let R := P.retained.filter (fun p => p ≤ resolvedFairEventCodePosition s0 (P.indices a))
  oneGapRetainedCode (resolvedFairEventEdge s0) (oneGapFinsetSelectionExtend R) R.card

theorem selectedCode_mem (P : NativeIndependentTuple s0 q) (a : Fin q) :
    resolvedFairEventCodePosition s0 (P.indices a) ∈ P.retained := by
  classical
  unfold retained
  apply (resolvedFairRetainedPositions_mem_iff s0 _ _ _).mpr
  refine ⟨(resolvedFairEventCodePosition_strictMono s0).monotone
    (Finset.le_sup (f := id) (P.indices_mem a)),?_⟩
  rw [resolvedFairVertexEventIndex_codePosition]
  unfold resolvedDiaryKeep
  rw [resolvedFairSelectedKeep_code]
  exact decide_eq_true (P.indices_mem a)

/-- Full inverse sources are obtained directly from the previously
proved retained-level theorem for finite selected sets. -/
theorem exists_common_source (P : NativeIndependentTuple s0 q) (hEmpty : s0.old = ∅) :
    ∃ F : SMTree.MMap (normalizedKptSMTree NonedgeFamily),
      ∃ t : Fin q → NonedgeGPlusVertex,
        ∀ a, gPlusShapeImage F.map (t a) =
          resolvedFairEventOneGapOriginal s0 hEmpty (P.indices a) ∧
          (t a).val = P.sourceCode a := by
  classical
  obtain ⟨F,hF⟩ := resolvedDiarySelection_sources s0 hEmpty P.selected
  have hA (a : Fin q) : ∃ A : NonedgeGPlusVertex,
      gPlusShapeImage F.map A = resolvedFairEventOneGapOriginal s0 hEmpty (P.indices a) ∧
      A.val = P.sourceCode a := by
    obtain ⟨A,hImage,hCode⟩ := hF (P.indices a) (P.indices_mem a)
    exact ⟨A,hImage,hCode⟩
  choose t ht using hA
  exact ⟨F,t,ht⟩

/-- A common descriptor word identifies every complete padded source
prefix, including all L/E atoms. Labels are chronological original
indices, not lexicographic branch indices. -/
theorem sourceCode_eq_of_word (P Q : NativeIndependentTuple s0 q)
    (hEmpty : s0.old = ∅) {n : Nat}
    (word : Fin n → IndependentRetainedBlock q)
    (R T : IndependentRetainedWordRealization s0 word)
    (hRP : R.positions = P.retained) (hTQ : T.positions = Q.retained)
    (hR : R.target = P.indices) (hT : T.target = Q.indices) :
    ∀ a : Fin q, P.sourceCode a = Q.sourceCode a := by
  intro a
  have hMem : resolvedFairEventCodePosition s0 (R.target a) ∈ R.positions := by
    rw [hR,hRP]
    exact P.selectedCode_mem a
  obtain ⟨b,h0,h1⟩ := (R.complete _).mp hMem
  have hIndex := resolvedFairEvent_interval_index s0 (R.occurrence b)
    (resolvedFairEventCodePosition s0 (R.target a)) h0 h1
  rw [resolvedFairVertexEventIndex_codePosition] at hIndex
  have hc := (R.coding_label b a).mpr hIndex.symm
  have hEq := R.codingPrefix_eq hEmpty T hEmpty b a hc
  dsimp only at hEq
  rw [hRP,hTQ,hR,hT] at hEq
  exact hEq

end NativeIndependentTuple

/-- The palette reduction uses one genuine common global orbit per
record. No assumption about a lower-bound colouring is needed. -/
theorem nativeIndependent_history_orbits {q : Nat} {ι : Type*}
    (s0 : ResolvedBareStage 4 (resolvedEvenTail 0)) (hEmpty : s0.old = ∅)
    (record : NativeIndependentTuple s0 q → ι)
    (hCodes : ∀ P Q, record P = record Q → ∀ a, P.sourceCode a = Q.sourceCode a) :
    ∃ src : ι → Fin q → NonedgeGPlusVertex,
      ∀ P : NativeIndependentTuple s0 q,
        ∃ F : SMTree.MMap (normalizedKptSMTree NonedgeFamily),
          ∀ a, gPlusShapeImage F.map (src (record P) a) =
            resolvedFairEventOneGapOriginal s0 hEmpty (P.indices a) := by
  classical
  have hSource := fun P : NativeIndependentTuple s0 q => P.exists_common_source hEmpty
  choose F t hT using hSource
  let realized (h : ι) := ∃ P : NativeIndependentTuple s0 q, record P = h
  let src (h : ι) : Fin q → NonedgeGPlusVertex :=
    if hh : realized h then t (Classical.choose hh)
    else fun _ => resolvedFairEventOneGapOriginal s0 hEmpty 0
  refine ⟨src,?_⟩
  intro P
  have hr : realized (record P) := ⟨P,rfl⟩
  let Q := Classical.choose hr
  have hQ : record Q = record P := Classical.choose_spec hr
  have hSame (a : Fin q) : t Q a = t P a := by
    apply Subtype.ext
    rw [(hT Q a).2,(hT P a).2]
    exact hCodes Q P hQ a
  refine ⟨F P,?_⟩
  intro a
  have hSrc : src (record P) a = t Q a := by
    unfold src
    rw [dif_pos hr]
  rw [hSrc,hSame a]
  exact (hT P a).1

theorem nativeIndependent_GPlus_colour_bound {q : Nat}
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    (s0 : ResolvedBareStage 4 (resolvedEvenTail 0)) (hEmpty : s0.old = ∅)
    (record : NativeIndependentTuple s0 q → ι)
    (hCodes : ∀ P Q, record P = record Q → ∀ a, P.sourceCode a = Q.sourceCode a)
    (χ : (Fin q → NonedgeGPlusVertex) → κ) :
    ∃ (W : SMTree.ShapeSubspace (normalizedKptSMTree NonedgeFamily) 0)
      (colours : Finset κ), colours.card ≤ Fintype.card ι ∧
      ∀ P : NativeIndependentTuple s0 q,
        χ (fun a => gPlusShapeImage W.1.map
          (resolvedFairEventOneGapOriginal s0 hEmpty (P.indices a))) ∈ colours := by
  obtain ⟨src,hOrbit⟩ := nativeIndependent_history_orbits s0 hEmpty record hCodes
  obtain ⟨W,colours,hCard,hColour⟩ := finiteIndexedGPlus_sources_colour_bound
    NonedgeFamily q src χ
  refine ⟨W,colours,hCard,?_⟩
  intro P
  obtain ⟨F,hF⟩ := hOrbit P
  have h := hColour (record P) F
  simpa only [hF] using h

end Kk

namespace Kk.IndependentSmall
open SuccessorTree SuccessorTree.V10
open Kk.NonedgeBRD (boolAdj boolAdj_eq_true boolAdj_eq_false IsHenson4)

/-- Exactly the remaining upper-bound obligation. It concerns a
finite history assignment and equality of literal source prefixes,
not canonization, unavoidability or any proposed BRD. -/
def NativeTripleSourceHistory : Prop :=
  ∀ (s0 : ResolvedBareStage 4 (resolvedEvenTail 0)) (hEmpty : s0.old = ∅),
    ∃ record : NativeIndependentTuple s0 3 → History (initial 3),
      ∀ P Q, record P = record Q → ∀ a, P.sourceCode a = Q.sourceCode a

theorem nativeTriple_colour_bound_of_source_history (hHistory : NativeTripleSourceHistory)
    {κ : Type*} [Fintype κ]
    (s0 : ResolvedBareStage 4 (resolvedEvenTail 0)) (hEmpty : s0.old = ∅)
    (χ : (Fin 3 → NonedgeGPlusVertex) → κ) :
    ∃ (W : SMTree.ShapeSubspace (normalizedKptSMTree NonedgeFamily) 0)
      (colours : Finset κ), colours.card ≤ 120487 ∧
      ∀ P : NativeIndependentTuple s0 3,
        χ (fun a => gPlusShapeImage W.1.map
          (resolvedFairEventOneGapOriginal s0 hEmpty (P.indices a))) ∈ colours := by
  letI : Fintype (History (initial 3)) :=
    historyFintype tripleCertificate tripleCertificate_good (initial 3) initial3_in_certificate
  obtain ⟨record,hCodes⟩ := hHistory s0 hEmpty
  obtain ⟨W,colours,hCard,hColour⟩ :=
    nativeIndependent_GPlus_colour_bound s0 hEmpty record hCodes χ
  rw [independent3_history_card] at hCard
  exact ⟨W,colours,hCard,hColour⟩

/-- Convert an injective independent tuple to its unordered graph
copy. The resulting copy does not depend on the enumeration. -/
def IndependentCopy.ofTuple {G : SimpleGraph Nat} {q : Nat}
    (t : Fin q → Nat) (hInj : Function.Injective t)
    (hNonedge : ∀ a b, ¬ G.Adj (t a) (t b)) : IndependentCopy G q := by
  refine ⟨Finset.univ.map ⟨t,hInj⟩,by simp,?_⟩
  intro x hx y hy
  obtain ⟨a,_,rfl⟩ := Finset.mem_map.mp hx
  obtain ⟨b,_,rfl⟩ := Finset.mem_map.mp hy
  exact hNonedge a b

/-- Ordinary sharp upper bound follows from the explicitly remaining
native history statement. Uses the same induced G+ graph as the
already verified nonedge proof; no lower-bound assumption is used. -/
theorem independentTriple_upper_of_source_history (hHistory : NativeTripleSourceHistory)
    (G : SimpleGraph Nat) (hG : IsHenson4 G) : DegreeLE G 3 120487 := by
  classical
  intro k colour
  by_cases hk : Nonempty (Fin k)
  · let E := boolAdj G
    have hFree := boolAdj_finite_clique_bound G hG.1
    have hSym : ∀ x y, E x y = E y x := by
      intro x y
      simp only [E,boolAdj,G.adj_comm]
    have hLoops : ∀ x, E x x = false := by intro x; simp [E]
    let s0 := resolvedInitialStage E hFree hSym hLoops
    have hEmpty : s0.old = ∅ := rfl
    let C := resolvedFairEventOneGapPartial s0
    let hAvoid := resolvedFairEventOneGapPartial_avoids s0 hEmpty
    let enum : Nat ≃ NonedgeGPlusVertex := GPlusEnumeration.enumerate C NonedgeFamily hAvoid
    have hSize : Monotone (fun x => (enum x).val.size) :=
      GPlusEnumeration.enumerate_size_mono C NonedgeFamily hAvoid
    let H := gPlusHensonGraph enum hSize
    let emb : H ↪g G := HensonUniversality.inducedEmbedding H G
      (gPlusHensonGraph_free enum hSize) hG.2
    let rank (A : NonedgeGPlusVertex) : Nat := emb (enum.symm A)
    have hRankInj : Function.Injective rank := emb.injective.comp enum.symm.injective
    let defaultColour : Fin k := Classical.choice hk
    let χ (t : Fin 3 → NonedgeGPlusVertex) : Fin k :=
      if h : Function.Injective (rank ∘ t) ∧
          (∀ a b, ¬ G.Adj (rank (t a)) (rank (t b))) then
        colour (IndependentCopy.ofTuple (rank ∘ t) h.1 h.2)
      else defaultColour
    obtain ⟨W,palette,hCard,hColour⟩ :=
      nativeTriple_colour_bound_of_source_history hHistory s0 hEmpty χ
    let image (n : Nat) := gPlusShapeImage W.1.map (resolvedFairEventOneGapOriginal s0 hEmpty n)
    have hInd := gPlusShapeImage_induced_LPlus W.1.map
    have hImageInj : Function.Injective image :=
      hInd.1.comp (resolvedFairEventOneGapOriginal_injective s0 hEmpty)
    let f : G ↪g G :=
      { toFun := rank ∘ image
        inj' := hRankInj.comp hImageInj
        map_rel_iff' := by
          intro x y
          change G.Adj (rank (image x)) (rank (image y)) ↔ G.Adj x y
          by_cases hxy : x = y
          · subst y
            simp
          have hne : enum.symm (image x) ≠ enum.symm (image y) :=
            fun he => hxy (hImageInj (enum.symm.injective he))
          change G.Adj (emb (enum.symm (image x))) (emb (enum.symm (image y))) ↔ G.Adj x y
          rw [emb.map_adj_iff,gPlusHensonGraph_adj_iff enum hSize _ _ hne]
          simp only [Equiv.apply_symm_apply]
          have hB : finiteGPlusBinary (image x) (image y) 0 =
              E x y := (hInd.2.1 _ _ 0).trans
                (resolvedInitialEventOneGapOriginal_binary E hFree hSym hLoops x y hxy)
          rw [hB]
          exact boolAdj_eq_true G x y }
    refine ⟨f,palette,hCard,?_⟩
    intro A
    have hN : ∀ i ∈ A.val, ∀ j ∈ A.val, i ≠ j →
        s0.edge (2*i) (2*j) = false := by
      intro i hi j hj _
      change E (2*i/2) (2*j/2) = false
      rw [show 2*i/2 = i by omega,show 2*j/2 = j by omega]
      exact (boolAdj_eq_false G i j).mpr (A.property.2 i hi j hj)
    let P : NativeIndependentTuple s0 3 := ⟨A.val,A.property.1,hN⟩
    let t : Fin 3 → NonedgeGPlusVertex := fun a => image (P.indices a)
    have hT : χ t ∈ palette := hColour P
    have hValid : Function.Injective (rank ∘ t) ∧
        (∀ a b, ¬ G.Adj (rank (t a)) (rank (t b))) := by
      constructor
      · exact f.injective.comp P.indices_strictMono.injective
      · intro a b hAdj
        exact A.property.2 (P.indices a) (P.indices_mem a)
          (P.indices b) (P.indices_mem b) (f.map_adj_iff.mp hAdj)
    have hCopy : IndependentCopy.ofTuple (rank ∘ t) hValid.1 hValid.2 =
        IndependentCopy.map f A := by
      apply Subtype.ext
      change Finset.univ.map (⟨rank ∘ t,hValid.1⟩ : Fin 3 ↪ Nat) =
        A.val.map f.toEmbedding
      ext x
      constructor
      · intro hx
        obtain ⟨a,_,ha⟩ := Finset.mem_map.mp hx
        exact Finset.mem_map.mpr ⟨P.indices a,P.indices_mem a,ha⟩
      · intro hx
        obtain ⟨y,hy,hyx⟩ := Finset.mem_map.mp hx
        have hRange : y ∈ Set.range P.indices := by
          change y ∈ Set.range (A.val.orderEmbOfFin A.property.1)
          rw [A.val.range_orderEmbOfFin A.property.1]
          exact hy
        obtain ⟨a,ha⟩ := hRange
        refine Finset.mem_map.mpr ⟨a,Finset.mem_univ _,?_⟩
        change f (P.indices a) = x
        rw [ha]
        exact hyx
    unfold χ at hT
    rw [dif_pos hValid,hCopy] at hT
    exact hT
  · refine ⟨HensonUniversality.inducedEmbedding G G hG.1 hG.2,∅,by simp,?_⟩
    intro A
    exact False.elim (hk ⟨colour A⟩)

end Kk.IndependentSmall
