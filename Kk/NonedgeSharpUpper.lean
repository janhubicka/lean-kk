import Kk.NonedgeSharpPalette
import Kk.NonedgeBRD24
import SuccessorTree.V10.GPlusSizeEnumeration
import SuccessorTree.V10.GPlusInducedAction
import Mathlib.Tactic

/-!
# The sharp upper bound in the ordinary Henson graph

The ambient G+ graph uses the literal diagonal record on equal
arguments and the binary record on distinct arguments. The pinned
enumerated-age theorem forbids loops, asymmetric pairs and K4.
Embed that countable graph into the original Henson graph by its
ordinary extension property. The stabilized copy of the selected
originals then induces a genuine self-embedding of the Henson graph.
-/

namespace Kk
open SuccessorTree SuccessorTree.V10 NonedgeBRD

abbrev NonedgeFamily := hensonForbiddenFamily 4 (by decide)
abbrev NonedgeGPlusVertex := FiniteGPlusVertex NonedgeFamily

noncomputable def gPlusHensonEdge (enum : Nat → NonedgeGPlusVertex) (x y : Nat) : Bool :=
  if x = y then finiteGPlusDiagonal (enum x) 0 else finiteGPlusBinary (enum x) (enum y) 0

/-- The normalized dictionary preserves off-diagonal AND diagonal
atoms. No tacit graph symmetry of the generic G+ language is used. -/
theorem gPlusHensonEdge_avoids (enum : Nat → NonedgeGPlusVertex)
    (hSize : Monotone (fun x => (enum x).val.size)) :
    ∀ bad, bad ∈ NonedgeFamily → bad.Avoids (normalizedGraphModel (gPlusHensonEdge enum)) := by
  have hAvoid := finiteGPlusEnumeratedL_avoids_family enum hSize
  have hRealizes {r : Nat} (P : ForbiddenAtomicPattern r 1 0 1) (f : Fin r → Nat)
      (h : (normalizedGraphModel (gPlusHensonEdge enum)).Realizes P f) :
      (finiteGPlusEnumeratedL enum).Realizes P f := by
    refine ⟨h.1,?_,?_,?_,?_⟩
    · intro i
      simp [finiteGPlusEnumeratedL]
    · intro i j hij t
      have ht : t = (0 : Fin 1) := Subsingleton.elim _ _
      subst t
      have hne : f i ≠ f j := fun he => hij (h.1.injective he)
      have hh := h.2.2.1 i j hij (0 : Fin 1)
      change gPlusHensonEdge enum (f i) (f j) = P.binary i j 0 at hh
      change finiteGPlusBinary (enum (f i)) (enum (f j)) 0 = P.binary i j 0
      simpa only [gPlusHensonEdge,if_neg hne] using hh
    · intro i t
      exact Fin.elim0 t
    · intro i t
      have ht : t = (0 : Fin 1) := Subsingleton.elim _ _
      subst t
      have hh := h.2.2.2.2 i (0 : Fin 1)
      change gPlusHensonEdge enum (f i) (f i) = P.diagonal i 0 at hh
      change finiteGPlusDiagonal (enum (f i)) 0 = P.diagonal i 0
      simpa only [gPlusHensonEdge,if_pos rfl] using hh
  intro bad hMem
  cases bad with
  | singleton P hNeutral =>
      rintro ⟨f,h⟩
      exact hAvoid _ hMem ⟨f,hRealizes P f h⟩
  | nontrivial r P hr hIrred =>
      rintro ⟨f,h⟩
      exact hAvoid _ hMem ⟨f,hRealizes P f h⟩

noncomputable def gPlusHensonGraph (enum : Nat → NonedgeGPlusVertex)
    (hSize : Monotone (fun x => (enum x).val.size)) : SimpleGraph Nat :=
  graphOfBool (gPlusHensonEdge enum)
    (hensonForbiddenFamily_no_loops 4 (by decide) _ (gPlusHensonEdge_avoids enum hSize))
    (hensonForbiddenFamily_symmetric 4 (by decide) _ (gPlusHensonEdge_avoids enum hSize))

theorem gPlusHensonGraph_free (enum : Nat → NonedgeGPlusVertex)
    (hSize : Monotone (fun x => (enum x).val.size)) :
    (gPlusHensonGraph enum hSize).CliqueFree 4 :=
  (graphOfBool_cliqueFree_iff (gPlusHensonEdge enum) _ _ 4 (by decide)).mpr
    (gPlusHensonEdge_avoids enum hSize)

theorem gPlusHensonGraph_adj_iff (enum : Nat → NonedgeGPlusVertex)
    (hSize : Monotone (fun x => (enum x).val.size)) (x y : Nat) (hxy : x ≠ y) :
    (gPlusHensonGraph enum hSize).Adj x y ↔ finiteGPlusBinary (enum x) (enum y) 0 = true := by
  change gPlusHensonEdge enum x y = true ↔ _
  rw [gPlusHensonEdge,if_neg hxy]

theorem boolAdj_finite_clique_bound (G : SimpleGraph Nat) (hG : G.CliqueFree 4) :
    ∀ C : Finset Nat, IsDirectedCliqueOn (boolAdj G) C → C.card < 4 := by
  classical
  intro C hC
  by_contra hn
  have hCard : 4 ≤ C.card := by omega
  let f : Fin 4 → Nat := fun a => C.orderEmbOfFin rfl (Fin.castLE hCard a)
  have hf : StrictMono f := by
    intro a b h
    exact (C.orderEmbOfFin rfl).strictMono (show Fin.castLE hCard a < Fin.castLE hCard b from h)
  apply (no_increasing_clique_iff_cliqueFree G 4).mpr hG
  refine ⟨f,hf,?_⟩
  intro a b hab
  exact (boolAdj_eq_true G _ _).mp (hC (f a) (C.orderEmbOfFin_mem rfl _)
    (f b) (C.orderEmbOfFin_mem rfl _) (fun he => hab (hf.injective he)))

/-- The ordinary copy can always be enumerated by increasing endpoint
indices. This is why no factor of two from labelling enters the bound. -/
theorem NonedgeBRD.NonedgeCopy.exists_increasing_pair
    {G : SimpleGraph Nat} (A : NonedgeCopy G) :
    ∃ i j : Nat, i < j ∧ A.val = {i,j} := by
  classical
  let e : Fin 2 ↪o Nat := A.val.orderEmbOfFin A.property.1
  refine ⟨e 0,e 1,e.strictMono (by decide),?_⟩
  ext x
  constructor
  · intro hx
    have h : x ∈ Set.range e := by
      change x ∈ Set.range (A.val.orderEmbOfFin A.property.1)
      rw [A.val.range_orderEmbOfFin A.property.1]
      exact hx
    obtain ⟨i,rfl⟩ := h
    fin_cases i <;> simp
  · intro hx
    rcases Finset.mem_insert.mp hx with h | h
    · rw [h]
      exact A.val.orderEmbOfFin_mem A.property.1 0
    · rw [Finset.mem_singleton.mp h]
      exact A.val.orderEmbOfFin_mem A.property.1 1

/-- The sharp successor-tree upper bound on actual UNORDERED
nonedges of any ordinary countable Henson K4-free graph. No hypothesis
that every history occurs, or that the history colouring is
unavoidable, is used here. -/
theorem NonedgeBRD.degreeLE24_of_successor_diaries
    (G : SimpleGraph Nat) (hG : IsHenson4 G) : DegreeLE G 24 := by
  classical
  intro k colour
  let E := boolAdj G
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
  let defaultColour : Fin k := colour (Classical.choice (nonempty_nonedgeCopy_of_hensonExtension G hG.2))
  let χ (t : Fin 2 → NonedgeGPlusVertex) : Fin k :=
    if h : rank (t 0) ≠ rank (t 1) ∧ ¬ G.Adj (rank (t 0)) (rank (t 1)) then
      colour (NonedgeCopy.pair (rank (t 0)) (rank (t 1)) h.1 h.2)
    else defaultColour
  obtain ⟨W,palette,hCard,hColour⟩ :=
    nativeNonedge_GPlus_colour_bound24 s0 hEmpty χ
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
  obtain ⟨i,j,hij,hA⟩ := A.exists_increasing_pair
  have hNonadj : ¬ G.Adj i j := A.property.2 i (by rw [hA]; simp)
    j (by rw [hA]; simp)
  have hN : s0.edge (2*i) (2*j) = false := by
    change E (2*i/2) (2*j/2) = false
    rw [show 2*i/2 = i by omega,show 2*j/2 = j by omega]
    simp [E,boolAdj,hNonadj]
  let P : NativeNonedgePair s0 := ⟨i,j,hij,hN⟩
  let t : Fin 2 → NonedgeGPlusVertex := fun a => image (P.indices a)
  have hT : χ t ∈ palette := hColour P
  have hI : rank (t 0) = f i := rfl
  have hJ : rank (t 1) = f j := rfl
  have hValid : rank (t 0) ≠ rank (t 1) ∧ ¬ G.Adj (rank (t 0)) (rank (t 1)) := by
    rw [hI,hJ]
    exact ⟨fun he => (ne_of_lt hij) (f.injective he),fun he => hNonadj (f.map_adj_iff.mp he)⟩
  have hPair : NonedgeCopy.map f A =
      NonedgeCopy.pair (rank (t 0)) (rank (t 1)) hValid.1 hValid.2 := by
    apply Subtype.ext
    change A.val.map f.toEmbedding = {rank (t 0),rank (t 1)}
    rw [hA,hI,hJ]
    simp
  unfold χ at hT
  rw [dif_pos hValid,← hPair] at hT
  exact hT

end Kk
