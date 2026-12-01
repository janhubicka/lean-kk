import Kk.IndependentSmallTerminalTrace
import Kk.NonedgeLowerComplete
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic

/-!
# Ordinary independent-set lower bound

The colouring below has unordered independent subsets of the ordinary
graph as its domain. It is determined by the actual target coding nodes
and not by an embedding, a proposed history, or a realization witness.
-/

namespace Kk.IndependentSmall
open HensonOneType
open Kk.NonedgeBRD (boolAdj boolAdj_eq_true boolAdj_eq_false
  normalized_avoidance_iff_cliqueFree constructedHenson4
  constructedHenson4_cliqueFree constructedHenson4_leftDense
  constructedHenson4_isHenson4 IsHenson4
  lowerPhysical_originalCode lowerPhysical_originalCode_eq)

def IndependentCopy (G : SimpleGraph Nat) (n : Nat) :=
  {s : Finset Nat // s.card = n ∧ ∀ x ∈ s, ∀ y ∈ s, ¬ G.Adj x y}

namespace IndependentCopy

variable {G H : SimpleGraph Nat} {n : Nat}

def map (f : G ↪g H) (A : IndependentCopy G n) : IndependentCopy H n := by
  refine ⟨A.val.map f.toEmbedding, ?_, ?_⟩
  · simpa using A.property.1
  · intro x hx y hy hAdj
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hy
    exact A.property.2 a ha b hb (f.map_adj_iff.mp hAdj)

@[simp] theorem map_comp {J : SimpleGraph Nat}
    (f : G ↪g H) (g : H ↪g J) (A : IndependentCopy G n) :
    map g (map f A) = map (g.comp f) A := by
  apply Subtype.ext
  simp only [map, Finset.map_map]
  rfl

end IndependentCopy

/-- Ordinary finite-colouring quantifiers, with no numerical
history hypothesis built into the degree. -/
def DegreeLE (G : SimpleGraph Nat) (n t : Nat) : Prop :=
  ∀ k : Nat, ∀ c : IndependentCopy G n → Fin k,
    ∃ f : G ↪g G, ∃ palette : Finset (Fin k),
      palette.card ≤ t ∧
      ∀ A : IndependentCopy G n, c (IndependentCopy.map f A) ∈ palette

def Unavoidable (G : SimpleGraph Nat) (n t : Nat)
    (c : IndependentCopy G n → Fin t) : Prop :=
  ∀ f : G ↪g G,
    Function.Surjective (fun A : IndependentCopy G n =>
      c (IndependentCopy.map f A))

theorem unavoidable_le_degree_bound (G : SimpleGraph Nat) (n : Nat)
    {t s : Nat} (c : IndependentCopy G n → Fin t)
    (hUnavoidable : Unavoidable G n t c) (hBound : DegreeLE G n s) :
    t ≤ s := by
  obtain ⟨f, palette, hCard, hColours⟩ := hBound t c
  have hAll : Finset.univ ⊆ palette := by
    intro colour _
    obtain ⟨A, hA⟩ := hUnavoidable f colour
    rw [← hA]
    exact hColours A
  have hCount := Finset.card_le_card hAll
  simpa using hCount.trans hCard

theorem degreeLE_of_mutual_embeddings {G H : SimpleGraph Nat}
    (i : G ↪g H) (j : H ↪g G) (n t : Nat)
    (h : DegreeLE G n t) : DegreeLE H n t := by
  intro k c
  obtain ⟨f, palette, hCard, hColours⟩ :=
    h k (fun A => c (IndependentCopy.map i A))
  refine ⟨i.comp (f.comp j), palette, hCard, ?_⟩
  intro A
  simpa only [IndependentCopy.map_comp] using hColours (IndependentCopy.map j A)

/-- A finite set of actual originals has exactly one associated set of
coding nodes. This is the same coding map as for the proved nonedge BRD. -/
noncomputable def originalCodeSet (G : SimpleGraph Nat)
    (hFree : G.CliqueFree 4) (S : Finset Nat) :
    Finset (HensonOneType 4 (boolAdj G)) := by
  classical
  exact S.image (lowerPhysical_originalCode G hFree)

theorem originalCodeSet_eq (G : SimpleGraph Nat) (hFree : G.CliqueFree 4)
    (S : Finset Nat) (T : Finset (HensonOneType 4 (boolAdj G)))
    (hCode : ∀ x ∈ T, IsCodingNode x)
    (hLevels : T.image (fun x => x.level) = S) :
    originalCodeSet G hFree S = T := by
  classical
  ext y
  change y ∈ S.image (lowerPhysical_originalCode G hFree) ↔ y ∈ T
  constructor
  · intro hy
    obtain ⟨i,hi,he⟩ := Finset.mem_image.mp hy
    rw [← hLevels] at hi
    obtain ⟨x,hx,hxi⟩ := Finset.mem_image.mp hi
    rw [← hxi,lowerPhysical_originalCode_eq G hFree x (hCode x hx)] at he
    exact he ▸ hx
  · intro hy
    refine Finset.mem_image.mpr ⟨y.level,?_,lowerPhysical_originalCode_eq G hFree y (hCode y hy)⟩
    rw [← hLevels]
    exact Finset.mem_image.mpr ⟨y,hy,rfl⟩

noncomputable def tripleNumbering : History (initial 3) ≃ Fin 120487 := by
  letI : Fintype (History (initial 3)) :=
    historyFintype tripleCertificate tripleCertificate_good (initial 3) initial3_in_certificate
  exact Fintype.equivFinOfCardEq independent3_history_card

/-- An observation word can have at most one accepted history.
The arbitrary default on malformed observations does not affect
occurrence of any accepted history. -/
noncomputable def tripleHistoryOfWord (w : List Observation) : History (initial 3) := by
  classical
  exact if h : ∃ a : History (initial 3), a.val.map observeStep = w
    then Classical.choose h else tripleNumbering.symm 0

theorem tripleHistoryOfWord_eq (a : History (initial 3)) (w : List Observation)
    (hWord : a.val.map observeStep = w) : tripleHistoryOfWord w = a := by
  classical
  unfold tripleHistoryOfWord
  have h : ∃ b : History (initial 3), b.val.map observeStep = w := ⟨a,hWord⟩
  rw [dif_pos h]
  apply Subtype.ext
  exact accepted_observations_injective (initial 3) _ _
    (Classical.choose h).property a.property
    ((Classical.choose_spec h).trans hWord.symm)

noncomputable def tripleRecord (G : SimpleGraph Nat) (hFree : G.CliqueFree 4)
    (A : IndependentCopy G 3) : History (initial 3) :=
  tripleHistoryOfWord (terminalObservationWord (originalCodeSet G hFree A.val))

/-- The actual, fixed reader is surjective in EVERY induced self-copy of
the explicit left-dense graph, not merely in one special realization. -/
theorem tripleHistoriesOccur_constructed :
    ∀ f : constructedHenson4 ↪g constructedHenson4,
      Function.Surjective (fun A : IndependentCopy constructedHenson4 3 =>
        tripleRecord constructedHenson4 constructedHenson4_cliqueFree
          (IndependentCopy.map f A)) := by
  classical
  intro f history
  let G := constructedHenson4
  let E := boolAdj G
  have hAvoid : ∀ bad, bad ∈ hensonForbiddenFamily 4 (by decide) →
      bad.Avoids (normalizedGraphModel E) :=
    (normalized_avoidance_iff_cliqueFree G 4 (by decide)).mpr constructedHenson4_cliqueFree
  have hInduced : ∀ a b, a ≠ b → E a b = E (f a) (f b) := by
    intro a b _
    change boolAdj constructedHenson4 a b = boolAdj constructedHenson4 (f a) (f b)
    simp only [boolAdj,f.map_adj_iff]
  obtain ⟨C,R,hWord⟩ := independent_root_terminal_observations E E f
    hAvoid constructedHenson4_leftDense hAvoid f.injective hInduced
    2 history.val initial3_in_certificate history.property
  have hNonadj : ∀ a ∈ R.src, ∀ b ∈ R.src, ¬ G.Adj a b := by
    intro a ha b hb
    by_cases hab : a = b
    · subst b
      exact G.irrefl
    · have h := R.independent a (Finset.mem_union_right _ ha)
        b (Finset.mem_union_right _ hb) hab
      exact (boolAdj_eq_false G a b).mp h.1
  let A : IndependentCopy G 3 := ⟨R.src,R.count,hNonadj⟩
  have hLevels : R.tgt.image (fun y => y.level) = (IndependentCopy.map f A).val := by
    rw [R.imageLevels]
    change R.src.image (fun a => f a) = R.src.map f.toEmbedding
    ext x
    constructor
    · intro hx
      obtain ⟨a,ha,he⟩ := Finset.mem_image.mp hx
      exact Finset.mem_map.mpr ⟨a,ha,he⟩
    · intro hx
      obtain ⟨a,ha,he⟩ := Finset.mem_map.mp hx
      exact Finset.mem_image.mpr ⟨a,ha,he⟩
  have hSet := originalCodeSet_eq G constructedHenson4_cliqueFree
    (IndependentCopy.map f A).val R.tgt R.coding hLevels
  refine ⟨A,?_⟩
  change tripleRecord G constructedHenson4_cliqueFree (IndependentCopy.map f A) = history
  unfold tripleRecord
  rw [hSet]
  exact tripleHistoryOfWord_eq history _ hWord.symm

theorem tripleUnavoidable_constructed :
    Unavoidable constructedHenson4 3 120487
      (fun A => tripleNumbering
        (tripleRecord constructedHenson4 constructedHenson4_cliqueFree A)) := by
  intro f colour
  obtain ⟨history,rfl⟩ := tripleNumbering.surjective colour
  obtain ⟨A,hA⟩ := tripleHistoriesOccur_constructed f history
  exact ⟨A,congrArg tripleNumbering hA⟩

/-- Actual lower bound for every ordinary Henson graph. In particular
this statement does not assert an upper bound or use the upper proof. -/
theorem independentTriple_lower (G : SimpleGraph Nat) (hG : IsHenson4 G)
    (t : Nat) (hBound : DegreeLE G 3 t) : 120487 ≤ t := by
  obtain ⟨⟨i⟩,⟨j⟩⟩ := Kk.HensonUniversality.isHenson4_mutually_embeddable
    G constructedHenson4 hG constructedHenson4_isHenson4
  exact unavoidable_le_degree_bound constructedHenson4 3 _
    tripleUnavoidable_constructed (degreeLE_of_mutual_embeddings i j 3 t hBound)

end Kk.IndependentSmall
