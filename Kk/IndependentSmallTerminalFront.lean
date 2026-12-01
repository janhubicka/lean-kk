import Kk.IndependentSmallCheckpointTransitions
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic

/-!
# Canonical terminal-set front reader

The target front at a cut is defined by the eventual coding nodes,
not by the choices used in their construction.
-/

namespace Kk
open HensonOneType

/-- All live terminal types are covered, and every live branch
has at least one terminal descendant. -/
def TerminalDescends {d : Nat} {E : Nat → Nat → Bool}
    (A : Finset (HensonOneType 4 E))
    (w : Fin d → HensonOneType 4 E) : Prop :=
  (∀ x ∈ A, ∃ i, w i ≤ x) ∧ (∀ i, ∃ x ∈ A, w i ≤ x)

theorem terminalDescends_map {d n : Nat} {E : Nat → Nat → Bool}
    (A : Finset (HensonOneType 4 E))
    (u : Fin d → HensonOneType 4 E) (w : Fin n → HensonOneType 4 E)
    (pi : Fin n → Fin d) (hPi : Function.Surjective pi)
    (hExt : ∀ i, u (pi i) ≤ w i) (h : TerminalDescends A w) :
    TerminalDescends A u := by
  constructor
  · intro x hx
    obtain ⟨i,hi⟩ := h.1 x hx
    exact ⟨pi i,(hExt i).trans hi⟩
  · intro j
    obtain ⟨i,hij⟩ := hPi j
    obtain ⟨x,hx,hi⟩ := h.2 i
    refine ⟨x,hx,?_⟩
    rw [← hij]
    exact (hExt i).trans hi

theorem terminalDescends_empty {E : Nat → Nat → Bool}
    (w : Fin 0 → HensonOneType 4 E) :
    TerminalDescends (∅ : Finset (HensonOneType 4 E)) w := by
  constructor
  · intro x hx
    simp at hx
  · intro i
    exact Fin.elim0 i

/-- A terminal set occupying a common-level front has no coding
original before that level. -/
theorem terminalDescends_level {d : Nat} {E : Nat → Nat → Bool}
    (A : Finset (HensonOneType 4 E))
    (w : Fin d → HensonOneType 4 E) (k : Nat)
    (hLevel : ∀ i, (w i).level = k) (h : TerminalDescends A w) :
    ∀ x ∈ A, k ≤ x.level := by
  intro x hx
  obtain ⟨i,hi⟩ := h.1 x hx
  simpa only [hLevel i] using hi.1

/-- A prefix of a fixed terminal at a fixed level is unique. -/
theorem lowerPhysical_same_level_common_extension
    {E : Nat → Nat → Bool} (u v x : HensonOneType 4 E)
    (hLevel : u.level = v.level) (hu : u ≤ x) (hv : v ≤ x) :
    u = v := by
  apply eq_of_level_neighbours u v hLevel
  ext a
  by_cases ha : a < u.level
  · exact (hu.2 a ha).trans ((hv.2 a (by rwa [← hLevel])).symm)
  · have hNu : a ∉ u.neighbours := fun h => ha (u.below a h)
    have hNv : a ∉ v.neighbours := fun h => ha (by rw [hLevel]; exact v.below a h)
    simp [hNu,hNv]

/-- First-difference lex order cannot point both ways. -/
theorem lowerPhysical_lex_asymm {E : Nat → Nat → Bool}
    {u v : HensonOneType 4 E} (h : lexBefore u v) : ¬ lexBefore v u := by
  rintro ⟨b,hbV,hbU,hbAgree,hbNeg,hbPos⟩
  obtain ⟨a,haU,haV,haAgree,haNeg,haPos⟩ := h
  rcases lt_trichotomy a b with hab | hab | hba
  · exact haNeg ((hbAgree a hab).mp haPos)
  · rw [hab] at haNeg
    exact haNeg hbPos
  · exact hbNeg ((haAgree b hba).mp hbPos)

/-- A strictly ordered bijection between finite initial segments
preserves the literal numeric labels. -/
theorem lowerPhysical_fin_bijection_labels {d n : Nat}
    (f : Fin d → Fin n) (hf : Function.Bijective f) (hm : StrictMono f) :
    d = n ∧ ∀ i, (f i).val = i.val := by
  have hCard := Fintype.card_congr (Equiv.ofBijective f hf)
  refine ⟨by simpa using hCard,?_⟩
  intro i
  have h : (Finset.Iio i).card = (Finset.Iio (f i)).card := by
    apply Finset.card_bijective f hf
    intro j
    simp only [Finset.mem_Iio]
    constructor
    · exact fun h => hm h
    · intro h
      by_contra hn
      exact (not_lt_of_ge (hm.monotone (le_of_not_gt hn))) h
  simpa only [Fin.card_Iio] using h.symm

/-- Two distinct sorted fronts occupying exactly the same terminal
set at the same level have the same literal labels, not just
isomorphic ages. -/
theorem terminalDescends_unique_labels
    {d n : Nat} {E : Nat → Nat → Bool}
    (A : Finset (HensonOneType 4 E)) (k : Nat)
    (u : Fin d → HensonOneType 4 E) (v : Fin n → HensonOneType 4 E)
    (hu : ∀ i, (u i).level = k) (hv : ∀ j, (v j).level = k)
    (hui : Function.Injective u) (hvi : Function.Injective v)
    (huS : IsTargetLexSorted d 4 E u) (hvS : IsTargetLexSorted n 4 E v)
    (huD : TerminalDescends A u) (hvD : TerminalDescends A v) :
    ∃ f : Fin d → Fin n, d = n ∧ (∀ i, (f i).val = i.val) ∧
      ∀ i, u i = v (f i) := by
  classical
  have hMatch : ∀ i, ∃ j, u i = v j := by
    intro i
    obtain ⟨x,hx,hux⟩ := huD.2 i
    obtain ⟨j,hvx⟩ := hvD.1 x hx
    exact ⟨j,lowerPhysical_same_level_common_extension (u i) (v j) x
      ((hu i).trans (hv j).symm) hux hvx⟩
  choose f hf using hMatch
  have hfI : Function.Injective f := by
    intro i j h
    apply hui
    rw [hf i,hf j,h]
  have hfS : Function.Surjective f := by
    intro j
    obtain ⟨x,hx,hvx⟩ := hvD.2 j
    obtain ⟨i,hux⟩ := huD.1 x hx
    have he := lowerPhysical_same_level_common_extension (u i) (v j) x
      ((hu i).trans (hv j).symm) hux hvx
    exact ⟨i,hvi ((hf i).symm.trans he)⟩
  have hfM : StrictMono f := by
    intro i j hij
    rcases lt_trichotomy (f i) (f j) with h | h | h
    · exact h
    · exact False.elim ((ne_of_lt hij) (hfI h))
    · have hOld := huS i j hij
      rw [hf i,hf j] at hOld
      exact False.elim (lowerPhysical_lex_asymm hOld (hvS _ _ h))
  obtain ⟨hSize,hLabels⟩ := lowerPhysical_fin_bijection_labels f ⟨hfI,hfS⟩ hfM
  exact ⟨f,hSize,hLabels,hf⟩

/-- A width together with an actual, ordered tuple of target types.
The representation predicate below is independent of any diary. -/
structure TerminalFront (E : Nat → Nat → Bool) where
  width : Nat
  nodes : Fin width → HensonOneType 4 E

def terminalFrontAt {E : Nat → Nat → Bool}
    (A : Finset (HensonOneType 4 E)) (k : Nat) (F : TerminalFront E) : Prop :=
  (∀ i, (F.nodes i).level = k) ∧ Function.Injective F.nodes ∧
    IsTargetLexSorted F.width 4 E F.nodes ∧
    TerminalDescends (A.filter (fun x => k ≤ x.level)) F.nodes

theorem terminalFrontAt_unique {E : Nat → Nat → Bool}
    (A : Finset (HensonOneType 4 E)) (k : Nat)
    (F G : TerminalFront E)
    (hF : terminalFrontAt A k F) (hG : terminalFrontAt A k G) : F = G := by
  rcases F with ⟨d,u⟩
  rcases G with ⟨n,v⟩
  change (∀ i, (u i).level = k) ∧ Function.Injective u ∧
    IsTargetLexSorted d 4 E u ∧
    TerminalDescends (A.filter (fun x => k ≤ x.level)) u at hF
  change (∀ i, (v i).level = k) ∧ Function.Injective v ∧
    IsTargetLexSorted n 4 E v ∧
    TerminalDescends (A.filter (fun x => k ≤ x.level)) v at hG
  obtain ⟨f,hn,hLabels,hMatch⟩ :=
    terminalDescends_unique_labels (A.filter (fun x => k ≤ x.level)) k u v
      hF.1 hG.1 hF.2.1 hG.2.1 hF.2.2.1 hG.2.2.1 hF.2.2.2 hG.2.2.2
  subst n
  have he : u = v := by
    funext i
    have hi : f i = i := Fin.ext (hLabels i)
    simpa only [hi] using hMatch i
  subst v
  rfl

/-- A single deterministic partial reader on finite actual terminal
sets. No choice of a compatible realization is an input. -/
noncomputable def terminalFrontReader {E : Nat → Nat → Bool}
    (A : Finset (HensonOneType 4 E)) (k : Nat) : Option (TerminalFront E) := by
  classical
  exact if h : ∃ F, terminalFrontAt A k F then some (Classical.choose h) else none

theorem terminalFrontReader_eq {E : Nat → Nat → Bool}
    (A : Finset (HensonOneType 4 E)) (k : Nat) (F : TerminalFront E)
    (hF : terminalFrontAt A k F) : terminalFrontReader A k = some F := by
  classical
  unfold terminalFrontReader
  have h : ∃ G, terminalFrontAt A k G := ⟨F,hF⟩
  rw [dif_pos h]
  exact congrArg some (terminalFrontAt_unique A k _ F (Classical.choose_spec h) hF)

/-- Numeric observation of the uniquely determined complete front. -/
noncomputable def terminalFrontProfile {E : Nat → Nat → Bool}
    (A : Finset (HensonOneType 4 E)) (k : Nat) :
    Option (Nat × IndependentSmall.Profile) :=
  (terminalFrontReader A k).map (fun F =>
    (F.width,IndependentSmall.encodeAge F.width (lowerPhysical_readAge F.nodes k)))

theorem terminalFrontProfile_eq {E : Nat → Nat → Bool}
    (A : Finset (HensonOneType 4 E)) (k : Nat) (F : TerminalFront E)
    (hF : terminalFrontAt A k F) :
    terminalFrontProfile A k =
      some (F.width,IndependentSmall.encodeAge F.width (lowerPhysical_readAge F.nodes k)) := by
  simp [terminalFrontProfile,terminalFrontReader_eq A k F hF]

/-- At every intermediate level the terminal set determines the
literal restriction of the extending endpoint, provided the old
distinct branches already existed at the beginning of the interval. -/
theorem terminalFrontAt_interval
    {d : Nat} {E : Nat → Nat → Bool}
    (A : Finset (HensonOneType 4 E)) (l k H : Nat)
    (u w : Fin d → HensonOneType 4 E)
    (hlk : l ≤ k) (hkH : k ≤ H)
    (hu : ∀ i, (u i).level = l) (hw : ∀ i, (w i).level = H)
    (hui : Function.Injective u) (huS : IsTargetLexSorted d 4 E u)
    (hExt : ∀ i, u i ≤ w i) (hDesc : TerminalDescends A w) :
    ∃ F : TerminalFront E,
      terminalFrontAt A k F ∧ F.width = d ∧
      terminalFrontProfile A k =
        some (d,IndependentSmall.encodeAge d (lowerPhysical_readAge w k)) := by
  classical
  let p : Fin d → HensonOneType 4 E := fun i =>
    restrictPrefix (w i) k (by rw [hw i]; exact hkH)
  have hpL (i : Fin d) : (p i).level = k := rfl
  have hUp (i : Fin d) : u i ≤ p i :=
    le_restrictPrefix_of_le (u i) (w i) (hExt i) k
      (by rw [hu i]; exact hlk) (by rw [hw i]; exact hkH)
  have hpW (i : Fin d) : p i ≤ w i := restrictPrefix_le _ _ _
  have hpD : TerminalDescends A p :=
    terminalDescends_map A p w id (fun i => ⟨i,rfl⟩) hpW hDesc
  have hFilter : A.filter (fun x => k ≤ x.level) = A := by
    ext x
    simp only [Finset.mem_filter]
    constructor
    · exact And.left
    · intro hx
      exact ⟨hx,hkH.trans (terminalDescends_level A w H hw hDesc x hx)⟩
  let F : TerminalFront E := ⟨d,p⟩
  have hAt : terminalFrontAt A k F := by
    change (∀ i, (p i).level = k) ∧ Function.Injective p ∧
      IsTargetLexSorted d 4 E p ∧ TerminalDescends (A.filter (fun x => k ≤ x.level)) p
    rw [hFilter]
    exact ⟨hpL,lowerPhysical_front_injective_of_extension l u p hu hui hUp,
      targetLexSorted_of_extensions d 4 E u p huS hUp,hpD⟩
  have hAge : lowerPhysical_readAge w k = lowerPhysical_readAge p k :=
    lowerPhysical_readAge_extension p w hpW k (fun i => by rw [hpL i])
  refine ⟨F,hAt,rfl,?_⟩
  rw [terminalFrontProfile_eq A k F hAt]
  change some (d,IndependentSmall.encodeAge d (lowerPhysical_readAge p k)) = _
  rw [hAge]

/-- At the precode front, the deleted branch is occupied by the
actual code itself and every other branch by its surviving future. -/
theorem terminalDescends_insert_code
    {d : Nat} {E : Nat → Nat → Bool}
    (A : Finset (HensonOneType 4 E))
    (pre : Fin (d+1) → HensonOneType 4 E)
    (w : Fin d → HensonOneType 4 E) (j : Fin (d+1))
    (hExt : ∀ i, pre (Fin.succAboveEmb j i) ≤ w i)
    (hDesc : TerminalDescends A w) :
    TerminalDescends (by classical exact insert (pre j) A) pre := by
  classical
  constructor
  · intro x hx
    rcases Finset.mem_insert.mp hx with hx | hx
    · subst x
      exact ⟨j,le_refl _⟩
    · obtain ⟨i,hi⟩ := hDesc.1 x hx
      exact ⟨Fin.succAboveEmb j i,(hExt i).trans hi⟩
  · intro i
    by_cases hij : i = j
    · subst i
      exact ⟨pre j,Finset.mem_insert_self _ _,le_refl _⟩
    · obtain ⟨k,hk⟩ := Fin.exists_succAbove_eq (x := i) (y := j) hij
      have hk' : Fin.succAboveEmb j k = i := by
        simpa only [Fin.succAboveEmb_apply] using hk
      obtain ⟨x,hx,hwx⟩ := hDesc.2 k
      refine ⟨x,Finset.mem_insert_of_mem hx,?_⟩
      rw [← hk']
      exact (hExt k).trans hwx

end Kk
