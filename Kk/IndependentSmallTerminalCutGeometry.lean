import Kk.IndependentSmallTerminalEvents
import Mathlib.Tactic

/-!
# Actual front witnesses for the event reader

Every front below is the genuine restriction of a terminal-occupied
endpoint. In the split interval the negative-daughter section is
used only before the true first disagreement. The full new front
is used afterwards.
-/

namespace Kk
open HensonOneType IndependentSmall

abbrev terminalCutFront {d : Nat} {E : Nat → Nat → Bool}
    (w : Fin d → HensonOneType 4 E) (k : Nat)
    (hk : ∀ i, k ≤ (w i).level) : TerminalFront E :=
  ⟨d,fun i => restrictPrefix (w i) k (hk i)⟩

theorem terminalCutFront_le {d : Nat} {E : Nat → Nat → Bool}
    (w : Fin d → HensonOneType 4 E) (k : Nat)
    (hk : ∀ i, k ≤ (w i).level) (i : Fin d) :
    (terminalCutFront w k hk).nodes i ≤ w i :=
  restrictPrefix_le (w i) k (hk i)

theorem terminalCutFront_age {d : Nat} {E : Nat → Nat → Bool}
    (w : Fin d → HensonOneType 4 E) (k : Nat)
    (hk : ∀ i, k ≤ (w i).level) :
    frontAgeTable (terminalCutFront w k hk) k =
      encodeAge d (lowerPhysical_readAge w k) := by
  let p : Fin d → HensonOneType 4 E := fun i => restrictPrefix (w i) k (hk i)
  have h := lowerPhysical_readAge_extension p w
    (fun i => restrictPrefix_le (w i) k (hk i)) k (fun _ => le_refl _)
  change encodeAge d (lowerPhysical_readAge p k) = _
  exact congrArg (encodeAge d) h.symm

theorem terminal_lex_ne {E : Nat → Nat → Bool}
    {u v : HensonOneType 4 E} (h : lexBefore u v) : u ≠ v := by
  intro he
  subst v
  obtain ⟨_,_,_,_,hn,hp⟩ := h
  exact hn hp

theorem terminal_sorted_injective {d : Nat} {E : Nat → Nat → Bool}
    (u : Fin d → HensonOneType 4 E) (h : IsTargetLexSorted d 4 E u) :
    Function.Injective u := by
  intro i j he
  by_contra hn
  rcases lt_or_gt_of_ne hn with hij | hji
  · exact terminal_lex_ne (h i j hij) he
  · exact terminal_lex_ne (h j i hji) he.symm

/-- If every terminal occupies a branch at level k, all of those
terminals are live at k. Thus no extra filter or occupancy choice
is hidden in the front witness. -/
theorem terminalFrontAt_of_descends {E : Nat → Nat → Bool}
    (A : Finset (HensonOneType 4 E)) (k : Nat) (F : TerminalFront E)
    (hLevel : ∀ i, (F.nodes i).level = k)
    (hSorted : IsTargetLexSorted F.width 4 E F.nodes)
    (hDesc : TerminalDescends A F.nodes) :
    terminalFrontAt A k F := by
  have hFilter : A.filter (fun x => k ≤ x.level) = A := by
    ext x
    simp only [Finset.mem_filter]
    constructor
    · exact And.left
    · intro hx
      exact ⟨hx,terminalDescends_level A F.nodes k hLevel hDesc x hx⟩
  unfold terminalFrontAt
  rw [hFilter]
  exact ⟨hLevel,terminal_sorted_injective F.nodes hSorted,hSorted,hDesc⟩

theorem terminalFrontAt_cut_sorted {d : Nat} {E : Nat → Nat → Bool}
    (A : Finset (HensonOneType 4 E)) (w : Fin d → HensonOneType 4 E)
    (k : Nat) (hk : ∀ i, k ≤ (w i).level)
    (hSorted : IsTargetLexSorted d 4 E (terminalCutFront w k hk).nodes)
    (hDesc : TerminalDescends A w) :
    terminalFrontAt A k (terminalCutFront w k hk) := by
  apply terminalFrontAt_of_descends A k _ (fun _ => rfl) hSorted
  exact terminalDescends_map A (terminalCutFront w k hk).nodes w id
    (fun i => ⟨i,rfl⟩) (terminalCutFront_le w k hk) hDesc

/-- A fixed-width interval uses the literal restriction of its
terminal-occupied endpoint at every cut. -/
theorem terminalFrontAt_cut_interval {d : Nat} {E : Nat → Nat → Bool}
    (A : Finset (HensonOneType 4 E)) (u w : Fin d → HensonOneType 4 E)
    (l k : Nat) (hlk : l ≤ k) (hk : ∀ i, k ≤ (w i).level)
    (hu : ∀ i, (u i).level = l)
    (hSorted : IsTargetLexSorted d 4 E u) (hExt : ∀ i, u i ≤ w i)
    (hDesc : TerminalDescends A w) :
    terminalFrontAt A k (terminalCutFront w k hk) := by
  apply terminalFrontAt_cut_sorted A w k hk _ hDesc
  apply targetLexSorted_of_extensions d 4 E u _ hSorted
  intro i
  exact le_restrictPrefix_of_le (u i) (w i) (hExt i) k
    (by rw [hu i]; exact hlk) (hk i)

/-- The section omits the positive daughter. Before the true split
both daughters have the same old prefix, so EVERY final branch
extends the corresponding restricted representative. -/
theorem terminalCutFront_split_before_ext
    {d : Nat} {E : Nat → Nat → Bool}
    (hd : d+1 ≤ 3) (j : Fin d) (w : Fin (d+1) → HensonOneType 4 E)
    (k s : Nat) (hks : k ≤ s) (hk : ∀ i, k ≤ (w i).level)
    (hAgree : ∀ x, x < s →
      (x ∈ (w (negativeDaughter d j)).neighbours ↔
       x ∈ (w (positiveDaughter d j)).neighbours)) :
    ∀ i : Fin (d+1),
      (terminalCutFront
        (fun z => w (Fin.succAboveEmb (positiveDaughter d j) z)) k
        (fun z => hk _)).nodes (collapseSort d j i) ≤ w i := by
  let a := negativeDaughter d j
  let b := positiveDaughter d j
  let pi := collapseSort d j
  let f : Fin d ↪ Fin (d+1) := Fin.succAboveEmb b
  obtain ⟨hab,hParent,_hParentJ,hSection,hAvoidB,hPi,_hOrder⟩ :=
    orderedSplit_label_data d hd j
  have hRep (i : Fin (d+1)) (hi : i ≠ b) : f (pi i) = i :=
    hPi _ _ (hAvoidB _) hi (hSection _)
  have hRepB : f (pi b) = a := by
    have hh : pi a = pi b := hParent
    rw [← hh]
    exact hRep a hab
  intro i
  refine ⟨hk i,?_⟩
  intro x hx
  change x < k at hx
  change (x ∈ (w (f (pi i))).neighbours.filter (fun y => y < k)) ↔
    x ∈ (w i).neighbours
  simp only [Finset.mem_filter,hx,and_true]
  by_cases hi : i = b
  · subst i
    rw [hRepB]
    exact hAgree x (hx.trans_le hks)
  · rw [hRep i hi]

/-- Every pre-split cut is the unique ordered old-width front of
the eventual terminal set. No terminal can be lost when taking
the section because the two daughters are identical below k. -/
theorem terminalFrontAt_split_before
    {d : Nat} {E : Nat → Nat → Bool}
    (A : Finset (HensonOneType 4 E)) (hd : d+1 ≤ 3) (j : Fin d)
    (u : Fin d → HensonOneType 4 E) (w : Fin (d+1) → HensonOneType 4 E)
    (l k s : Nat) (hlk : l ≤ k) (hks : k ≤ s)
    (hu : ∀ i, (u i).level = l) (hk : ∀ i, k ≤ (w i).level)
    (hSorted : IsTargetLexSorted d 4 E u)
    (hExt : ∀ i, u (collapseSort d j i) ≤ w i)
    (hAgree : ∀ x, x < s →
      (x ∈ (w (negativeDaughter d j)).neighbours ↔
       x ∈ (w (positiveDaughter d j)).neighbours))
    (hDesc : TerminalDescends A w) :
    terminalFrontAt A k (terminalCutFront
      (fun z => w (Fin.succAboveEmb (positiveDaughter d j) z)) k
      (fun z => hk _)) := by
  let pi := collapseSort d j
  let f : Fin d ↪ Fin (d+1) := Fin.succAboveEmb (positiveDaughter d j)
  let F := terminalCutFront (fun z => w (f z)) k (fun z => hk (f z))
  obtain ⟨_,_,_,hSection,_,_,_⟩ := orderedSplit_label_data d hd j
  have hSurj : Function.Surjective pi := fun i => ⟨f i,hSection i⟩
  have hFExt (i : Fin (d+1)) : F.nodes (pi i) ≤ w i :=
    terminalCutFront_split_before_ext hd j w k s hks hk hAgree i
  have hOld (i : Fin d) : u i ≤ F.nodes i := by
    have hh : u i ≤ w (f i) := by
      have hs : collapseSort d j (f i) = i := hSection i
      have hh := hExt (f i)
      rw [hs] at hh
      exact hh
    exact le_restrictPrefix_of_le _ _ hh k
      (by rw [hu i]; exact hlk) (hk (f i))
  have hFS : IsTargetLexSorted d 4 E F.nodes :=
    targetLexSorted_of_extensions d 4 E u F.nodes hSorted hOld
  exact terminalFrontAt_of_descends A k F (fun _ => rfl) hFS
    (terminalDescends_map A F.nodes w pi hSurj hFExt hDesc)

/-- Every cut strictly after the actual split uses the full
new-width front. The true first difference orders the two daughters;
all other pairs are ordered by their distinct old parents. -/
theorem terminalFrontAt_split_after
    {d : Nat} {E : Nat → Nat → Bool}
    (A : Finset (HensonOneType 4 E)) (hd : d+1 ≤ 3) (j : Fin d)
    (u : Fin d → HensonOneType 4 E) (w : Fin (d+1) → HensonOneType 4 E)
    (l k s : Nat) (hlk : l ≤ k) (hsk : s < k)
    (hu : ∀ i, (u i).level = l) (hk : ∀ i, k ≤ (w i).level)
    (hSorted : IsTargetLexSorted d 4 E u)
    (hExt : ∀ i, u (collapseSort d j i) ≤ w i)
    (hAgree : ∀ x, x < s →
      (x ∈ (w (negativeDaughter d j)).neighbours ↔
       x ∈ (w (positiveDaughter d j)).neighbours))
    (hNeg : s ∉ (w (negativeDaughter d j)).neighbours)
    (hPos : s ∈ (w (positiveDaughter d j)).neighbours)
    (hDesc : TerminalDescends A w) :
    terminalFrontAt A k (terminalCutFront w k hk) := by
  let a := negativeDaughter d j
  let b := positiveDaughter d j
  let G := terminalCutFront w k hk
  have hOld (i : Fin (d+1)) : u (collapseSort d j i) ≤ G.nodes i :=
    le_restrictPrefix_of_le _ _ (hExt i) k
      (by rw [hu]; exact hlk) (hk i)
  have hBit (i : Fin (d+1)) (x : Nat) (hx : x < k) :
      x ∈ (G.nodes i).neighbours ↔ x ∈ (w i).neighbours :=
    (terminalCutFront_le w k hk i).2 x hx
  have hLex : lexBefore (G.nodes a) (G.nodes b) := by
    refine ⟨s,hsk,hsk,?_,?_,?_⟩
    · intro x hx
      exact (hBit a x (hx.trans hsk)).trans
        ((hAgree x hx).trans (hBit b x (hx.trans hsk)).symm)
    · exact fun h => hNeg ((hBit a s hsk).mp h)
    · exact (hBit b s hsk).mpr hPos
  have hOrder := (orderedSplit_label_data d hd j).2.2.2.2.2.2
  have hGS : IsTargetLexSorted (d+1) 4 E G.nodes :=
    lowerPhysical_target_sorted_after_split u G.nodes (collapseSort d j) a b
      hSorted hOrder hOld hLex
  exact terminalFrontAt_cut_sorted A w k hk hGS hDesc

/-- The actual old prefix of every new cut-front branch is the
prescribed parent. This proves structural label recovery at the
actual split, not merely the increase in width. -/
theorem terminalCutFront_split_parent_ext
    {d : Nat} {E : Nat → Nat → Bool}
    (hd : d+1 ≤ 3) (j : Fin d) (w : Fin (d+1) → HensonOneType 4 E)
    (s : Nat) (hk : ∀ i, s+1 ≤ (w i).level)
    (hAgree : ∀ x, x < s →
      (x ∈ (w (negativeDaughter d j)).neighbours ↔
       x ∈ (w (positiveDaughter d j)).neighbours)) :
    ∀ i : Fin (d+1),
      (terminalCutFront
        (fun z => w (Fin.succAboveEmb (positiveDaughter d j) z)) s
        (fun z => (Nat.le_succ s).trans (hk _))).nodes (collapseSort d j i) ≤
      (terminalCutFront w (s+1) hk).nodes i := by
  intro i
  exact le_restrictPrefix_of_le _ _ (terminalCutFront_split_before_ext hd j w
    s s le_rfl (fun i => (Nat.le_succ s).trans (hk i)) hAgree i)
    (s+1) (Nat.le_succ s) (hk i)

/-- A terminal inserted before k is absent from both active
filters at k and k+1. This will be used to retain the recursive
suffix after adding a code. -/
theorem terminalEvent_insert_earlier {E : Nat → Nat → Bool}
    (A : Finset (HensonOneType 4 E)) (x : HensonOneType 4 E)
    (k : Nat) (hx : x.level < k) :
    terminalEvent (by classical exact insert x A) k = terminalEvent A k := by
  classical
  have hFilter (l : Nat) (hl : k ≤ l) :
      (insert x A).filter (fun y => l ≤ y.level) =
        A.filter (fun y => l ≤ y.level) := by
    ext y
    simp only [Finset.mem_filter,Finset.mem_insert]
    constructor
    · rintro ⟨he | hm,hL⟩
      · subst y
        omega
      · exact ⟨hm,hL⟩
    · rintro ⟨hm,hL⟩
      exact ⟨Or.inr hm,hL⟩
  exact terminalEvent_congr_active (insert x A) A k
    (hFilter k le_rfl) (hFilter (k+1) (Nat.le_succ k))

end Kk
