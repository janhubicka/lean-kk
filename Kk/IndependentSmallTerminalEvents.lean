import Kk.IndependentSmallTerminalCompletion
import Mathlib.Tactic

/-!
# Deterministic visible events of the actual terminal set

The remaining-splits counter is redundant observable information:
from the initial counter and the labelled events it is uniquely
determined. The projection forgets only that counter, not any
age or ordered split/coding label.
-/

namespace Kk
open HensonOneType

namespace IndependentSmall

structure Observation where
  kind : Kind
  width : Nat
  age : Profile
  deriving DecidableEq, BEq, Repr

def observeStep (a : Step) : Observation :=
  ⟨a.kind,a.next.width,a.next.age⟩

def remainingAfter (r : Nat) : Kind → Nat
  | .split _ => r-1
  | _ => r

theorem outgoing_remaining (s : State) (a : Step) (h : a ∈ outgoing s) :
    a.next.remaining = remainingAfter s.remaining a.kind := by
  rcases (outgoing_cases s a h).2 with hc | hs | hk
  · obtain ⟨q,_,rfl⟩ := hc
    rfl
  · obtain ⟨_,j,rfl⟩ := hs
    rfl
  · obtain ⟨j,_,rfl⟩ := hk
    rfl

theorem step_eq_of_observation (s : State) (a b : Step)
    (ha : a ∈ outgoing s) (hb : b ∈ outgoing s)
    (h : observeStep a = observeStep b) : a = b := by
  have hk := congrArg Observation.kind h
  have hw := congrArg Observation.width h
  have hp := congrArg Observation.age h
  change a.kind = b.kind at hk
  change a.next.width = b.next.width at hw
  change a.next.age = b.next.age at hp
  have hr : a.next.remaining = b.next.remaining :=
    (outgoing_remaining s a ha).trans
      ((congrArg (remainingAfter s.remaining) hk).trans
        (outgoing_remaining s b hb).symm)
  cases a with
  | mk ak an =>
    cases b with
    | mk bk bn =>
      cases an with
      | mk aw ar ap =>
        cases bn with
        | mk bw br bp =>
          change ak = bk at hk
          change aw = bw at hw
          change ar = br at hr
          change ap = bp at hp
          subst bk
          subst bw
          subst br
          subst bp
          rfl

/-- Distinct accepted histories from the same state remain distinct
after forgetting their determined remaining-splits counters. -/
theorem accepted_observations_injective (s : State) (es fs : List Step)
    (he : Accepts s es) (hf : Accepts s fs)
    (h : es.map observeStep = fs.map observeStep) : es = fs := by
  induction es generalizing s fs with
  | nil =>
      cases fs with
      | nil => rfl
      | cons b fs => simp at h
  | cons a es ih =>
      cases fs with
      | nil => simp at h
      | cons b fs =>
          have hE : ¬ Terminal s ∧ a ∈ outgoing s ∧ Accepts a.next es := he
          have hF : ¬ Terminal s ∧ b ∈ outgoing s ∧ Accepts b.next fs := hf
          have h' : observeStep a :: es.map observeStep =
              observeStep b :: fs.map observeStep := h
          have hAB := step_eq_of_observation s a b hE.2.1 hF.2.1
            (List.cons.inj h').1
          subst b
          exact congrArg (List.cons a) (ih a.next fs hE.2.2 hF.2.2
            (List.cons.inj h').2)

end IndependentSmall

open IndependentSmall

noncomputable def frontAgeTable {E : Nat → Nat → Bool}
    (F : TerminalFront E) (k : Nat) : Profile :=
  encodeAge F.width (lowerPhysical_readAge F.nodes k)

/-- The label of a genuine split is the index of the adjacent pair
in the NEW front whose two members extend the same old prefix.
For ordered duplication that index is exactly the old parent label. -/
def terminalSplitLabel {E : Nat → Nat → Bool}
    (F G : TerminalFront E) (j : Nat) : Prop :=
  ∃ (i t : Fin G.width) (u : Fin F.width),
    i.val = j ∧ t.val = j+1 ∧ F.nodes u ≤ G.nodes i ∧ F.nodes u ≤ G.nodes t

/-- At a code, the old front actually contains the terminal itself.
The live terminal set, not any chosen source index, determines it. -/
def terminalCodeLabel {E : Nat → Nat → Bool}
    (A : Finset (HensonOneType 4 E)) (F : TerminalFront E) (j : Nat) : Prop :=
  ∃ i : Fin F.width, i.val = j ∧ F.nodes i ∈ A

noncomputable def chosenLabel (P : Nat → Prop) : Nat := by
  classical
  exact if h : ∃ j, P j then Classical.choose h else 0

theorem chosenLabel_eq (P : Nat → Prop) (j : Nat) (hj : P j)
    (hUnique : ∀ i, P i → i = j) : chosenLabel P = j := by
  classical
  unfold chosenLabel
  have h : ∃ i, P i := ⟨j,hj⟩
  rw [dif_pos h]
  exact hUnique _ (Classical.choose_spec h)

/-- The reader makes no use of certificate rows or a selected
compatible realization. Malformed or simultaneous-event cuts may
receive arbitrary default labels; only the constructed cuts need
to satisfy the exact structural conditions. -/
noncomputable def terminalEventBetween {E : Nat → Nat → Bool}
    (live : Finset (HensonOneType 4 E)) (k : Nat)
    (F G : TerminalFront E) : Option Observation := by
  classical
  let q := frontAgeTable G (k+1)
  exact if F.width = G.width then
    if frontAgeTable F k = q then none else some ⟨.cover,G.width,q⟩
  else if G.width = F.width+1 then
    some ⟨.split (chosenLabel (terminalSplitLabel F G)),G.width,q⟩
  else if F.width = G.width+1 then
    some ⟨.code (chosenLabel (terminalCodeLabel live F)),G.width,q⟩
  else none

noncomputable def terminalEvent {E : Nat → Nat → Bool}
    (A : Finset (HensonOneType 4 E)) (k : Nat) : Option Observation :=
  match terminalFrontReader A k, terminalFrontReader A (k+1) with
  | some F, some G =>
      terminalEventBetween (A.filter (fun x => k ≤ x.level)) k F G
  | _, _ => none

theorem terminalEvent_of_fronts {E : Nat → Nat → Bool}
    (A : Finset (HensonOneType 4 E)) (k : Nat)
    (F G : TerminalFront E)
    (hF : terminalFrontAt A k F) (hG : terminalFrontAt A (k+1) G) :
    terminalEvent A k =
      terminalEventBetween (A.filter (fun x => k ≤ x.level)) k F G := by
  unfold terminalEvent
  rw [terminalFrontReader_eq A k F hF,terminalFrontReader_eq A (k+1) G hG]

theorem terminalEvent_neutral {E : Nat → Nat → Bool}
    (A : Finset (HensonOneType 4 E)) (k : Nat)
    (F G : TerminalFront E)
    (hF : terminalFrontAt A k F) (hG : terminalFrontAt A (k+1) G)
    (hw : F.width = G.width) (hAge : frontAgeTable F k = frontAgeTable G (k+1)) :
    terminalEvent A k = none := by
  rw [terminalEvent_of_fronts A k F G hF hG]
  simp [terminalEventBetween,hw,hAge]

theorem terminalEvent_cover {E : Nat → Nat → Bool}
    (A : Finset (HensonOneType 4 E)) (k : Nat)
    (F G : TerminalFront E)
    (hF : terminalFrontAt A k F) (hG : terminalFrontAt A (k+1) G)
    (hw : F.width = G.width) (hAge : frontAgeTable F k ≠ frontAgeTable G (k+1)) :
    terminalEvent A k = some ⟨.cover,G.width,frontAgeTable G (k+1)⟩ := by
  rw [terminalEvent_of_fronts A k F G hF hG]
  simp [terminalEventBetween,hw,hAge]

theorem terminalEvent_split {E : Nat → Nat → Bool}
    (A : Finset (HensonOneType 4 E)) (k : Nat)
    (F G : TerminalFront E) (j : Nat)
    (hF : terminalFrontAt A k F) (hG : terminalFrontAt A (k+1) G)
    (hw : G.width = F.width+1) (hj : terminalSplitLabel F G j)
    (hUnique : ∀ i, terminalSplitLabel F G i → i = j) :
    terminalEvent A k = some ⟨.split j,G.width,frontAgeTable G (k+1)⟩ := by
  have hn : F.width ≠ G.width := by omega
  rw [terminalEvent_of_fronts A k F G hF hG]
  simp [terminalEventBetween,hn,hw,chosenLabel_eq _ j hj hUnique]

theorem terminalEvent_code {E : Nat → Nat → Bool}
    (A : Finset (HensonOneType 4 E)) (k : Nat)
    (F G : TerminalFront E) (j : Nat)
    (hF : terminalFrontAt A k F) (hG : terminalFrontAt A (k+1) G)
    (hw : F.width = G.width+1)
    (hj : terminalCodeLabel (A.filter (fun x => k ≤ x.level)) F j)
    (hUnique : ∀ i, terminalCodeLabel (A.filter (fun x => k ≤ x.level)) F i → i = j) :
    terminalEvent A k = some ⟨.code j,G.width,frontAgeTable G (k+1)⟩ := by
  have hn : F.width ≠ G.width := by omega
  have hs : G.width ≠ F.width+1 := by omega
  rw [terminalEvent_of_fronts A k F G hF hG]
  simp only [terminalEventBetween,if_neg hn,if_neg hs,if_pos hw,
    chosenLabel_eq _ j hj hUnique]

/-- At an actual ordered duplication, an adjacent pair with equal
parents can only be the designated daughters. -/
theorem orderedSplit_adjacent_parent_unique (d : Nat) (hd : d+1 ≤ 3) :
    ∀ (j : Fin d) (i t : Fin (d+1)),
      t.val = i.val+1 →
      collapseSort d j i = collapseSort d j t → i.val = j.val := by
  have hd' : d ≤ 2 := by omega
  interval_cases d <;> decide

/-- The structural split label is uniquely recovered from the
actual old and new fronts, without using the history being realized. -/
theorem terminalSplitLabel_duplicated {d : Nat} {E : Nat → Nat → Bool}
    (k : Nat) (hd : d+1 ≤ 3) (j : Fin d)
    (u : Fin d → HensonOneType 4 E) (w : Fin (d+1) → HensonOneType 4 E)
    (hu : ∀ i, (u i).level = k) (hui : Function.Injective u)
    (hExt : ∀ i, u (collapseSort d j i) ≤ w i) :
    terminalSplitLabel (⟨d,u⟩ : TerminalFront E) ⟨d+1,w⟩ j.val ∧
    ∀ q, terminalSplitLabel (⟨d,u⟩ : TerminalFront E) ⟨d+1,w⟩ q → q = j.val := by
  let a := negativeDaughter d j
  let b := positiveDaughter d j
  have hParent := (orderedSplit_label_data d hd j).2.1
  constructor
  · refine ⟨a,b,collapseSort d j a,rfl,rfl,hExt a,?_⟩
    rw [hParent]
    exact hExt b
  · intro q hq
    obtain ⟨i,t,z,hi,ht,hzi,hzt⟩ := hq
    have hzi' : u z = u (collapseSort d j i) :=
      lowerPhysical_same_level_common_extension _ _ (w i)
        ((hu z).trans (hu _).symm) hzi (hExt i)
    have hzt' : u z = u (collapseSort d j t) :=
      lowerPhysical_same_level_common_extension _ _ (w t)
        ((hu z).trans (hu _).symm) hzt (hExt t)
    have hp := hui (hzi'.symm.trans hzt')
    have hAdj : t.val = i.val+1 := by omega
    exact hi.symm.trans (orderedSplit_adjacent_parent_unique d hd j i t hAdj hp)

/-- If exactly one live terminal codes at k, and it is an actual
member of the old front, injectivity gives its unique old label. -/
theorem terminalCodeLabel_unique_terminal {d : Nat} {E : Nat → Nat → Bool}
    (A : Finset (HensonOneType 4 E)) (k : Nat)
    (u : Fin d → HensonOneType 4 E) (j : Fin d)
    (hu : ∀ i, (u i).level = k) (hui : Function.Injective u)
    (hj : u j ∈ A)
    (hOnly : ∀ x ∈ A, x.level = k → x = u j) :
    terminalCodeLabel (A.filter (fun x => k ≤ x.level)) ⟨d,u⟩ j.val ∧
    ∀ q, terminalCodeLabel (A.filter (fun x => k ≤ x.level)) ⟨d,u⟩ q → q = j.val := by
  constructor
  · exact ⟨j,rfl,Finset.mem_filter.mpr ⟨hj,by rw [hu j]⟩⟩
  · intro q hq
    obtain ⟨i,hi,hm⟩ := hq
    have he : i = j := hui (hOnly _ (Finset.mem_filter.mp hm).1 (hu i))
    exact hi.symm.trans (congrArg Fin.val he)

/-- Inserting a terminal at an earlier cut cannot affect the later
reader: only live terminal filters enter the front representation. -/
theorem terminalFrontReader_congr_active {E : Nat → Nat → Bool}
    (A B : Finset (HensonOneType 4 E)) (k : Nat)
    (h : A.filter (fun x => k ≤ x.level) = B.filter (fun x => k ≤ x.level)) :
    terminalFrontReader A k = terminalFrontReader B k := by
  classical
  have hIff (F : TerminalFront E) : terminalFrontAt A k F ↔ terminalFrontAt B k F := by
    unfold terminalFrontAt
    rw [h]
  by_cases hex : ∃ F, terminalFrontAt A k F
  · obtain ⟨F,hF⟩ := hex
    rw [terminalFrontReader_eq A k F hF,terminalFrontReader_eq B k F ((hIff F).mp hF)]
  · have hn : ¬ ∃ F, terminalFrontAt B k F := by
      rintro ⟨F,hF⟩
      exact hex ⟨F,(hIff F).mpr hF⟩
    simp [terminalFrontReader,hex,hn]

theorem terminalEvent_congr_active {E : Nat → Nat → Bool}
    (A B : Finset (HensonOneType 4 E)) (k : Nat)
    (h : A.filter (fun x => k ≤ x.level) = B.filter (fun x => k ≤ x.level))
    (h' : A.filter (fun x => k+1 ≤ x.level) = B.filter (fun x => k+1 ≤ x.level)) :
    terminalEvent A k = terminalEvent B k := by
  unfold terminalEvent
  rw [terminalFrontReader_congr_active A B k h,
    terminalFrontReader_congr_active A B (k+1) h',h]

/-- Scan only the nonboring observations. No chosen event positions
are supplied to the reader. -/
def scanObservations (f : Nat → Option Observation) (l : Nat) : Nat → List Observation
  | 0 => []
  | n+1 =>
      match f l with
      | none => scanObservations f (l+1) n
      | some a => a :: scanObservations f (l+1) n

theorem scanObservations_append (f : Nat → Option Observation) (l n m : Nat) :
    scanObservations f l (n+m) =
      scanObservations f l n ++ scanObservations f (l+n) m := by
  induction n generalizing l with
  | zero => simp [scanObservations]
  | succ n ih =>
      have hIdx : l+(n+1) = l+1+n := by omega
      rw [Nat.succ_add]
      cases h : f l <;> simp [scanObservations,h,ih (l+1),hIdx]

theorem scanObservations_congr (f g : Nat → Option Observation) (l n : Nat)
    (h : ∀ k, l ≤ k → k < l+n → f k = g k) :
    scanObservations f l n = scanObservations g l n := by
  induction n generalizing l with
  | zero => rfl
  | succ n ih =>
      have hHead := h l le_rfl (by omega)
      have hTail := ih (l+1) (fun k hk hlt => h k (by omega) (by omega))
      cases hg : g l <;> simp [scanObservations,hHead,hg,hTail]

theorem scanObservations_none (f : Nat → Option Observation) (l n : Nat)
    (h : ∀ k, l ≤ k → k < l+n → f k = none) :
    scanObservations f l n = [] := by
  induction n generalizing l with
  | zero => rfl
  | succ n ih =>
      have hHead := h l le_rfl (by omega)
      have hTail := ih (l+1) (fun k hk hlt => h k (by omega) (by omega))
      simp [scanObservations,hHead,hTail]

theorem scanObservations_one (f : Nat → Option Observation) (l n c : Nat)
    (a : Observation) (hl : l ≤ c) (hc : c < l+n)
    (hAt : f c = some a)
    (hNone : ∀ k, l ≤ k → k < l+n → k ≠ c → f k = none) :
    scanObservations f l n = [a] := by
  induction n generalizing l with
  | zero => omega
  | succ n ih =>
      by_cases he : l = c
      · have hHead : f l = some a := he ▸ hAt
        have hTail := scanObservations_none f (l+1) n
          (fun k hk hlt => hNone k (by omega) (by omega) (by omega))
        simp [scanObservations,hHead,hTail]
      · have hHead := hNone l le_rfl (by omega) he
        have hTail := ih (l+1) (by omega) (by omega)
          (fun k hk hlt hne => hNone k (by omega) (by omega) hne)
        simp [scanObservations,hHead,hTail]

noncomputable def terminalObservationWord {E : Nat → Nat → Bool}
    (A : Finset (HensonOneType 4 E)) : List Observation :=
  scanObservations (terminalEvent A) 0 (A.sup (fun x => x.level)+1)

end Kk
