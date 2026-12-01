import Mathlib.Tactic

/-!
# Computable ordered independent-set history machine (width at most three)

The arithmetic data and transitions are defined from scratch. In
particular no list of valid ages, successors, or expected counts is
part of the machine. The certificate is a separate module.
-/

namespace Kk.IndependentSmall

abbrev Profile := List Nat

def masks (d : Nat) : List Nat :=
  (List.range (2^d-1)).map Nat.succ

def capacity (p : Profile) (m : Nat) : Nat := p[m-1]?.getD 0

def digit (w i : Nat) : Nat := (w / 4^i) % 4

def mass (d w m : Nat) : Nat :=
  ((List.range d).map (fun i => if m.testBit i then digit w i else 0)).sum

def weights (d : Nat) : List Nat :=
  (List.range (4^d)).filter (fun w => decide (mass d w (2^d-1) ≤ 3))

def feasibleWeights (d : Nat) (p : Profile) : List Nat :=
  (weights d).filter (fun w =>
    (masks d).all (fun m => decide (mass d w m ≤ capacity p m)))

def maxList : List Nat → Nat
  | [] => 0
  | x :: xs => max x (maxList xs)

def canonicalValue (d : Nat) (p : Profile) (m : Nat) : Nat :=
  maxList ((feasibleWeights d p).map (fun w => mass d w m))

def canonical (d : Nat) (p : Profile) : Profile :=
  (masks d).map (canonicalValue d p)

def profileLE (q p : Profile) : Bool :=
  decide (q.length = p.length) &&
    (List.range q.length).all (fun i =>
      decide (capacity q (i+1) ≤ capacity p (i+1)))

def profileLT (q p : Profile) : Bool :=
  decide (q ≠ p) && profileLE q p

/-- A raw one-coordinate clip written on the entire valid mask list.
On well-shaped tables this is exactly replacing the m-th entry. -/
def clipRaw (d : Nat) (p : Profile) (m : Nat) : Profile :=
  (masks d).map (fun n =>
    if n = m then capacity p n - 1 else capacity p n)

def clips (d : Nat) (p : Profile) : List Profile :=
  ((masks d).filterMap (fun m =>
    if 1 < capacity p m then
      some (canonical d (clipRaw d p m))
    else none)).eraseDups

def covers (d : Nat) (p : Profile) : List Profile :=
  let cs := clips d p
  cs.filter (fun q => !(cs.any (fun r => profileLT q r)))

/-- Image of a support under a sort map. Each old label contributes
exactly once, even when both daughters are present. -/
def imageMask (d d' : Nat) (pi : Nat → Nat) (m : Nat) : Nat :=
  (((List.range d).filter (fun j =>
    (List.range d').any (fun i => m.testBit i && decide (pi i = j)))).map
      (fun j => 2^j)).sum

def splitMap (j i : Nat) : Nat := if i ≤ j then i else i-1

def splitProfile (d : Nat) (p : Profile) (j : Nat) : Profile :=
  (masks (d+1)).map (fun m =>
    if m = 2^(j+1) then min (capacity p (2^j)) 2
    else capacity p (imageMask d (d+1) (splitMap j) m))

def codeReady (d : Nat) (p : Profile) (j : Nat) : Bool :=
  decide (capacity p (2^j) = 1) &&
    (masks d).all (fun m =>
      if m.testBit j then true
      else decide (capacity p (m+2^j) = capacity p m))

def deleteMap (j i : Nat) : Nat := if i < j then i else i+1

def codeProfile (d : Nat) (p : Profile) (j : Nat) : Profile :=
  (masks (d-1)).map (fun m =>
    capacity p (imageMask d (d-1) (deleteMap j) m))

structure State where
  width : Nat
  remaining : Nat
  age : Profile
  deriving DecidableEq, BEq, Repr

inductive Kind where
  | cover
  | split (j : Nat)
  | code (j : Nat)
  deriving DecidableEq, BEq, Repr

structure Step where
  kind : Kind
  next : State
  deriving DecidableEq, BEq, Repr

def Terminal (s : State) : Prop := s.width = 0 ∧ s.remaining = 0
instance (s : State) : Decidable (Terminal s) := by unfold Terminal; infer_instance

def Legal (s : State) : Prop :=
  s.width+s.remaining ≤ 3 ∧
    s.age.length = 2^s.width-1 ∧
    (∀ a ∈ s.age, 1 ≤ a ∧ a ≤ 3) ∧ canonical s.width s.age = s.age
instance (s : State) : Decidable (Legal s) := by unfold Legal; infer_instance

def outgoingList (s : State) : List Step :=
  if s.width = 0 then [] else
    ((covers s.width s.age).map
      (fun q => ⟨.cover,⟨s.width,s.remaining,q⟩⟩)) ++
    (if s.remaining = 0 then [] else
      (List.range s.width).map
        (fun j => ⟨.split j,⟨s.width+1,s.remaining-1,splitProfile s.width s.age j⟩⟩)) ++
    ((List.range s.width).filter (codeReady s.width s.age)).map
      (fun j => ⟨.code j,⟨s.width-1,s.remaining,codeProfile s.width s.age j⟩⟩)

/-- Covers of equal target age are identified; different split and
coding labels are never identified, even when their successor states agree. -/
def outgoing (s : State) : Finset Step := (outgoingList s).toFinset

def measure (s : State) : Nat := 100*s.remaining + 30*s.width + s.age.sum

def initial (n : Nat) : State := ⟨1,n-1,[3]⟩

def Accepts (s : State) : List Step → Prop
  | [] => Terminal s
  | a :: es => ¬ Terminal s ∧ a ∈ outgoing s ∧ Accepts a.next es

/-- Fuel bounds only the enumerator, never the mathematical language. -/
def histories : Nat → State → Finset (List Step)
  | 0, s => if Terminal s then {[]} else ∅
  | n+1, s => if Terminal s then {[]} else
      (outgoing s).biUnion (fun a => (histories n a.next).image (List.cons a))

def countFuel : Nat → State → Nat
  | 0, s => if Terminal s then 1 else 0
  | n+1, s => if Terminal s then 1 else
      (outgoing s).sum (fun a => countFuel n a.next)

theorem nil_mem_histories (n : Nat) (s : State) :
    [] ∈ histories n s ↔ Terminal s := by
  cases n with
  | zero => by_cases h : Terminal s <;> simp [histories,h]
  | succ n =>
      by_cases h : Terminal s
      · simp [histories,h]
      · simp [histories,h,Finset.mem_biUnion,Finset.mem_image]

theorem cons_mem_histories (n : Nat) (s : State) (a : Step) (es : List Step) :
    a :: es ∈ histories (n+1) s ↔
      ¬ Terminal s ∧ a ∈ outgoing s ∧ es ∈ histories n a.next := by
  by_cases h : Terminal s
  · simp [histories,h]
  · rw [histories,if_neg h]
    constructor
    · intro he
      obtain ⟨b,hb,hmem⟩ := Finset.mem_biUnion.mp he
      obtain ⟨z,hz,hEq⟩ := Finset.mem_image.mp hmem
      have hbEq := (List.cons.inj hEq).1
      have hzEq := (List.cons.inj hEq).2
      subst b
      subst z
      exact ⟨h,hb,hz⟩
    · rintro ⟨_,ha,hes⟩
      exact Finset.mem_biUnion.mpr ⟨a,ha,Finset.mem_image.mpr ⟨es,hes,rfl⟩⟩

theorem mem_histories_iff (n : Nat) (s : State) (es : List Step) :
    es ∈ histories n s ↔ Accepts s es ∧ es.length ≤ n := by
  induction n generalizing s es with
  | zero =>
      cases es with
      | nil => simp [nil_mem_histories,Accepts]
      | cons a es => by_cases h : Terminal s <;> simp [histories,h]
  | succ n ih =>
      cases es with
      | nil => simp [nil_mem_histories,Accepts]
      | cons a es =>
          rw [cons_mem_histories,ih]
          simp only [Accepts,List.length_cons,Nat.succ_le_succ_iff]
          tauto

/-- The finite union in the recurrence is disjoint by the actual
first labelled edge, not by the (possibly equal) successor state. -/
theorem countFuel_eq_card (n : Nat) (s : State) :
    countFuel n s = (histories n s).card := by
  induction n generalizing s with
  | zero => by_cases h : Terminal s <;> simp [countFuel,histories,h]
  | succ n ih =>
      by_cases h : Terminal s
      · simp [countFuel,histories,h]
      · rw [countFuel,if_neg h,histories,if_neg h]
        rw [Finset.card_biUnion]
        · apply Finset.sum_congr rfl
          intro a _
          rw [Finset.card_image_of_injective _ (fun x y he => (List.cons.inj he).2)]
          exact ih a.next
        · intro a ha b hb hab
          apply Finset.disjoint_left.mpr
          intro z hz hzb
          obtain ⟨x,hx,hxz⟩ := Finset.mem_image.mp hz
          obtain ⟨y,hy,hyz⟩ := Finset.mem_image.mp hzb
          exact hab (List.cons.inj (hxz.trans hyz.symm)).1

/-- A finite table is only a witness for an independently defined
recurrence: every outgoing edge is recomputed by the machine. -/
abbrev Certificate := List (State × Nat)

def states (cert : Certificate) : List State := cert.map Prod.fst

def lookup (cert : Certificate) (s : State) : Nat :=
  ((cert.find? (fun row => decide (row.1 = s))).map Prod.snd).getD 0

/-- Explicit equality search avoids a missing inferred decision
procedure for membership in the computed list of states. -/
def statePresent (cert : Certificate) (s : State) : Bool :=
  (states cert).any (fun t => decide (t = s))

theorem statePresent_iff (cert : Certificate) (s : State) :
    statePresent cert s = true ↔ s ∈ states cert := by
  rw [statePresent,List.any_eq_true]
  constructor
  · rintro ⟨t,ht,he⟩
    have h : t = s := of_decide_eq_true he
    subst t
    exact ht
  · intro h
    exact ⟨s,h,by simp⟩

def RowGood (cert : Certificate) (s : State) : Prop :=
  Legal s ∧
  (lookup cert s = if Terminal s then 1 else
    (outgoing s).sum (fun a => lookup cert a.next)) ∧
  ∀ a ∈ outgoingList s, a.next ∈ states cert ∧ measure a.next < measure s

/-- The certificate checker is explicitly computable; its correctness
does not depend on typeclass inference finding a decision procedure
for an entire bounded quantified proposition. -/
def rowCheck (cert : Certificate) (s : State) : Bool :=
  decide (Legal s) &&
    (decide (lookup cert s = if Terminal s then 1 else
      (outgoing s).sum (fun a => lookup cert a.next)) &&
      (outgoingList s).all (fun a =>
        statePresent cert a.next && decide (measure a.next < measure s)))

theorem rowCheck_iff (cert : Certificate) (s : State) :
    rowCheck cert s = true ↔ RowGood cert s := by
  simp only [rowCheck,RowGood,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
    statePresent_iff]

instance (cert : Certificate) (s : State) : Decidable (RowGood cert s) :=
  decidable_of_iff (rowCheck cert s = true) (rowCheck_iff cert s)

def Good (cert : Certificate) : Prop :=
  ∀ s ∈ states cert, RowGood cert s

theorem measure_pos_of_not_terminal (s : State) (h : ¬ Terminal s) :
    0 < measure s := by
  unfold Terminal at h
  unfold measure
  omega

/-- Closed, decreasing local checks prove the exact recurrence,
for every fuel at least the verified measure. -/
theorem countFuel_eq_lookup (cert : Certificate) (hc : Good cert)
    (n : Nat) (s : State) (hs : s ∈ states cert) (hn : measure s ≤ n) :
    countFuel n s = lookup cert s := by
  induction n generalizing s with
  | zero =>
      have ht : Terminal s := by
        by_contra h
        have hp := measure_pos_of_not_terminal s h
        omega
      have he := (hc s hs).2.1
      simpa [countFuel,ht] using he.symm
  | succ n ih =>
      have hr := hc s hs
      by_cases ht : Terminal s
      · simpa [countFuel,ht] using hr.2.1.symm
      · rw [countFuel,if_neg ht,hr.2.1,if_neg ht]
        apply Finset.sum_congr rfl
        intro a ha
        obtain ⟨haS,haM⟩ := hr.2.2 a (by simpa only [outgoing,List.mem_toFinset] using ha)
        exact ih a.next haS (by omega)

theorem accepts_length_le_measure (cert : Certificate) (hc : Good cert)
    (s : State) (hs : s ∈ states cert) (es : List Step) (h : Accepts s es) :
    es.length ≤ measure s := by
  induction es generalizing s with
  | nil => simp
  | cons a es ih =>
      have hh : ¬ Terminal s ∧ a ∈ outgoing s ∧ Accepts a.next es := h
      obtain ⟨haS,haM⟩ := (hc s hs).2.2 a (by simpa only [outgoing,List.mem_toFinset] using hh.2.1)
      have hlen := ih a.next haS hh.2.2
      simp only [List.length_cons]
      omega

theorem mem_histories_measure_iff (cert : Certificate) (hc : Good cert)
    (s : State) (hs : s ∈ states cert) (es : List Step) :
    es ∈ histories (measure s) s ↔ Accepts s es := by
  rw [mem_histories_iff]
  exact ⟨And.left,fun h => ⟨h,accepts_length_le_measure cert hc s hs es h⟩⟩

abbrev History (s : State) := {es : List Step // Accepts s es}

def historyFintype (cert : Certificate) (hc : Good cert)
    (s : State) (hs : s ∈ states cert) : Fintype (History s) :=
  Fintype.ofFinset (histories (measure s) s) (mem_histories_measure_iff cert hc s hs)

theorem history_card_eq_lookup (cert : Certificate) (hc : Good cert)
    (s : State) (hs : s ∈ states cert) :
    @Fintype.card (History s) (historyFintype cert hc s hs) = lookup cert s := by
  exact (Fintype.card_ofFinset (histories (measure s) s)
    (mem_histories_measure_iff cert hc s hs)).trans
      ((countFuel_eq_card (measure s) s).symm.trans
        (countFuel_eq_lookup cert hc (measure s) s hs le_rfl))

end Kk.IndependentSmall
